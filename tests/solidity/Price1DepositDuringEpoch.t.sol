// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

/// @title CE-4 (finding F4) -- a mid-epoch deposit breaks the saved-price checkpoint, and a later
/// forced accounting lowers the saved price with no loss, no default and no management fee.
/// @notice `depositDuringEpoch` (IdleCDOEpochVariant L656-733) mints
/// `(amount + trancheInterest) * supply / (lastTrancheNAV + trancheExpected)` shares but adds only
/// `amount` to `lastNAVAA` (`_mintShares`, IdleCDOCreditVault L355-363). Whenever the minted shares
/// are worth more than `amount` at the saved price (`priceAA * minted > amount * 1e18`), the
/// checkpoint relation A-P1 `priceAA * supply <= lastNAVAA * 1e18` fails. Rounding alone suffices
/// (`floor` in `_calcInterest` of the pre-existing NAV vs the deposit). The next forced accounting
/// (owner/guardian `updateAccounting`, `skipDefaultCheck = 1`, so the zero-delta keep-price branch
/// L309 is skipped) recomputes `lastNAVAA * 1e18 / supply` below the saved price.
contract Price1DepositDuringEpochTest is ParetoVaultFixture {
  function _supplyAA() internal view returns (uint256) {
    return ERC20(cdo.AATranche()).totalSupply();
  }

  function _run(uint256 n, uint256 a, uint256 dt) internal returns (uint256 p0, uint256 p1) {
    _deployVault(10e18);
    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);
    _depositAA(alice, n);
    _startEpoch();
    vm.warp(block.timestamp + dt);
    underlying.mint(bob, a);
    vm.startPrank(bob);
    underlying.approve(address(cdo), a);
    cdo.depositDuringEpoch(a, cdo.AATranche());
    vm.stopPrank();
    p0 = cdo.priceAA();
    // A-P1 is broken after the mid-epoch deposit
    assertGt(p0 * _supplyAA(), cdo.lastNAVAA() * 1e18, "A-P1 broken by depositDuringEpoch");
    vm.prank(owner);
    cdo.updateAccounting();
    p1 = cdo.priceAA();
  }

  /// Concrete replay (found by the fuzz probe below): fee = 0, managementFee = 0, AA-only.
  function test_CE_4_forcedAccountingAfterMidEpochDepositLowersPriceAA() public {
    (uint256 p0, uint256 p1) = _run(1e18 + 3, 1e19 + 1e18, 0);
    assertGt(p0, p1, "saved AA price dropped without loss, default or fee");
    assertFalse(cdo.defaulted(), "no default");
    assertEq(cdo.unclaimedFees(), 0, "no fee accrued");
  }

  /// Fuzz probe: any drop, at realistic scale (>= 1 token deposits).
  function testFuzz_dde_forcedAccounting_dropIsRoundingOnly(uint256 n, uint256 a, uint256 dt) public {
    n = 1e18 + (n % 1_000_000e18);
    a = 1e18 + (a % 1_000_000e18);
    dt = dt % 30 days;
    _deployVault(10e18);
    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);
    _depositAA(alice, n);
    _startEpoch();
    vm.warp(block.timestamp + dt);
    underlying.mint(bob, a);
    vm.startPrank(bob);
    underlying.approve(address(cdo), a);
    cdo.depositDuringEpoch(a, cdo.AATranche());
    vm.stopPrank();
    uint256 p0 = cdo.priceAA();
    vm.prank(owner);
    cdo.updateAccounting();
    // AA-only, no fees: the drop is bounded by rounding (<= 1 ppm observed)
    assertGe(cdo.priceAA() + p0 / 1e6, p0, "drop > 1 ppm");
  }

  /// Material variant (Sherlock-11 remediation): junior withdraw requests leave a negative
  /// `interestForOverUnderPerformance` adjustment in a 2-tranche vault, which `4b5b4a5`
  /// (`d350209270`) now eliminates by restricting `depositDuringEpoch` to AA-only single-tranche
  /// fixed-rate vaults (`_isSingleTrancheFixedRate`). Assert that 2-tranche `depositDuringEpoch`
  /// reverts with `NotAllowed()`.
  function test_CE_4_materialDropWithJuniorAdjustment() public {
    vm.warp(DEPLOY_TIMESTAMP);
    underlying = new MockERC20("Mock USD", "mUSD", 18);
    strategy = IdleCreditVault(address(new TestProxy(address(new IdleCreditVault()))));
    strategy.initialize(address(underlying), owner, manager, borrower, "TEST", 10e18);
    cdo = IdleCDOEpochVariant(address(new TestProxy(address(new IdleCDOEpochVariant()))));
    // two-tranche vault: 80% of the interest to AA
    cdo.initialize(0, address(underlying), govFund, owner, address(0), address(strategy), 80000);
    vm.prank(owner);
    strategy.setWhitelistedCDO(address(cdo));
    vm.prank(owner);
    cdo.setFeeParams(feeReceiver, 0, 0, 0);
    vm.prank(owner);
    cdo.setBBDepositEnabled(true);
    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);

    _depositAA(alice, 900e18);
    underlying.mint(carol, 100e18);
    vm.startPrank(carol);
    underlying.approve(address(cdo), 100e18);
    cdo.depositBB(100e18);
    vm.stopPrank();
    // junior holder requests its whole position before the epoch: its tranche share of the
    // interest exceeds the unsplit interest, so the adjustment is negative
    address bb = cdo.BBTranche();
    uint256 bbBal = ERC20(bb).balanceOf(carol);
    vm.prank(carol);
    cdo.requestWithdraw(bbBal, bb);
    assertTrue(int256(uint256(vm.load(address(cdo), bytes32(uint256(300))))) < 0, "negative adjustment (slot 300)");
    _startEpoch();

    uint256 p0 = cdo.priceAA();
    address aa = cdo.AATranche();
    underlying.mint(bob, 900e18);
    vm.startPrank(bob);
    underlying.approve(address(cdo), 900e18);
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    cdo.depositDuringEpoch(900e18, aa);
    vm.stopPrank();
    assertEq(cdo.priceAA(), p0, "saved AA price unchanged when 2-tranche depositDuringEpoch reverts");
  }

  // ---------------------------------------------------------------------------------------------
  // CE-4 scope nuances
  // ---------------------------------------------------------------------------------------------

  event log_named_uint(string key, uint256 val);

  function _ddeAA(address user, uint256 amount) internal returns (uint256 minted) {
    underlying.mint(user, amount);
    vm.startPrank(user);
    underlying.approve(address(cdo), amount);
    minted = cdo.depositDuringEpoch(amount, cdo.AATranche());
    vm.stopPrank();
  }

  /// CE-4 needs `isAYSActive == false`: `depositDuringEpoch` L665 rejects every call while AYS is on.
  function test_CE_4_depositDuringEpochRevertsWhenAYSActive() public {
    _deployVault(10e18);
    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);
    vm.prank(owner);
    cdo.setIsAYSActive(true);
    _depositAA(alice, 100e18);
    _startEpoch();
    address aa = cdo.AATranche();
    underlying.mint(bob, 10e18);
    vm.startPrank(bob);
    underlying.approve(address(cdo), 10e18);
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    cdo.depositDuringEpoch(10e18, aa);
    vm.stopPrank();
    // Control: turning AYS off (owner setter, no epoch guard) is the only change needed.
    vm.prank(owner);
    cdo.setIsAYSActive(false);
    vm.startPrank(bob);
    assertGt(cdo.depositDuringEpoch(10e18, aa), 0, "same call succeeds with AYS off");
    vm.stopPrank();
  }

  struct FixedSplitRun {
    uint256 priceAfterBob;
    uint256 priceAfterManual;
    uint256 carolMinted;
    uint256 navAfterCarol;
    uint256 finalPriceAA;
    uint256 finalNavAA;
    uint256 aliceReceipt;
    uint256 bobReceipt;
    uint256 carolReceipt;
  }

  function _requestAll(address user) internal returns (uint256) {
    address aa = cdo.AATranche();
    uint256 bal = ERC20(aa).balanceOf(user);
    vm.prank(user);
    return cdo.requestWithdraw(bal, aa);
  }

  /// AA-only, fixed split (isAYSActive == false), managementFee == 0, fee == 0.
  function _runFixedSplit(bool manualUpdate) internal returns (FixedSplitRun memory r) {
    _deployVault(10e18);
    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);
    _depositAA(alice, 1e18 + 3);
    _startEpoch();
    _ddeAA(bob, 1e19 + 1e18); // CE-4 rounding seed: breaks A-P1 at epoch start
    r.priceAfterBob = cdo.priceAA();
    if (manualUpdate) {
      vm.prank(owner);
      cdo.updateAccounting();
    }
    r.priceAfterManual = cdo.priceAA();
    vm.warp(block.timestamp + 10 days);
    r.carolMinted = _ddeAA(carol, 5e18);
    r.navAfterCarol = cdo.lastNAVAA();
    _stopEpochFunded(10e18);
    r.finalPriceAA = cdo.priceAA();
    r.finalNavAA = cdo.lastNAVAA();
    r.aliceReceipt = _requestAll(alice);
    r.bobReceipt = _requestAll(bob);
    r.carolReceipt = _requestAll(carol);
  }

  /// The manual mid-epoch updateAccounting lowers the SAVED price only. Later minting
  /// (`depositDuringEpoch` L717-724 uses `lastNAVAA`, not `priceAA`) and settlement (`stopEpoch` L436
  /// recomputes `(lastNAVAA + gain) / supply`) never read the lowered saved price, so shares and
  /// payouts are bit-identical to the run without the manual call.
  function test_CE_4_manualUpdateLowersSavedPriceButNotMintOrPayout() public {
    FixedSplitRun memory m = _runFixedSplit(true);
    FixedSplitRun memory n = _runFixedSplit(false);
    assertEq(m.priceAfterBob, n.priceAfterBob, "same state before the manual call");
    assertGt(m.priceAfterManual, 0, "price set");
    assertGt(n.priceAfterManual, m.priceAfterManual, "manual updateAccounting lowered saved priceAA");
    assertEq(m.carolMinted, n.carolMinted, "later depositDuringEpoch mints identical shares");
    assertEq(m.navAfterCarol, n.navAfterCarol, "identical lastNAVAA");
    assertEq(m.finalPriceAA, n.finalPriceAA, "identical stopEpoch priceAA");
    assertEq(m.finalNavAA, n.finalNavAA, "identical final lastNAVAA");
    assertEq(m.aliceReceipt, n.aliceReceipt, "identical alice payout");
    assertEq(m.bobReceipt, n.bobReceipt, "identical bob payout");
    assertEq(m.carolReceipt, n.carolReceipt, "identical carol payout");
    emit log_named_uint("saved priceAA without manual call", n.priceAfterManual);
    emit log_named_uint("saved priceAA with manual call   ", m.priceAfterManual);
  }

  struct FeeRepriceRun {
    uint256 p0; // saved priceAA at epoch start
    uint256 p1; // after 1st depositDuringEpoch
    uint256 p2; // after 2nd depositDuringEpoch (no manual updateAccounting anywhere)
    uint256 nav1;
    uint256 supply1;
    uint256 fee2;
    bool ap1BrokenAfter1;
  }

  /// managementFee = 2%/year, fee = 0, AA-only, AYS off, epoch 2 (`epochNumber == 1`). Two ordinary depositDuringEpoch calls.
  function _runFeeReprice(uint256 seed, uint256 firstAmount, uint256 dt1, uint256 dt2) internal returns (FeeRepriceRun memory r) {
    _deployVault(10e18);
    // Complete epoch 1 at 0% APR and 0 fees so `strategy.epochNumber() == 1` while `priceAA == 1e18` cleanly.
    vm.prank(manager);
    strategy.setAprs(0, 0);
    _depositAA(alice, seed);
    _startEpoch();
    _stopEpochFunded(10e18);
    _warpPastBuffer();

    vm.prank(owner);
    cdo.setFeeParams(feeReceiver, 0, 0, 2000);
    vm.prank(owner);
    cdo.updateAccounting(); // stamp latestHarvestBlock cleanly at epoch 2 start
    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);

    _startEpoch();
    r.p0 = cdo.priceAA();
    vm.warp(block.timestamp + dt1);
    _ddeAA(bob, firstAmount);
    r.p1 = cdo.priceAA();
    r.nav1 = cdo.lastNAVAA();
    r.supply1 = _supplyAA();
    r.ap1BrokenAfter1 = r.p1 * r.supply1 > r.nav1 * 1e18;
    uint256 fees1 = cdo.unclaimedFees();
    vm.warp(block.timestamp + dt2);
    _ddeAA(carol, 1e18);
    r.fee2 = cdo.unclaimedFees() - fees1;
    r.p2 = cdo.priceAA();
  }

  /// With managementFee > 0 every depositDuringEpoch runs `_updateAccounting` (L682) on a NAV that
  /// accrued a fee, so `totalGain = -fee < 0` skips the zero-delta keep-price branch (L309) and L336
  /// recomputes `priceAA = (lastNAVAA - fee) * 1e18 / supply` -- the same NAV-per-share recompute that
  /// CE-4 needed a privileged `updateAccounting()` for. Its direction depends on the A-P1 slack left
  /// by the previous mid-epoch mint:
  ///  (a) CE-4 seed at epoch start (A-P1 broken): the second deposit lowers priceAA, no manual call.
  ///      Note: at scale `1e18`, `2%` annual fee over `5 days` requires `nav >= 1e5 * 365 / (2000 * 5)`
  ///      to round above 0; we use `1000 * (1e18 + 3)` and `1000 * (1e19 + 1e18)`.
  ///  (b) first deposit 5 days in (the depositor pays for interest already elapsed, A-P1 slack > 0):
  ///      the second deposit RAISES priceAA although the only NAV change is a fee.
  function test_CE_4_managementFeeSecondDepositDuringEpochRepricesWithoutManualUpdate() public {
    // (a) downward: CE-4 rounding seed, first deposit at epoch start (no fee accrued -> price kept)
    FeeRepriceRun memory a = _runFeeReprice(1_000 * (1e18 + 3), 1_000 * (1e19 + 1e18), 0, 5 days);
    assertEq(a.p1, a.p0, "(a) 1st dde at start: zero-delta branch keeps price");
    assertTrue(a.ap1BrokenAfter1, "(a) A-P1 broken by the 1st dde");
    assertGt(a.fee2, 0, "(a) fee accrued -> totalGain < 0");
    assertEq(a.p2, (a.nav1 - a.fee2) * 1e18 / a.supply1, "(a) priceAA = NAV per share, recomputed");
    assertGt(a.p1, a.p2, "(a) 2nd dde lowered priceAA without manual updateAccounting");

    // (b) upward: first deposit 5 days into the epoch
    FeeRepriceRun memory b = _runFeeReprice(1_000e18, 1_000e18, 5 days, 5 days);
    assertGt(b.p0, b.p1, "(b) 1st dde already repriced (fee since start)");
    assertFalse(b.ap1BrokenAfter1, "(b) A-P1 holds with slack");
    assertGt(b.fee2, 0, "(b) fee accrued -> totalGain < 0");
    assertEq(b.p2, (b.nav1 - b.fee2) * 1e18 / b.supply1, "(b) priceAA = NAV per share, recomputed");
    assertGt(b.p2, b.p1, "(b) 2nd dde RAISED priceAA on a pure fee step");
  }
}
