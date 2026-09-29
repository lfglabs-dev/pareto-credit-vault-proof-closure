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

  /// Material variant: junior withdraw requests leave a negative `interestForOverUnderPerformance`
  /// adjustment, so the next epoch's `expectedEpochInterest` (hence `trancheExpected`) is below the
  /// rate a mid-epoch senior deposit is credited with.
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

    underlying.mint(bob, 900e18);
    vm.startPrank(bob);
    underlying.approve(address(cdo), 900e18);
    cdo.depositDuringEpoch(900e18, cdo.AATranche());
    vm.stopPrank();
    uint256 p0 = cdo.priceAA();
    vm.prank(owner);
    cdo.updateAccounting();
    uint256 p1 = cdo.priceAA();
    assertGt(p0, p1, "saved AA price dropped");
    // material: more than 1 basis point (observed between 1 and 10 bp of the price)
    assertGt((p0 - p1) * 10000, p0, "drop > 1 bp");
  }
}
