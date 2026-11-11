// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

/// @title Management fee x BB tranche, and `_stopEpoch` loss ordering (remediated in PR #112 / 440fe500bf)
/// @notice Verifies PR #112's remediations on the vendored contracts behind the fixture proxy:
///  * MGMT-BB-1 (`2761852`, `45d3c04`): `_accrueManagementFee` tracks `pendingManagementFees`, and
///    `_virtualPriceAux` adds `_managementFees` back to `totalGain` before splitting economic gains/losses,
///    then deducts `bbFee = _managementFees * bbNav / _lastNAV` from BB and `_managementFees - bbFee`
///    from AA. Both tranches now share management fees pro-rata by NAV.
///  * MGMT-BB-2 (`2761852`, `45d3c04`): a tiny BB position alongside a large AA position now pays only
///    its pro-rata share `bbFee <= bbNav` of a normal management fee, so BB is not wiped by AA's fee
///    and neither buffer user actions nor `stopEpoch` revert with `Default()`.
///  * MGMT-BB-3 (`2761852`, `45d3c04`): `_updateAccounting` triggers `_emergencyShutdown(true)` when
///    `(_lastNAVBB != 0 && lastNAVBB == 0) || (_lastNAV != 0 && nav == 0)`, and `_virtualPriceAux`
///    returns `(0, 0)` when `_lastTrancheNAV == 0` with `trancheSupply > 0`.
///  * LOSS-ORDER-1 (`120e8da`): in `_stopEpoch` with `_lossAmount != 0`, positive `_interest` (other
///    than `0` or sentinel `1`) and `_isRequestingAllFunds` revert with `NotAllowed()`, and
///    `expectedEpochInterest` is set to `_pendingWithdrawFees` so borrower interest is not distributed
///    or performance-fee-taxed before burning `_lossAmount`.
contract Price1ManagementFeeBBTest is ParetoVaultFixture {
  uint256 internal constant MGMT_FEE = 2000; // 2% per year, the setFeeParams cap (MAX_FEE / 10)
  uint256 internal constant SPLIT = 80000; // 80% of positive gains to AA
  uint256 internal constant YEAR_X_FULL_ALLOC = 3153600000000; // FULL_ALLOC * 365 days

  bytes4 internal constant DEFAULT_SEL = bytes4(keccak256("Default()"));
  bytes4 internal constant NOT_ALLOWED_SEL = bytes4(keccak256("NotAllowed()"));

  // -------------------------------------------------------------------------
  // helpers
  // -------------------------------------------------------------------------

  /// @dev Two-tranche vault (AA + BB), BB deposits enabled, optional AYS, `fee` / `managementFee` given.
  function _deployTwoTranche(uint256 apr, bool ays, uint256 perfFee, uint256 mgmtFee) internal {
    vm.warp(DEPLOY_TIMESTAMP);
    underlying = new MockERC20("Mock USD", "mUSD", 18);
    strategy = IdleCreditVault(address(new TestProxy(address(new IdleCreditVault()))));
    strategy.initialize(address(underlying), owner, manager, borrower, "TEST", apr);
    cdo = IdleCDOEpochVariant(address(new TestProxy(address(new IdleCDOEpochVariant()))));
    cdo.initialize(0, address(underlying), govFund, owner, address(0), address(strategy), SPLIT);
    vm.startPrank(owner);
    strategy.setWhitelistedCDO(address(cdo));
    cdo.setFeeParams(feeReceiver, perfFee, 0, mgmtFee);
    cdo.setBBDepositEnabled(true);
    cdo.setIsAYSActive(ays);
    vm.stopPrank();
  }

  function _depositBB(address user, uint256 amount) internal returns (uint256 minted) {
    underlying.mint(user, amount);
    vm.startPrank(user);
    underlying.approve(address(cdo), amount);
    minted = cdo.depositBB(amount);
    vm.stopPrank();
  }

  function _fundBorrower() internal {
    underlying.mint(borrower, 1_000_000e18);
    vm.prank(borrower);
    underlying.approve(address(cdo), type(uint256).max);
  }

  function _mgmt(uint256 nav, uint256 dt) internal pure returns (uint256) {
    return nav * MGMT_FEE * dt / YEAR_X_FULL_ALLOC;
  }

  function _supply(address tranche) internal view returns (uint256) {
    return ERC20(tranche).totalSupply();
  }

  // -------------------------------------------------------------------------
  // MGMT-BB-1 (remediated: pro-rata management fee across AA and BB)
  // -------------------------------------------------------------------------

  function _runBufferProRataFee(bool ays)
    internal
    returns (uint256 priceAABefore, uint256 priceAAAfter, uint256 navAADrop, uint256 navBBDrop, uint256 feeBooked)
  {
    _deployTwoTranche(0, ays, 0, MGMT_FEE);
    _depositAA(alice, 900e18);
    _depositBB(carol, 100e18);

    // Advance past epoch 1 so `epochNumber() == 1` (epoch 0 waives management fees in PR #112).
    _startEpoch();
    _fundBorrower();
    vm.warp(cdo.epochEndDate());
    vm.prank(manager);
    cdo.stopEpoch(0, 0);
    assertFalse(cdo.isEpochRunning(), "buffer: no epoch running");

    uint256 navAABefore = cdo.lastNAVAA();
    uint256 navBBBefore = cdo.lastNAVBB();
    uint256 lastNavBefore = navAABefore + navBBBefore;
    priceAABefore = cdo.priceAA();
    uint256 priceBBBefore = cdo.priceBB();
    uint256 feesBefore = cdo.unclaimedFees();

    vm.warp(block.timestamp + 30 days);
    _depositAA(bob, 1e18);

    feeBooked = cdo.unclaimedFees() - feesBefore;
    assertEq(feeBooked, _mgmt(lastNavBefore, 30 days), "fee = NAV * mgmtFee * dt / (FULL_ALLOC * 365d)");

    uint256 expectedBBFee = feeBooked * navBBBefore / lastNavBefore;
    uint256 expectedAAFee = feeBooked - expectedBBFee;

    navBBDrop = navBBBefore - cdo.lastNAVBB();
    navAADrop = (navAABefore + 1e18) - cdo.lastNAVAA();
    assertEq(navBBDrop, expectedBBFee, "BB NAV pays pro-rata management fee");
    assertEq(navAADrop, expectedAAFee, "AA NAV pays pro-rata management fee");

    priceAAAfter = cdo.priceAA();
    assertGt(priceAABefore, priceAAAfter, "priceAA drops pro-rata with management fee");
    assertGt(priceBBBefore, cdo.priceBB(), "priceBB drops pro-rata with management fee");
    assertEq(cdo.pendingManagementFees(), 0, "pendingManagementFees cleared by _updateAccounting");
  }

  function test_MGMT_BB_1_remediated_bufferManagementFeeSplitProRataAcrossAAAndBB() public {
    (uint256 pA0, uint256 pA1, uint256 aaDrop, uint256 bbDrop, uint256 feeBooked) =
      _runBufferProRataFee(true);
    (uint256 cA0, uint256 cA1, uint256 cAADrop, uint256 cBBDrop, uint256 cFee) =
      _runBufferProRataFee(false);
    assertEq(pA0, cA0, "same pre priceAA");
    assertEq(pA1, cA1, "same post priceAA");
    assertEq(aaDrop, cAADrop, "same AA pro-rata fee");
    assertEq(bbDrop, cBBDrop, "same BB pro-rata fee");
    assertEq(feeBooked, cFee, "same total fee");
    assertGt(aaDrop, bbDrop * 8, "90/10 NAV split charges ~90% of fee to AA");
  }

  // -------------------------------------------------------------------------
  // MGMT-BB-2 (remediated: tiny BB is not wiped by AA's management fee)
  // -------------------------------------------------------------------------

  function test_MGMT_BB_2_remediated_tinyBBNotWipedByManagementFeeAndStopEpochSucceeds() public {
    _deployTwoTranche(1e18, false, 0, MGMT_FEE);
    _depositAA(alice, 1_000e18);
    _depositBB(carol, 1e15);
    _startEpoch();

    _fundBorrower();
    vm.warp(cdo.epochEndDate());
    uint256 epochFee = _mgmt(1_000e18 + 1e15, cdo.epochEndDate() - DEPLOY_TIMESTAMP);
    assertGt(epochFee, cdo.expectedEpochInterest() + cdo.lastNAVBB(), "total fee exceeds interest + tiny BB NAV");

    // In PR #112, BB pays only `bbFee = epochFee * 1e15 / (1000e18 + 1e15) << 1e15`,
    // while positive economic `totalGain` (`interest > 0`) credits BB 20% of `interest`.
    // `stopEpoch` succeeds without reverting `Default()`.
    vm.prank(manager);
    cdo.stopEpoch(1e18, 0);
    assertFalse(cdo.isEpochRunning(), "stopEpoch succeeded cleanly");
    assertFalse(cdo.paused(), "vault not paused");
    assertGt(cdo.lastNAVBB(), 0, "tiny BB NAV survived");
    assertGt(cdo.priceBB(), 0, "priceBB stays positive");

    // Subsequent buffer user actions also succeed without reverting `Default()`.
    vm.warp(block.timestamp + 1 days);
    _depositAA(bob, 1e18);
    assertGt(cdo.lastNAVBB(), 0, "tiny BB NAV survives buffer deposit");
  }

  // -------------------------------------------------------------------------
  // MGMT-BB-3 (remediated: BB wipe triggers emergency shutdown)
  // -------------------------------------------------------------------------

  function test_MGMT_BB_3_remediated_bbWipeTriggersEmergencyShutdownAndZeroVirtualPrice() public {
    _deployTwoTranche(10e18, false, 0, 0);
    _depositAA(alice, 900e18);
    _depositBB(carol, 100e18);
    _startEpoch();

    _fundBorrower();
    vm.warp(cdo.epochEndDate());
    // Register a borrower loss that exactly wipes BB (`loss == 100e18 == lastNAVBB`).
    vm.prank(manager);
    cdo.stopEpochWithDuration(10e18, 0, 30 days, 100e18);

    address bb = cdo.BBTranche();
    assertEq(cdo.lastNAVBB(), 0, "BB NAV wiped by loss");
    assertEq(cdo.priceBB(), 0, "priceBB == 0");
    assertEq(cdo.virtualPrice(bb), 0, "virtualPrice(BB) == 0 when lastNAVBB == 0");
    assertTrue(cdo.paused(), "emergency shutdown paused the vault when lastNAVBB hit 0");

    // Deposits into BB revert while paused (`PausableUpgradeable: paused`).
    underlying.mint(bob, 10e18);
    vm.startPrank(bob);
    underlying.approve(address(cdo), 10e18);
    vm.expectRevert("Pausable: paused");
    cdo.depositBB(10e18);
    vm.stopPrank();
  }

  // -------------------------------------------------------------------------
  // LOSS-ORDER-1 (remediated: loss epoch blocks interest & performance fee)
  // -------------------------------------------------------------------------

  function test_LOSS_ORDER_1_remediated_stopEpochWithLossBlocksPositiveInterestAndSkipsYieldDistribution() public {
    uint256 perfFee = 10000; // 10% performance fee
    _deployTwoTranche(10e18, false, perfFee, 0);
    _depositAA(alice, 900e18);
    _depositBB(carol, 100e18);
    _startEpoch();

    uint256 interest = cdo.expectedEpochInterest();
    uint256 loss = 50e18;
    assertGt(interest, 0, "positive expectedEpochInterest before loss");

    uint256 priceAA0 = cdo.priceAA();
    uint256 priceBB0 = cdo.priceBB();
    uint256 navAA0 = cdo.lastNAVAA();
    uint256 navBB0 = cdo.lastNAVBB();
    uint256 ownerBal0 = underlying.balanceOf(owner);

    _fundBorrower();
    vm.warp(cdo.epochEndDate());

    // Passing positive `_interest` (> 1) alongside `_lossAmount != 0` reverts with `NotAllowed()`.
    vm.prank(manager);
    vm.expectRevert(NOT_ALLOWED_SEL);
    cdo.stopEpochWithDuration(10e18, interest, 30 days, loss);

    // Passing `_interest = 0` with `_lossAmount = 50e18` zeroes `expectedEpochInterest` (no withdraw fees),
    // charges 0 performance fee, leaves AA untouched, and applies `loss` directly to BB.
    vm.prank(manager);
    cdo.stopEpochWithDuration(10e18, 0, 30 days, loss);
    assertFalse(cdo.isEpochRunning(), "stop succeeded");

    assertEq(underlying.balanceOf(owner) - ownerBal0, 0, "no performance fee charged on a loss epoch");
    assertEq(cdo.lastEpochInterest(), 0, "no borrower interest distributed on a loss epoch");
    assertEq(cdo.lastNAVAA(), navAA0, "AA NAV unchanged when loss <= BB NAV");
    assertEq(cdo.lastNAVBB(), navBB0 - loss, "BB NAV absorbs the borrower loss");
    assertEq(cdo.priceAA(), priceAA0, "priceAA unchanged");
    assertGt(priceBB0, cdo.priceBB(), "priceBB reduced by loss");
  }
}
