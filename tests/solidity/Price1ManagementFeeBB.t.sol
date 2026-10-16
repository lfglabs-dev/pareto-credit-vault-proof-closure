// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

/// @title Management fee x BB tranche, and `_stopEpoch` loss ordering (pinned Solidity 54502d1)
/// @notice Concrete replays on the vendored contracts, behind the fixture proxy:
///  * MGMT-BB-1: `_accrueManagementFee` (IdleCDOCreditVault L552-555) books the fee into
///    `unclaimedFees`, so `_updateAccounting` sees `totalGain = -mgmtFee < 0`. `_virtualPriceAux`
///    (L287-337) routes a non-positive gain through the BB-first loss branch (L329-333): while
///    `mgmtFee < lastNAVBB`, BB absorbs 100% of the fee and AA's gain is 0. The view
///    `maxWithdrawable` (IdleCDOEpochVariant L911-918) still deducts a pro-rata fee on the AA
///    holder's value (L913).
///  * MGMT-BB-2: when `0 < lastNAVBB <= mgmtFee`, the same branch makes `-_totalBBGain >= _lastNAVBB`
///    (L240) and, with `skipDefaultCheck == false`, reverts `Default()` (L242) although no
///    borrower loss occurred. Inside `_stopEpoch` the call is L436, in the `try` success block,
///    so the revert is not caught (L501 `catch` only covers the external `getFundsFromBorrower`).
///  * MGMT-BB-3: once `lastNAVBB == 0` with BB supply > 0, L319 pins BB's gain to 0 forever, so
///    `priceBB` stays 0 after profitable epochs and `depositBB` divides by zero in
///    `_mintSharesAtCurrPrice` (L346).
///  * LOSS-ORDER-1: in `_stopEpoch` with `_lossAmount > 0`, L436 `_updateAccounting` and L439-460
///    fee collection run on the gross interest before L496-500 burn the loss and force accounting.
contract Price1ManagementFeeBBTest is ParetoVaultFixture {
  uint256 internal constant MGMT_FEE = 2000; // 2% per year, the setFeeParams cap (MAX_FEE / 10)
  uint256 internal constant SPLIT = 80000; // 80% of positive gains to AA
  uint256 internal constant YEAR_X_FULL_ALLOC = 3153600000000; // FULL_ALLOC * 365 days (L559-560)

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

  function _skipDefaultCheck() internal view returns (bool) {
    // IdleCDOStorage.skipDefaultCheck: slot 211, byte offset 23 (forge inspect storageLayout)
    return (uint256(vm.load(address(cdo), bytes32(uint256(211)))) >> (23 * 8)) & 0xff == 1;
  }

  function _supply(address tranche) internal view returns (uint256) {
    return ERC20(tranche).totalSupply();
  }

  // -------------------------------------------------------------------------
  // MGMT-BB-1
  // -------------------------------------------------------------------------

  /// @dev Returns (AA price delta, BB price drop, BB NAV drop, fee booked, maxWithdrawable before/after).
  function _runBufferFeeAbsorption(bool ays)
    internal
    returns (uint256 priceAABefore, uint256 priceAAAfter, uint256 navBBDrop, uint256 feeBooked, uint256 mwBefore, uint256 mwAfter)
  {
    // APR 0 makes the projected interest in maxWithdrawable zero, so the view is exactly
    // value - fee_L913(value) - fee_receipt(value - fee_L913(value)).
    _deployTwoTranche(0, ays, 0, MGMT_FEE);
    _depositAA(alice, 900e18);
    _depositBB(carol, 100e18);
    assertFalse(cdo.isEpochRunning(), "buffer: no epoch running");

    vm.warp(block.timestamp + 30 days);
    priceAABefore = cdo.priceAA();
    uint256 priceBBBefore = cdo.priceBB();
    uint256 navAABefore = cdo.lastNAVAA();
    uint256 navBBBefore = cdo.lastNAVBB();
    uint256 feesBefore = cdo.unclaimedFees();
    mwBefore = cdo.maxWithdrawable(alice, cdo.AATranche());

    // Pro-rata fee that the view charges alice at L913 (her whole AA position).
    uint256 aliceValue = ERC20(cdo.AATranche()).balanceOf(alice) * priceAABefore / ONE_TRANCHE_TOKEN;
    uint256 viewFeeL913 = _mgmt(aliceValue, 30 days);
    assertGt(viewFeeL913, 0, "view deducts a positive pro-rata fee");

    // Any ordinary buffer interaction runs _updateAccounting; use a 1-token AA deposit by bob.
    _depositAA(bob, 1e18);

    feeBooked = cdo.unclaimedFees() - feesBefore;
    assertEq(feeBooked, _mgmt(1000e18, 30 days), "fee = NAV * mgmtFee * dt / (FULL_ALLOC * 365d)");
    assertGt(navBBBefore, feeBooked, "precondition: mgmtFee < lastNAVBB (no BB wipe)");

    priceAAAfter = cdo.priceAA();
    // AA: _totalTrancheGain = totalGain - totalBBLoss = 0  -> NAV only grows by bob's principal
    assertEq(cdo.lastNAVAA(), navAABefore + 1e18, "AA NAV absorbs 0 of the fee");
    assertEq(priceAAAfter, priceAABefore, "priceAA flat");
    // BB: _totalTrancheGain = totalGain = -mgmtFee
    navBBDrop = navBBBefore - cdo.lastNAVBB();
    assertEq(navBBDrop, feeBooked, "BB NAV absorbs 100% of the fee");
    assertEq(
      cdo.priceBB(),
      (navBBBefore - feeBooked) * ONE_TRANCHE_TOKEN / _supply(cdo.BBTranche()),
      "priceBB recomputed from BB NAV - full fee"
    );
    assertGt(priceBBBefore, cdo.priceBB(), "priceBB dropped");

    // View vs accounting: the view projected that alice would pay viewFeeL913; accounting charged AA 0.
    mwAfter = cdo.maxWithdrawable(alice, cdo.AATranche());
    assertGt(mwAfter, mwBefore, "view value rises with no gain: the fee it deducted was never charged to AA");
    uint256 dur = 30 days; // _withdrawRequestManagementFeeDuration: buffer already elapsed
    assertEq(mwBefore, aliceValue - viewFeeL913 - _mgmt(aliceValue - viewFeeL913, dur), "pre-accounting view formula");
    assertEq(mwAfter, aliceValue - _mgmt(aliceValue, dur), "post-accounting view formula");
  }

  function test_BufferDepositWithAYS_BB_AbsorbsAllManagementFee() public {
    (uint256 pA0, uint256 pA1, uint256 bbDrop, uint256 feeBooked, uint256 mw0, uint256 mw1) =
      _runBufferFeeAbsorption(true);
    // Control: the BB-first fee absorption does not depend on AYS (L329-333 ignore the split ratio).
    (uint256 cA0, uint256 cA1, uint256 cDrop, uint256 cFee, uint256 cmw0, uint256 cmw1) =
      _runBufferFeeAbsorption(false);
    assertEq(pA0, cA0, "same pre price");
    assertEq(pA1, cA1, "same post priceAA");
    assertEq(bbDrop, cDrop, "same BB drop");
    assertEq(feeBooked, cFee, "same fee");
    assertEq(mw0, cmw0, "same view before");
    assertEq(mw1, cmw1, "same view after");
  }

  // -------------------------------------------------------------------------
  // MGMT-BB-2
  // -------------------------------------------------------------------------

  function test_TinyBB_ManagementFee_TriggersSpuriousVaultDefault_And_BlocksStopEpoch() public {
    // --- (a) buffer user actions -------------------------------------------------------
    _deployTwoTranche(0, false, 0, MGMT_FEE);
    _depositAA(alice, 1_000e18);
    _depositBB(carol, 1e15);
    vm.warp(block.timestamp + 1 days);
    uint256 fee = _mgmt(1_000e18 + 1e15, 1 days);
    assertGt(fee, cdo.lastNAVBB(), "precondition: 0 < lastNAVBB <= mgmtFee");
    assertFalse(_skipDefaultCheck(), "precondition: skipDefaultCheck == false");

    address aa = cdo.AATranche();
    underlying.mint(bob, 1e18);
    vm.startPrank(bob);
    underlying.approve(address(cdo), 1e18);
    vm.expectRevert(DEFAULT_SEL);
    cdo.depositAA(1e18);
    vm.stopPrank();

    uint256 aliceBal = ERC20(aa).balanceOf(alice);
    vm.prank(alice);
    vm.expectRevert(DEFAULT_SEL);
    cdo.requestWithdraw(aliceBal, aa);

    // The reverted calls persist nothing: lastNAVBB is still the tiny positive value.
    assertEq(cdo.lastNAVBB(), 1e15, "revert rolled back the BB wipe");

    // Owner/guardian updateAccounting does NOT revert: _forceUpdateAccounting sets skipDefaultCheck,
    // so the same branch crystallizes the wipe and calls _emergencyShutdown(true) instead.
    vm.prank(owner);
    cdo.updateAccounting();
    assertEq(cdo.lastNAVBB(), 0, "forced accounting wipes BB on fee alone");
    assertEq(cdo.priceBB(), 0, "priceBB = 0");
    assertTrue(_skipDefaultCheck(), "emergency shutdown persisted");
    assertTrue(cdo.paused(), "deposits paused");
    assertFalse(cdo.defaulted(), "no borrower default was ever registered");

    // --- (b) stopEpoch on a low-interest epoch -----------------------------------------
    // Scaled APR 1% (< 2% management fee): epoch interest does not cover the fee.
    _deployTwoTranche(1e18, false, 0, MGMT_FEE);
    _depositAA(alice, 1_000e18);
    _depositBB(carol, 1e15);
    _startEpoch();
    uint256 interest = cdo.expectedEpochInterest();
    assertGt(interest, 0, "positive epoch interest");
    _fundBorrower();
    vm.warp(cdo.epochEndDate());
    uint256 epochFee = _mgmt(1_000e18 + 1e15, cdo.epochEndDate() - DEPLOY_TIMESTAMP);
    assertGt(epochFee, interest + cdo.lastNAVBB(), "precondition: mgmtFee - netInterest >= lastNAVBB");

    vm.prank(manager);
    vm.expectRevert(DEFAULT_SEL);
    cdo.stopEpoch(1e18, 0);
    assertTrue(cdo.isEpochRunning(), "stopEpoch blocked: epoch still running");
    assertFalse(cdo.defaulted(), "Default() at L436 is not routed to the catch/_handleBorrowerDefault");

    // stopEpochWithDuration hits the same L436 path.
    vm.prank(manager);
    vm.expectRevert(DEFAULT_SEL);
    cdo.stopEpochWithDuration(1e18, 0, 30 days, 0);

    // --- (c) same on a 0-APR epoch ------------------------------------------------------
    _deployTwoTranche(0, false, 0, MGMT_FEE);
    _depositAA(alice, 1_000e18);
    _depositBB(carol, 1e15);
    _startEpoch();
    assertEq(cdo.expectedEpochInterest(), 0, "APR0 epoch: no interest");
    _fundBorrower();
    vm.warp(cdo.epochEndDate());
    vm.prank(manager);
    vm.expectRevert(DEFAULT_SEL);
    cdo.stopEpoch(0, 0);
    assertTrue(cdo.isEpochRunning(), "APR0 stopEpoch blocked");

    // Only exit: owner forces accounting mid-epoch (wipes BB, shuts down), then stopEpoch succeeds
    // but leaves the vault paused because skipDefaultCheck is now true (L478-483).
    vm.prank(owner);
    cdo.updateAccounting();
    assertEq(cdo.lastNAVBB(), 0, "BB wiped by forced accounting");
    vm.prank(manager);
    cdo.stopEpoch(0, 0);
    assertFalse(cdo.isEpochRunning(), "stop succeeds after the forced wipe");
    assertTrue(cdo.paused(), "but the vault stays paused until restoreOperations");
  }

  // -------------------------------------------------------------------------
  // MGMT-BB-3
  // -------------------------------------------------------------------------

  function test_WipedBB_PermanentlyBricksBBTranche() public {
    _deployTwoTranche(10e18, false, 0, MGMT_FEE);
    _depositAA(alice, 1_000e18);
    _depositBB(carol, 1e15);
    vm.warp(block.timestamp + 1 days);
    // Reach lastNAVBB == 0 with BB supply > 0 through the skipDefaultCheck == true path.
    vm.prank(owner);
    cdo.updateAccounting();
    address bb = cdo.BBTranche();
    assertEq(cdo.lastNAVBB(), 0, "BB NAV wiped");
    assertGt(_supply(bb), 0, "BB supply still outstanding");
    assertEq(cdo.priceBB(), 0, "priceBB = 0");

    // Owner restores operations (allowed: priceAA != 0) and a profitable epoch runs.
    vm.prank(owner);
    cdo.restoreOperations();
    uint256 priceAABefore = cdo.priceAA();
    _startEpoch();
    assertGt(cdo.expectedEpochInterest(), 0, "profitable epoch");
    _stopEpochFunded(10e18);
    assertFalse(cdo.isEpochRunning(), "epoch settled");

    // L321-322: AA is the only class with saved NAV, so it receives the whole gain;
    // L319-320: BB has lastTrancheNAV == 0, so its gain is pinned to 0.
    assertGt(cdo.priceAA(), priceAABefore, "AA earned the epoch interest");
    assertEq(cdo.lastNAVBB(), 0, "BB NAV still 0 after a profitable epoch");
    assertEq(cdo.priceBB(), 0, "priceBB still 0");
    assertEq(cdo.virtualPrice(bb), 0, "virtual BB price 0");

    // A second profitable epoch changes nothing for BB.
    _warpPastBuffer();
    _startEpoch();
    _stopEpochFunded(10e18);
    assertEq(cdo.priceBB(), 0, "priceBB permanently 0");

    // depositBB: _tranchePrice(BB) returns the saved 0 price (supply > 0) -> L346 divides by zero.
    underlying.mint(bob, 10e18);
    vm.startPrank(bob);
    underlying.approve(address(cdo), 10e18);
    vm.expectRevert(abi.encodeWithSignature("Panic(uint256)", 0x12));
    cdo.depositBB(10e18);
    vm.stopPrank();
  }

  // -------------------------------------------------------------------------
  // LOSS-ORDER-1
  // -------------------------------------------------------------------------

  function test_StopEpoch_WithLossAmount_DistributesInterestAndFeeBeforeBurningLoss() public {
    uint256 perfFee = 10000; // 10% performance fee
    _deployTwoTranche(10e18, false, perfFee, 0);
    _depositAA(alice, 900e18);
    _depositBB(carol, 100e18);
    _startEpoch();

    uint256 interest = cdo.expectedEpochInterest(); // +I
    uint256 loss = interest; // -I: economic net result of the epoch is exactly zero
    assertGt(interest, 0, "positive interest");

    uint256 priceAA0 = cdo.priceAA();
    uint256 priceBB0 = cdo.priceBB();
    uint256 navAA0 = cdo.lastNAVAA();
    uint256 navBB0 = cdo.lastNAVBB();
    uint256 ownerBal0 = underlying.balanceOf(owner);

    _fundBorrower();
    vm.warp(cdo.epochEndDate());
    vm.prank(manager);
    cdo.stopEpochWithDuration(10e18, 0, 30 days, loss);
    assertFalse(cdo.isEpochRunning(), "stop succeeded");

    // L436 + L439-460: the performance fee was taken on the GROSS interest before the burn.
    uint256 feePaid = underlying.balanceOf(owner) - ownerBal0; // feeSplit = 0 -> all to owner
    uint256 netGain = interest - interest * perfFee / FULL_ALLOC;
    assertEq(feePaid, interest - netGain, "fee = 10% of gross interest although net result is 0");
    assertEq(cdo.lastEpochInterest(), interest - feePaid, "lastEpochInterest counts gross interest");
    assertEq(cdo.unclaimedFees(), 0, "fee paid out in cash");

    // L436 split the net gain 80/20, then L496-500 applied the full loss BB-first.
    uint256 gainBB = netGain * (FULL_ALLOC - SPLIT) / FULL_ALLOC;
    uint256 gainAA = netGain - gainBB;
    assertEq(cdo.lastNAVAA(), navAA0 + gainAA, "AA keeps its interest share; loss never reaches AA");
    assertEq(cdo.lastNAVBB(), navBB0 + gainBB - loss, "BB absorbs the whole loss after its interest share");
    assertEq(cdo.lastNAVAA() + cdo.lastNAVBB(), navAA0 + navBB0 - feePaid, "total NAV = start - fee");

    assertGt(cdo.priceAA(), priceAA0, "priceAA rises in a net-zero epoch");
    assertGt(priceBB0, cdo.priceBB(), "priceBB falls in a net-zero epoch");
    assertFalse(cdo.defaulted(), "no default");
  }
}
