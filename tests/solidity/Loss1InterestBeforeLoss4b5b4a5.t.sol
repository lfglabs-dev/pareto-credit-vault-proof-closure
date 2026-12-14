// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

/// @title Regression & differential tests for `Idle-Labs/idle-tranches @ 4b5b4a5`
/// @notice Covers semantic changes from commits `d350209270`, `0f1a0131b9`, and `4b5b4a5b90`:
/// - Single-tranche fixed-rate cash & minted loss stop (`expectedEpochInterest` settled before loss)
/// - Multi-tranche loss stop still waives active interest and applies BB-first waterfall
/// - Hard-default recovery net active backing (`getContractValue()` excluding `unclaimedFees`)
/// - Edge-case witnesses (`SHERLOCK-14`, `4cbd44a`, `38bf155`, `SHERLOCK-17`)
contract Loss1InterestBeforeLoss4b5b4a5Test is ParetoVaultFixture {
  uint256 internal constant APR = 10e18; // 10%
  uint256 internal constant PERF_FEE = 10_000; // 10%
  uint256 internal constant FEE_SPLIT = 50_000; // 50%
  uint256 internal constant MGMT_FEE = 2_000; // 2% annualized

  function _fundBorrower(uint256 amount) internal {
    underlying.mint(borrower, amount);
    vm.prank(borrower);
    underlying.approve(address(cdo), type(uint256).max);
  }

  function _deploySingleTranchePastEpoch1(bool mintedMode) internal {
    _deployVault(APR);
    if (mintedMode) {
      vm.prank(owner);
      cdo.setIsInterestMinted(true);
    }
    _depositAA(alice, 1_000e18);
    _startEpoch();
    _stopEpochFunded(APR);
    _warpPastBuffer();
    assertEq(strategy.epochNumber(), 1, "epoch 1 complete so management fees accrue");

    vm.prank(owner);
    cdo.setFeeParams(feeReceiver, PERF_FEE, FEE_SPLIT, MGMT_FEE);
    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);
  }

  function _deployTwoTranche(uint256 split, uint256 perfFee, uint256 feeSplit, uint256 mgmtFee) internal {
    vm.warp(DEPLOY_TIMESTAMP);
    underlying = new MockERC20("Mock USD", "mUSD", 18);
    strategy = IdleCreditVault(address(new TestProxy(address(new IdleCreditVault()))));
    strategy.initialize(address(underlying), owner, manager, borrower, "TEST", APR);
    cdo = IdleCDOEpochVariant(address(new TestProxy(address(new IdleCDOEpochVariant()))));
    cdo.initialize(0, address(underlying), govFund, owner, address(0), address(strategy), split);
    vm.prank(owner);
    strategy.setWhitelistedCDO(address(cdo));
    vm.prank(owner);
    cdo.setFeeParams(feeReceiver, perfFee, feeSplit, mgmtFee);
    vm.prank(owner);
    cdo.setBBDepositEnabled(true);
  }

  function _depositBB(address user, uint256 amount) internal returns (uint256 minted) {
    underlying.mint(user, amount);
    vm.startPrank(user);
    underlying.approve(address(cdo), amount);
    minted = cdo.depositBB(amount);
    vm.stopPrank();
  }

  function _ddeAA(address user, uint256 amount) internal returns (uint256 minted) {
    underlying.mint(user, amount);
    vm.startPrank(user);
    underlying.approve(address(cdo), amount);
    minted = cdo.depositDuringEpoch(amount, cdo.AATranche());
    vm.stopPrank();
  }

  function _calcExpectedMgmtFee(uint256 nav, uint256 dt) internal view returns (uint256) {
    return nav * cdo.managementFee() * dt / 3_153_600_000_000;
  }

  function _calcPerfFee(uint256 interest, uint256 mgmtFees) internal view returns (uint256) {
    return mgmtFees < interest ? (interest - mgmtFees) * cdo.fee() / FULL_ALLOC : 0;
  }

  // ---------------------------------------------------------------------------
  // 1. Single-tranche fixed-rate cash-mode loss stop (`d350209270`)
  // ---------------------------------------------------------------------------

  struct CashLossExpect {
    uint256 expectedInterest;
    uint256 pendingFees;
    uint256 activeBasis;
    uint256 pendingBasis;
    uint256 pendingLoss;
    uint256 activeLoss;
    uint256 epochBefore;
    uint256 aliceShares;
    uint256 bobShares;
    uint256 aliceStartNav;
  }

  function _computeCashLossExpect(uint256 lossAmount) internal view returns (CashLossExpect memory ex) {
    uint256 stratBal = strategy.balanceOf(address(cdo));
    uint256 unclaimedBefore = cdo.unclaimedFees();
    uint256 accruedMgmt = _calcExpectedMgmtFee(stratBal - unclaimedBefore, block.timestamp - cdo.latestHarvestBlock());
    uint256 unclaimedPostAccrual = unclaimedBefore + accruedMgmt;
    uint256 epochMgmtFees = unclaimedPostAccrual - cdo.openingUnclaimedFees();

    ex.expectedInterest = cdo.expectedEpochInterest();
    ex.pendingFees = cdo.pendingWithdrawFees();
    uint256 activeInterest = ex.expectedInterest - ex.pendingFees;
    uint256 perfFee = _calcPerfFee(activeInterest, epochMgmtFees);

    ex.activeBasis = (stratBal - unclaimedPostAccrual) + activeInterest - perfFee;
    ex.pendingBasis = strategy.pendingWithdraws();
    ex.pendingLoss = lossAmount * ex.pendingBasis / (ex.activeBasis + ex.pendingBasis);
    ex.activeLoss = lossAmount - ex.pendingLoss;
    ex.epochBefore = strategy.epochNumber();
  }

  function test_singleTrancheFixedRate_cashMode_lossStopSettlesInterestBeforeLoss() public {
    _deploySingleTranchePastEpoch1(false);

    address aa = cdo.AATranche();
    // Carol deposits and immediately requests a partial normal withdrawal before epoch 2 starts.
    _depositAA(carol, 300e18);
    vm.prank(carol);
    cdo.requestWithdraw(150e18, aa);
    assertGt(cdo.pendingWithdrawFees(), 0, "pending withdraw fees booked");
    assertGt(strategy.pendingWithdraws(), 0, "pending withdraws booked");

    // Warp 1 day so openingUnclaimedFees > 0 at epoch 2 start.
    vm.warp(block.timestamp + 1 days);
    _startEpoch();

    uint256 aliceShares = ERC20(aa).balanceOf(alice);
    uint256 aliceStartNav = aliceShares * cdo.priceAA() / 1e18;

    // Mid-epoch depositor Bob joins halfway through the 30-day epoch.
    vm.warp(block.timestamp + 15 days);
    uint256 bobShares = _ddeAA(bob, 500e18);
    assertGt(bobShares, 0, "Bob receives mid-epoch shares");

    vm.warp(cdo.epochEndDate());
    uint256 lossAmount = 200e18;
    CashLossExpect memory ex = _computeCashLossExpect(lossAmount);
    assertEq(ex.pendingLoss + ex.activeLoss, lossAmount, "loss conservation");

    uint256 pendingToFund = ex.pendingBasis - ex.pendingLoss;
    _fundBorrower(ex.expectedInterest + pendingToFund + 1e18);
    uint256 borrowerBefore = underlying.balanceOf(borrower);

    vm.prank(manager);
    cdo.stopEpochWithDuration(APR, 0, DEFAULT_EPOCH_DURATION, lossAmount);

    // Quoted expectedEpochInterest was settled BEFORE loss allocation
    assertEq(
      borrowerBefore - underlying.balanceOf(borrower),
      ex.expectedInterest + pendingToFund,
      "borrower pays full quoted interest + loss-adjusted pending withdrawals"
    );
    assertEq(
      cdo.getContractValue(),
      ex.activeBasis - ex.activeLoss,
      "post-stop getContractValue equals A - activeLoss to the wei"
    );
    assertEq(
      strategy.lossRecoveryPriceByEpoch(ex.epochBefore),
      pendingToFund * 1e18 / ex.pendingBasis,
      "exact pending receipt recovery price"
    );
    assertGt(cdo.lastEpochInterest(), 0, "positive net active interest recorded before loss");

    // Carol claims her loss-adjusted receipt
    uint256 carolBefore = underlying.balanceOf(carol);
    vm.prank(carol);
    cdo.claimWithdrawRequest();
    assertEq(
      underlying.balanceOf(carol) - carolBefore,
      ex.pendingBasis * strategy.lossRecoveryPriceByEpoch(ex.epochBefore) / 1e18,
      "Carol receives loss-adjusted withdrawal"
    );

    // Fairness check: Alice participated for full epoch + buffer, Bob for remaining + buffer.
    // Settling quoted interest before loss means both share the loss at the same post-interest
    // price, so Bob's return per dollar is strictly below Alice's (no junior/waived subsidy).
    uint256 finalPriceAA = cdo.priceAA();
    assertGt(
      (aliceShares * finalPriceAA / 1e18) * 500e18,
      (bobShares * finalPriceAA / 1e18) * aliceStartNav,
      "initial depositor retains strictly higher return per dollar than late mid-epoch depositor"
    );
  }

  // ---------------------------------------------------------------------------
  // 2. Single-tranche fixed-rate minted-mode loss stop (`d350209270`)
  // ---------------------------------------------------------------------------

  struct MintedLossExpect {
    uint256 stratBalBefore;
    uint256 expectedInterest;
    uint256 activeBasis;
    uint256 pendingBasis;
    uint256 pendingLoss;
    uint256 activeLoss;
    uint256 pendingToFund;
    uint256 feeReceiverSharesBefore;
    uint256 ownerSharesBefore;
    uint256 epochBefore;
    uint256 borrowerBefore;
  }

  function test_singleTrancheFixedRate_mintedMode_lossStopAndFeeShareMinting() public {
    _deploySingleTranchePastEpoch1(true);

    address aa = cdo.AATranche();
    _depositAA(carol, 300e18);
    vm.prank(carol);
    cdo.requestWithdraw(150e18, aa);

    vm.warp(block.timestamp + 1 days);
    _startEpoch();

    vm.warp(block.timestamp + 15 days);
    assertGt(_ddeAA(bob, 500e18), 0, "Bob receives mid-epoch shares");

    vm.warp(cdo.epochEndDate());
    uint256 lossAmount = 200e18;

    MintedLossExpect memory ex;
    ex.stratBalBefore = strategy.balanceOf(address(cdo));
    ex.expectedInterest = cdo.expectedEpochInterest();
    ex.activeBasis = ex.stratBalBefore + ex.expectedInterest;
    ex.pendingBasis = strategy.pendingWithdraws();
    ex.pendingLoss = lossAmount * ex.pendingBasis / (ex.activeBasis + ex.pendingBasis);
    ex.activeLoss = lossAmount - ex.pendingLoss;
    assertEq(ex.pendingLoss + ex.activeLoss, lossAmount, "loss conservation");

    ex.pendingToFund = ex.pendingBasis - ex.pendingLoss;
    ex.feeReceiverSharesBefore = ERC20(aa).balanceOf(feeReceiver);
    ex.ownerSharesBefore = ERC20(aa).balanceOf(owner);
    ex.epochBefore = strategy.epochNumber();

    _fundBorrower(ex.pendingToFund + 1e18);
    ex.borrowerBefore = underlying.balanceOf(borrower);

    vm.prank(manager);
    cdo.stopEpochWithDuration(APR, 0, DEFAULT_EPOCH_DURATION, lossAmount);

    // Minted mode only pulls pendingToFund cash from borrower
    assertEq(
      ex.borrowerBefore - underlying.balanceOf(borrower),
      ex.pendingToFund,
      "minted mode pulls only loss-adjusted pending withdrawals"
    );
    // Active basis A = balanceOf(cdo) + expectedEpochInterest; post-burn NAV == A - activeLoss
    assertEq(
      cdo.getContractValue(),
      ex.activeBasis - ex.activeLoss,
      "ExplicitLossAllocation: getContractValue == A - activeLoss"
    );
    assertEq(
      strategy.balanceOf(address(cdo)),
      ex.activeBasis - ex.activeLoss,
      "minted interest minus activeLoss equals strategy token balance"
    );
    assertEq(cdo.unclaimedFees(), 0, "all fees minted into AA shares before burn");
    assertGt(ERC20(aa).balanceOf(feeReceiver), ex.feeReceiverSharesBefore, "feeReceiver received AA shares");
    assertGt(ERC20(aa).balanceOf(owner), ex.ownerSharesBefore, "owner received AA shares");
    assertEq(
      strategy.lossRecoveryPriceByEpoch(ex.epochBefore),
      ex.pendingToFund * 1e18 / ex.pendingBasis,
      "exact pending receipt recovery price in minted mode"
    );
  }

  // ---------------------------------------------------------------------------
  // 3. Multi-tranche vault loss stop still waives active interest (`d350209270`)
  // ---------------------------------------------------------------------------

  function test_multiTranche_lossStopWaivesActiveInterestAndAppliesBBFirstWaterfall() public {
    // Subcase A: activeLoss < lastNAVBB (BB absorbs full active loss, AA untouched)
    _deployTwoTranche(80_000, PERF_FEE, 0, 0);
    address aa = cdo.AATranche();
    _depositAA(alice, 800e18);
    _depositBB(bob, 200e18);
    _depositAA(carol, 200e18);
    vm.prank(carol);
    cdo.requestWithdraw(200e18, aa);
    uint256 pendingFees = cdo.pendingWithdrawFees();
    assertGt(pendingFees, 0, "pending fees booked");

    _startEpoch();
    assertGt(cdo.expectedEpochInterest(), pendingFees, "committed active interest exists before stop");
    vm.warp(cdo.epochEndDate());

    uint256 waivedBasis = cdo.getContractValue();
    assertEq(waivedBasis, 1_000e18, "waived active basis excludes active interest");
    uint256 pendingBasis = strategy.pendingWithdraws();
    uint256 lossAmount = 100e18;
    uint256 pendingLoss = lossAmount * pendingBasis / (waivedBasis + pendingBasis);
    uint256 activeLoss = lossAmount - pendingLoss;
    uint256 pendingToFund = pendingBasis - pendingLoss;

    _fundBorrower(pendingFees + pendingToFund + 1e18);
    uint256 borrowerBefore = underlying.balanceOf(borrower);
    vm.prank(manager);
    cdo.stopEpochWithDuration(APR, 0, DEFAULT_EPOCH_DURATION, lossAmount);

    assertEq(
      borrowerBefore - underlying.balanceOf(borrower),
      pendingFees + pendingToFund,
      "borrower pays only pendingWithdrawFees + pendingToFund (active interest waived)"
    );
    assertEq(cdo.lastEpochInterest(), 0, "active epoch interest waived");
    assertEq(cdo.lastNAVBB(), 200e18 - activeLoss, "BB absorbs entire activeLoss");
    assertEq(cdo.lastNAVAA(), 800e18, "AA untouched while BB absorbs loss");

    // Subcase B: activeLoss > lastNAVBB (BB wiped, AA takes only remainder)
    _deployTwoTranche(80_000, PERF_FEE, 0, 0);
    aa = cdo.AATranche();
    _depositAA(alice, 800e18);
    _depositBB(bob, 200e18);
    _depositAA(carol, 200e18);
    vm.prank(carol);
    cdo.requestWithdraw(200e18, aa);
    pendingFees = cdo.pendingWithdrawFees();

    _startEpoch();
    vm.warp(cdo.epochEndDate());

    waivedBasis = cdo.getContractValue();
    pendingBasis = strategy.pendingWithdraws();
    lossAmount = 300e18;
    pendingLoss = lossAmount * pendingBasis / (waivedBasis + pendingBasis);
    activeLoss = lossAmount - pendingLoss;
    assertGt(activeLoss, 200e18, "activeLoss exceeds BB NAV");
    pendingToFund = pendingBasis - pendingLoss;

    _fundBorrower(pendingFees + pendingToFund + 1e18);
    vm.prank(manager);
    cdo.stopEpochWithDuration(APR, 0, DEFAULT_EPOCH_DURATION, lossAmount);

    assertEq(cdo.lastEpochInterest(), 0, "active epoch interest waived");
    assertEq(cdo.lastNAVBB(), 0, "BB wiped");
    assertEq(cdo.priceBB(), 0, "BB price zeroed");
    assertTrue(cdo.paused(), "emergency shutdown paused deposits on BB wipe");
    assertFalse(cdo.allowBBWithdrawRequest(), "BB withdraw requests disabled on BB wipe");
    assertEq(cdo.lastNAVAA(), 800e18 - (activeLoss - 200e18), "AA takes only remainder after BB wipe");
  }

  // ---------------------------------------------------------------------------
  // 4. Hard-default recovery net active backing (`4b5b4a5b90`, `SHERLOCK-16`)
  // ---------------------------------------------------------------------------

  function _claimAllPostDefault(address user, address tranche) internal {
    uint256 bal = ERC20(tranche).balanceOf(user);
    vm.startPrank(user);
    cdo.requestWithdraw(bal, tranche);
    cdo.claimWithdrawRequest();
    vm.stopPrank();
  }

  function test_hardDefaultRecovery_usesNetActiveBackingAndCoversAllClaims() public {
    _deployTwoTranche(80_000, PERF_FEE, FEE_SPLIT, MGMT_FEE);

    _depositAA(alice, 800e18);
    _depositBB(bob, 200e18);
    _startEpoch();
    _stopEpochFunded(APR);
    _warpPastBuffer();

    // Carol opens a pending withdrawal before defaulted epoch 2 starts
    _depositAA(carol, 200e18);
    address aa = cdo.AATranche();
    vm.prank(carol);
    cdo.requestWithdraw(0, aa);

    vm.warp(block.timestamp + 5 days);
    _startEpoch();

    // Borrower fails to repay at epochEndDate -> hard default with unclaimedFees > 0
    vm.warp(cdo.epochEndDate());
    vm.prank(borrower);
    underlying.approve(address(cdo), 0);
    vm.prank(manager);
    cdo.stopEpoch(APR, 0);
    assertTrue(cdo.defaulted(), "vault defaulted");

    uint256 unclaimedBefore = cdo.unclaimedFees();
    assertGt(unclaimedBefore, 0, "unclaimedFees > 0 before finalization");

    uint256 activeBalance = cdo.getContractValue();
    assertEq(
      activeBalance,
      strategy.balanceOf(address(cdo)) - unclaimedBefore,
      "activeBalance excludes unclaimedFees"
    );

    uint256 activeInterest = cdo.expectedEpochInterest() - cdo.pendingWithdrawFees();
    activeInterest -= activeInterest * cdo.fee() / FULL_ALLOC;
    uint256 activeBasis = activeBalance + activeInterest;
    uint256 pendingBasis = strategy.pendingWithdraws();
    assertEq(pendingBasis, strategy.defaultPendingClaimBasis(), "pendingBasis matches");

    uint256 recoveredAmount = 500e18;
    underlying.mint(govFund, recoveredAmount);
    vm.prank(govFund);
    underlying.approve(address(strategy), recoveredAmount);

    uint256 expectedRecoveryPrice = recoveredAmount * 1e18 / (activeBasis + pendingBasis);
    uint256 expectedActiveFinalNAV = activeBasis * expectedRecoveryPrice / 1e18;

    vm.prank(manager);
    cdo.finalizeDefault(recoveredAmount, govFund);

    assertEq(strategy.defaultRecoveryPrice(), expectedRecoveryPrice, "shared recovery price");
    assertEq(cdo.getContractValue(), expectedActiveFinalNAV, "post-finalization NAV == activeFinalNAV");
    assertEq(cdo.unclaimedFees(), 0, "unclaimedFees cleared at finalization");

    // Pending receipt claimant Carol claims her recovery share
    uint256 carolBefore = underlying.balanceOf(carol);
    vm.prank(carol);
    cdo.claimWithdrawRequest();
    assertEq(
      underlying.balanceOf(carol) - carolBefore,
      pendingBasis * expectedRecoveryPrice / 1e18,
      "Carol receives pro-rata recovery"
    );

    // Active LP claimants Alice (AA) and Bob (BB) request and claim post-default; reserve covers all
    _claimAllPostDefault(alice, cdo.AATranche());
    _claimAllPostDefault(bob, cdo.BBTranche());

    assertEq(strategy.postDefaultRequests(alice), 0, "Alice post-default claim settled");
    assertEq(strategy.postDefaultRequests(bob), 0, "Bob post-default claim settled");
    assertGe(
      underlying.balanceOf(address(strategy)),
      strategy.defaultRecoveryReserve(),
      "strategy balance covers remaining recovery reserve"
    );
  }

  // ---------------------------------------------------------------------------
  // 5. Edge-case witness tests
  // ---------------------------------------------------------------------------

  /// @notice SHERLOCK-14: `setIsInterestMinted` reverts when `!isEpochRunning && lastEpochInterest != 0`.
  function test_edge_setIsInterestMintedRevertsAfterNonzeroStopUntilNextEpoch() public {
    _deployVault(APR);
    _depositAA(alice, 1_000e18);
    _startEpoch();
    _stopEpochFunded(APR);
    assertFalse(cdo.isEpochRunning(), "epoch stopped");
    assertGt(cdo.lastEpochInterest(), 0, "lastEpochInterest > 0");

    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    vm.prank(owner);
    cdo.setIsInterestMinted(true);

    // Allowed once the next epoch starts
    _warpPastBuffer();
    _startEpoch();
    assertTrue(cdo.isEpochRunning(), "next epoch running");
    vm.prank(owner);
    cdo.setIsInterestMinted(true);
    assertTrue(cdo.isInterestMinted(), "mode flipped while epoch running");
  }

  /// @notice `4cbd44a` & `38bf155`: CDO protects `strategyToken` and strategy protects underlying `token`.
  function test_edge_transferTokenProtectsStrategyTokenAndStrategyUnderlying() public {
    _deployVault(APR);
    _depositAA(alice, 100e18);

    vm.expectRevert(abi.encodeWithSignature("StrategyTokenProtected()"));
    vm.prank(owner);
    cdo.transferToken(address(strategy), 1e18);

    underlying.mint(address(strategy), 5e18);
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    vm.prank(owner);
    strategy.transferToken(address(underlying), 1e18, owner);

    // Control: unrelated ERC20 can still be rescued from both contracts
    MockERC20 stray = new MockERC20("Stray", "STR", 18);
    stray.mint(address(cdo), 10e18);
    stray.mint(address(strategy), 20e18);

    vm.prank(owner);
    cdo.transferToken(address(stray), 10e18);
    assertEq(stray.balanceOf(govFund), 10e18, "stray rescued from CDO to govFund");

    vm.prank(owner);
    strategy.transferToken(address(stray), 20e18, owner);
    assertEq(stray.balanceOf(owner), 20e18, "stray rescued from strategy to owner");
  }

  /// @notice SHERLOCK-17: `_updateAccounting` sets `trancheAPRSplitRatio = FULL_ALLOC` on BB wipe when `nav > 0` and AYS is active.
  function test_edge_bbWipeWithPositiveNavSetsTrancheAPRSplitRatioFullAlloc() public {
    _deployTwoTranche(80_000, 0, 0, 0);
    vm.prank(owner);
    cdo.setIsAYSActive(true);
    _depositAA(alice, 900e18);
    _depositBB(bob, 100e18);
    _startEpoch();
    assertNotEq(cdo.trancheAPRSplitRatio(), FULL_ALLOC, "initial split ratio below FULL_ALLOC");

    vm.warp(cdo.epochEndDate());
    _fundBorrower(1_000e18);
    vm.prank(manager);
    cdo.stopEpochWithDuration(APR, 0, DEFAULT_EPOCH_DURATION, 150e18);

    assertEq(cdo.lastNAVBB(), 0, "BB wiped");
    assertGt(cdo.getContractValue(), 0, "AA nav remains positive");
    assertEq(cdo.trancheAPRSplitRatio(), FULL_ALLOC, "trancheAPRSplitRatio set to FULL_ALLOC on BB wipe");
  }
}
