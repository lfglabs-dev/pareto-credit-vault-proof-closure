// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

/// @title CE-APR-1 remediation & APR-BUFFER-BYPASS-1 (pinned Solidity 440fe500bf)
/// @notice Verifies PR #112's fix (`6703f28`) for guarantee APR-1 and demonstrates the
/// residual buffer-period bypass (`APR-BUFFER-BYPASS-1`).
///
/// Owner statement (audit/guarantees.yaml, APR-1):
///   "Once epoch starts, APR inputs USED for calculations stay fixed; next-epoch
///    updates cannot alter running-epoch interest."
///
/// In PR #112 (`440fe500bf`), `IdleCreditVault.setApr` (L260-272) checks
/// `if (_cdo != address(0) && msg.sender != _cdo && IdleCDOEpochVariant(_cdo).isEpochRunning()) revert NotAllowed()`.
/// All direct manager `setApr` / `setAprs` / `setAprsWithBuffer` calls while `isEpochRunning`
/// now revert, preserving the start-of-epoch APR across mid-epoch deposits and withdraw quotes.
///
/// Residual finding (`APR-BUFFER-BYPASS-1`): during the buffer (`isEpochRunning == false`),
/// `manager` can still call `strategy.setApr(lowApr)` directly instead of `cdo.updateApr(lowApr)`,
/// lowering the upcoming epoch's APR below `lastEpochApr - instantWithdrawAprDelta` without
/// setting `allowInstantWithdraw = true` or pulling instant-withdraw funds from the borrower.
contract Apr1CounterexampleTest is ParetoVaultFixture {
  /// @dev Initial unscaled APR, 1e18 = 100%. `_additionalInit` scales it by (epoch+buffer)/epoch.
  uint256 internal constant INITIAL_APR = 10e18;
  /// @dev Mid-epoch APR the manager attempts to move to. Below `DEFAULT_MAX_APR` (20e18).
  uint256 internal constant MID_EPOCH_APR = 19e18;

  uint256 internal constant SEED_DEPOSIT = 1_000e18;
  uint256 internal constant MID_EPOCH_DEPOSIT = 500e18;

  bytes4 internal constant NOT_ALLOWED_SEL = bytes4(keccak256("NotAllowed()"));

  /// @notice `setApr` reverts with `NotAllowed()` when called by `manager` while `isEpochRunning`.
  function test_CE_APR_1_remediated_managerSetAprRevertsWhileEpochRunning() public {
    _deployVault(INITIAL_APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();

    assertTrue(cdo.isEpochRunning(), "epoch must be running");
    uint256 aprBefore = strategy.getApr();
    uint256 cdoAprBefore = cdo.getApr(cdo.AATranche());

    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(manager);
    strategy.setApr(MID_EPOCH_APR);

    assertTrue(cdo.isEpochRunning(), "epoch must still be running");
    assertEq(strategy.getApr(), aprBefore, "strategy.getApr unchanged");
    assertEq(cdo.getApr(cdo.AATranche()), cdoAprBefore, "cdo-side apr reader unchanged");
  }

  /// @notice `setAprs` and `setAprsWithBuffer` also revert mid-epoch via `setApr`.
  function test_CE_APR_1_remediated_setAprsAndSetAprsWithBufferRevertWhileEpochRunning() public {
    _deployVault(INITIAL_APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();

    uint256 aprBefore = strategy.getApr();
    uint256 unscaledBefore = strategy.unscaledApr();

    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(manager);
    strategy.setAprs(MID_EPOCH_APR, MID_EPOCH_APR);

    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(manager);
    strategy.setAprsWithBuffer(MID_EPOCH_APR, 30 days, 5 days);

    assertEq(strategy.getApr(), aprBefore, "scaled APR frozen");
    assertEq(strategy.unscaledApr(), unscaledBefore, "unscaledApr write rolled back");
  }

  /// @notice Stranger, over-cap, and mid-epoch manager calls are all rejected; CDO rollover succeeds.
  function test_CE_APR_1_remediated_callerCapAndEpochGuardsAllActive() public {
    _deployVault(INITIAL_APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();

    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(alice);
    strategy.setApr(MID_EPOCH_APR);

    uint256 overCap = strategy.maxApr() + 1;
    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(manager);
    strategy.setApr(overCap);

    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(manager);
    strategy.setApr(MID_EPOCH_APR);

    assertEq(strategy.getApr(), _scaled(INITIAL_APR), "no rejected call may move the apr");

    // Epoch rollover via CDO sets `isEpochRunning = false` before `_setScaledApr(_newApr)`.
    _stopEpochFunded(9e18);
    assertFalse(cdo.isEpochRunning(), "epoch closed");
    assertEq(strategy.unscaledApr(), 9e18, "next epoch unscaled APR updated by stopEpoch");
  }

  /// @notice Mid-epoch `depositDuringEpoch` interest is locked to the start-of-epoch APR.
  function test_CE_APR_1_remediated_midEpochDepositUsesStartOfEpochApr() public {
    _deployVault(INITIAL_APR);
    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);

    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();

    uint256 startApr = strategy.getApr();
    vm.warp(cdo.epochEndDate() - 10 days);

    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(manager);
    strategy.setApr(MID_EPOCH_APR);

    uint256 expectedBefore = cdo.expectedEpochInterest();
    underlying.mint(bob, MID_EPOCH_DEPOSIT);
    vm.startPrank(bob);
    underlying.approve(address(cdo), MID_EPOCH_DEPOSIT);
    cdo.depositDuringEpoch(MID_EPOCH_DEPOSIT, cdo.AATranche());
    vm.stopPrank();

    uint256 interestAdded = cdo.expectedEpochInterest() - expectedBefore;
    assertEq(interestAdded, _expectedDepositInterest(MID_EPOCH_DEPOSIT, startApr), "credits start-of-epoch APR");
  }

  /// @notice `maxWithdrawable` and `expectedEpochInterest` stay aligned to the start-of-epoch APR.
  function test_CE_APR_1_remediated_withdrawQuoteAndCachedInterestStayAligned() public {
    _deployVault(INITIAL_APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();

    address aa = cdo.AATranche();
    uint256 quoteAtStart = cdo.maxWithdrawable(alice, aa);
    uint256 cachedInterest = cdo.expectedEpochInterest();

    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(manager);
    strategy.setApr(MID_EPOCH_APR);

    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(manager);
    strategy.setApr(1e18);

    assertEq(cdo.maxWithdrawable(alice, aa), quoteAtStart, "withdraw quote locked");
    assertEq(cdo.expectedEpochInterest(), cachedInterest, "cached interest locked");
  }

  // ---------------------------------------------------------------------
  // APR-BUFFER-BYPASS-1 (new Low finding at 440fe500bf)
  // ---------------------------------------------------------------------

  /// @notice During the buffer (`isEpochRunning == false`), direct 1-arg `strategy.setApr(lowScaledApr)`
  /// lowers `lastApr` (`getApr()`) for the upcoming epoch without updating `unscaledApr`.
  /// Because `requestWithdraw` compares `lastEpochApr > creditVault.unscaledApr() + instantWithdrawAprDelta`
  /// while `startEpoch` computes `expectedEpochInterest` from `getApr()` (`lastApr`), LPs are routed
  /// to the normal epoch-end withdraw queue instead of the instant-withdraw queue, yet the next epoch
  /// starts and accrues interest at the reduced APR.
  function test_APR_BUFFER_BYPASS_1_directSetAprInBufferSkipsInstantWithdrawWindow() public {
    _deployVault(INITIAL_APR);
    vm.prank(owner);
    // Enable instant withdraws on APR drops > 1% (`instantWithdrawAprDelta = 1e18`), 3-day window.
    cdo.setInstantWithdrawParams(3 days, 1e18, false);

    _depositAA(alice, SEED_DEPOSIT);
    _depositAA(bob, SEED_DEPOSIT);
    _startEpoch();
    // Close epoch 1 keeping APR at 10% -> no APR drop at stopEpoch.
    _stopEpochFunded(INITIAL_APR);

    assertFalse(cdo.isEpochRunning(), "in buffer period");
    assertEq(cdo.lastEpochApr(), INITIAL_APR, "lastEpochApr recorded at 10%");
    assertEq(strategy.unscaledApr(), INITIAL_APR, "unscaledApr at 10%");

    // Manager calls 1-arg `strategy.setApr(_scaled(2e18))` directly during the buffer:
    // `lastApr` drops to `_scaled(2%)`, while `unscaledApr` stays stale at `10%`.
    uint256 lowApr = 2e18;
    vm.prank(manager);
    strategy.setApr(_scaled(lowApr));

    assertEq(strategy.getApr(), _scaled(lowApr), "effective strategy APR dropped to scaled 2%");
    assertEq(strategy.unscaledApr(), INITIAL_APR, "stale unscaledApr remains 10%");

    // Alice's requestWithdraw during the buffer sees `unscaledApr == 10%` and is routed to the
    // normal epoch-end queue instead of the instant-withdraw queue (and paid 2% receipt interest).
    address aa = cdo.AATranche();
    uint256 aliceShares = ERC20(aa).balanceOf(alice);
    vm.prank(alice);
    cdo.requestWithdraw(aliceShares, aa);
    assertEq(strategy.instantWithdrawsRequests(alice), 0, "no instant withdraw queued");
    assertGt(strategy.withdrawsRequests(alice), 0, "routed to normal epoch-end withdraw queue");

    // When the next epoch starts, `expectedEpochInterest` for Bob's remaining 1000e18 NAV is
    // computed from `getApr() == _scaled(2%)` rather than 10%.
    _warpPastBuffer();
    uint256 bobNavBeforeStart = cdo.lastNAVAA();
    _startEpoch();
    uint256 expectedAt2Pct = bobNavBeforeStart * (_scaled(lowApr) / 100) * DEFAULT_EPOCH_DURATION / (365 days * ONE_TRANCHE_TOKEN);
    assertEq(cdo.expectedEpochInterest(), expectedAt2Pct, "epoch 2 accrues at 2% despite denying instant withdraw");
  }

  /// @notice `_additionalInit` scales the initial APR by (epochDuration + bufferPeriod) / epochDuration.
  function _scaled(uint256 apr) internal pure returns (uint256) {
    return apr * (DEFAULT_EPOCH_DURATION + DEFAULT_BUFFER_PERIOD) / DEFAULT_EPOCH_DURATION;
  }

  /// @notice Re-implementation of the pinned `depositDuringEpoch` interest formula.
  function _expectedDepositInterest(uint256 amount, uint256 apr) internal view returns (uint256) {
    uint256 epochDuration = cdo.epochDuration();
    uint256 buffer = cdo.bufferPeriod();
    uint256 remaining = cdo.epochEndDate() - block.timestamp;
    uint256 full = amount * (apr / 100) * epochDuration / (365 days * ONE_TRANCHE_TOKEN);
    return full * (remaining + buffer) / (epochDuration + buffer);
  }
}
