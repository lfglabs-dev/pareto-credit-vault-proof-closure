// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

/// @title CE-APR-1 -- Solidity replay of the Lean counterexample for guarantee APR-1
/// @notice Replays `audit/briefs/guarantee-apr-1.md` Result 1 on the pinned Solidity
/// (`reference/solidity`, idle-tranches `54502d1`).
///
/// Owner statement (audit/guarantees.yaml, APR-1):
///   "Once epoch starts, APR inputs USED for calculations stay fixed; next-epoch
///    updates cannot alter running-epoch interest."
///
/// The pinned `IdleCreditVault.setApr` (L225-235) checks only the caller and the
/// `maxApr` cap -- it never reads the CDO's `isEpochRunning`. The Lean artefacts
/// `manager_can_move_apr_while_epoch_runs` / `apr1_stability_refuted` therefore
/// transfer verbatim: the tests below show the manager moving the APR mid-epoch and
/// the moved value flowing into `depositDuringEpoch` and withdraw-request interest.
contract Apr1CounterexampleTest is ParetoVaultFixture {
  /// @dev Initial unscaled APR, 1e18 = 100%. `_additionalInit` scales it by (epoch+buffer)/epoch.
  uint256 internal constant INITIAL_APR = 10e18;
  /// @dev Mid-epoch APR the manager moves to. Below `DEFAULT_MAX_APR` (20e18) so the cap check passes.
  uint256 internal constant MID_EPOCH_APR = 19e18;

  uint256 internal constant SEED_DEPOSIT = 1_000e18;
  uint256 internal constant MID_EPOCH_DEPOSIT = 500e18;

  // ---------------------------------------------------------------------
  // ce_manager_setApr_moves_apr / ce_exists_move
  // ---------------------------------------------------------------------

  /// @notice The manager's `setApr` succeeds while `isEpochRunning` and moves the APR word.
  function test_CE_APR_1_managerMovesAprWhileEpochRunning() public {
    _deployVault(INITIAL_APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();

    assertTrue(cdo.isEpochRunning(), "epoch must be running");

    uint256 aprBefore = strategy.getApr();
    uint256 cdoAprBefore = cdo.getApr(cdo.AATranche());
    assertGt(aprBefore, 0, "start-of-epoch apr must be non-zero");

    // No running-epoch guard on the pinned setter: this call does not revert.
    vm.prank(manager);
    strategy.setApr(MID_EPOCH_APR);

    // ce_epoch_running: the epoch is still running across the write.
    assertTrue(cdo.isEpochRunning(), "epoch must still be running after setApr");
    // ce_manager_setApr_moves_apr: the live reader moved.
    assertEq(strategy.getApr(), MID_EPOCH_APR, "strategy.getApr must return the new apr");
    assertNotEq(strategy.getApr(), aprBefore, "apr used for calculations must have moved");
    // The CDO-side reader (`_getStrategyApr`, L610-612) sees the same moved word.
    assertNotEq(cdo.getApr(cdo.AATranche()), cdoAprBefore, "cdo-side apr reader must move too");
  }

  /// @notice `setAprs` (L206-210), which ends in `setApr`, is equally unguarded mid-epoch.
  function test_CE_APR_1_setAprsAlsoMovesAprWhileEpochRunning() public {
    _deployVault(INITIAL_APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();

    uint256 aprBefore = strategy.getApr();

    vm.prank(manager);
    strategy.setAprs(MID_EPOCH_APR, MID_EPOCH_APR);

    assertTrue(cdo.isEpochRunning(), "epoch must still be running after setAprs");
    assertEq(strategy.getApr(), MID_EPOCH_APR, "setAprs must move lastApr mid-epoch");
    assertEq(strategy.unscaledApr(), MID_EPOCH_APR, "setAprs must move unscaledApr mid-epoch");
    assertNotEq(strategy.getApr(), aprBefore, "apr used for calculations must have moved");
  }

  /// @notice Control: the caller check in `setApr` IS live, so the mid-epoch move above is not a
  /// no-op guard -- the only absent condition is the running-epoch one.
  function test_CE_APR_1_onlyTheRunningEpochGuardIsMissing() public {
    _deployVault(INITIAL_APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();

    // caller check (L228-231) rejects a stranger ...
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    vm.prank(alice);
    strategy.setApr(MID_EPOCH_APR);

    // ... and the `maxApr` cap (L232-233) rejects an over-cap value ...
    // NOTE: read the cap first; an argument-position external call would consume the expectRevert.
    uint256 overCap = strategy.maxApr() + 1;
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    vm.prank(manager);
    strategy.setApr(overCap);

    assertEq(strategy.getApr(), _scaled(INITIAL_APR), "no rejected call may move the apr");

    // ... but there is no running-epoch check, so the manager's in-cap call goes through.
    vm.prank(manager);
    strategy.setApr(MID_EPOCH_APR);
    assertTrue(cdo.isEpochRunning(), "epoch still running");
    assertEq(strategy.getApr(), MID_EPOCH_APR, "the manager's in-cap mid-epoch write succeeds");
  }

  // ---------------------------------------------------------------------
  // Consequence 1: depositDuringEpoch (L691-697) uses the moved APR
  // ---------------------------------------------------------------------

  /// @notice A mid-epoch `setApr` changes the interest `depositDuringEpoch` credits for the
  /// rest of the epoch, while the cached `expectedEpochInterest` keeps its start-of-epoch APR.
  function test_CE_APR_1_midEpochAprChangesDepositDuringEpochInterest() public {
    (uint256 baselineInterest, uint256 baselineMinted, uint256 baselineApr) = _midEpochDeposit(0);
    (uint256 movedInterest, uint256 movedMinted, uint256 movedApr) = _midEpochDeposit(MID_EPOCH_APR);

    assertNotEq(movedApr, baselineApr, "mid-epoch apr must differ from the start-of-epoch apr");

    // `_calcInterest` (L800-802) reads the live strategy APR, so the credited interest moves.
    assertGt(movedInterest, baselineInterest, "depositDuringEpoch interest must follow the moved apr");
    assertNotEq(movedMinted, baselineMinted, "minted shares must follow the moved apr");

    // Exact source formula, evaluated with the APR that is live at deposit time:
    //   interest = _calcInterest(amount) * (remaining + buffer) / (epochDuration + buffer)
    //   _calcInterest(amount) = amount * (apr / 100) * epochDuration / (365 days * 1e18)
    assertEq(movedInterest, _expectedDepositInterest(MID_EPOCH_DEPOSIT, movedApr), "moved interest must match the new-apr formula");
    assertEq(baselineInterest, _expectedDepositInterest(MID_EPOCH_DEPOSIT, baselineApr), "baseline interest must match the start-apr formula");
    assertNotEq(movedInterest, _expectedDepositInterest(MID_EPOCH_DEPOSIT, baselineApr), "moved interest must NOT match the start-of-epoch apr");
  }

  // ---------------------------------------------------------------------
  // Consequence 2: withdraw-request interest (_calcInterestWithdrawRequest, L865/L875)
  // ---------------------------------------------------------------------

  /// @notice `_calcInterestWithdrawRequest` reads the live APR, so the projected
  /// withdraw-request interest surfaced by `maxWithdrawable` moves mid-epoch in both directions.
  function test_CE_APR_1_midEpochAprChangesWithdrawRequestInterest() public {
    _deployVault(INITIAL_APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();

    address aa = cdo.AATranche();
    uint256 quoteAtStart = cdo.maxWithdrawable(alice, aa);
    assertGt(quoteAtStart, 0, "withdraw quote must be non-zero");

    vm.prank(manager);
    strategy.setApr(MID_EPOCH_APR);
    assertTrue(cdo.isEpochRunning(), "epoch must still be running");

    uint256 quoteAfterRaise = cdo.maxWithdrawable(alice, aa);
    assertGt(quoteAfterRaise, quoteAtStart, "raising the apr mid-epoch must raise withdraw-request interest");

    vm.prank(manager);
    strategy.setApr(1e18);
    assertTrue(cdo.isEpochRunning(), "epoch must still be running");

    uint256 quoteAfterDrop = cdo.maxWithdrawable(alice, aa);
    assertGt(quoteAtStart, quoteAfterDrop, "lowering the apr mid-epoch must lower withdraw-request interest");
  }

  // ---------------------------------------------------------------------
  // The two inputs diverge: cached vs live
  // ---------------------------------------------------------------------

  /// @notice `expectedEpochInterest` keeps the start-of-epoch APR while the live readers move,
  /// so the two are computed with different APRs inside the same running epoch.
  function test_CE_APR_1_cachedExpectedInterestDivergesFromLiveApr() public {
    _deployVault(INITIAL_APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();

    uint256 cachedInterest = cdo.expectedEpochInterest();
    uint256 aprAtStart = strategy.getApr();
    assertGt(cachedInterest, 0, "expected epoch interest must be non-zero");

    vm.prank(manager);
    strategy.setApr(MID_EPOCH_APR);

    assertEq(cdo.expectedEpochInterest(), cachedInterest, "cached expected interest keeps the start-of-epoch apr");
    assertNotEq(strategy.getApr(), aprAtStart, "live apr moved away from the cached one");
    assertTrue(cdo.isEpochRunning(), "both readings are inside the same running epoch");
  }

  // ---------------------------------------------------------------------
  // helpers
  // ---------------------------------------------------------------------

  /// @notice Run one mid-epoch deposit on a freshly deployed vault.
  /// @param newApr 0 to leave the start-of-epoch APR in place, otherwise the APR the manager sets mid-epoch.
  /// @return interestAdded `expectedEpochInterest` delta credited by `depositDuringEpoch`
  /// @return minted tranche tokens minted to the mid-epoch depositor
  /// @return aprUsed the strategy APR live at deposit time
  function _midEpochDeposit(uint256 newApr)
    internal
    returns (uint256 interestAdded, uint256 minted, uint256 aprUsed)
  {
    _deployVault(INITIAL_APR);

    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);

    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();

    // Same offset into the epoch for both runs, so only the APR differs.
    vm.warp(cdo.epochEndDate() - 10 days);

    if (newApr != 0) {
      vm.prank(manager);
      strategy.setApr(newApr);
      assertTrue(cdo.isEpochRunning(), "apr moved while the epoch is running");
    }

    aprUsed = strategy.getApr();
    uint256 expectedBefore = cdo.expectedEpochInterest();

    underlying.mint(bob, MID_EPOCH_DEPOSIT);
    vm.startPrank(bob);
    underlying.approve(address(cdo), MID_EPOCH_DEPOSIT);
    minted = cdo.depositDuringEpoch(MID_EPOCH_DEPOSIT, cdo.AATranche());
    vm.stopPrank();

    interestAdded = cdo.expectedEpochInterest() - expectedBefore;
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
