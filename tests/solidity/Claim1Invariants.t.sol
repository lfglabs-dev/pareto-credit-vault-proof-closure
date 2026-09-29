// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

/// @title CLAIM-1 -- Solidity replay of the recovery-reserve and payout invariants
/// @notice Replays `audit/briefs/guarantee-claim-1.md` on the pinned Solidity
/// (`reference/solidity`, idle-tranches `54502d16`), AA-only domain (client answers 3/4).
///
/// Independent predicates (Audit/Spec/Predicates.lean):
///   Spec.RecoveryReserveConservation initial remaining cumulative balance :=
///     remaining + cumulative = initial  /\  balance >= remaining
///   Spec.SingleUseClaims payments := forall count in payments, count <= 1
///
/// Episode built here (one consistency checkpoint at finalization, preserved per step):
///   epoch 0  alice requests a withdraw           -> OLD FUNDED receipt after epoch 1 settles
///   epoch 1  bob requests a withdraw             -> DEFAULT-EPOCH receipt (haircut at finalization)
///   epoch 2  startEpoch cannot fund the borrower -> reserveDefaultRecovery + _handleBorrowerDefault
///            finalizeDefault                     -> initialRecoveryReserve / defaultRecoveryPrice
///            carol (active LP) requests          -> POST-DEFAULT receipt (already haircut, paid 1:1)
contract Claim1InvariantsTest is ParetoVaultFixture {
  uint256 internal constant INITIAL_APR = 10e18;
  uint256 internal constant NEXT_APR = 10e18;
  uint256 internal constant RECOVERY_FULL = 1e18;
  /// @dev `IdleCreditVault.defaultRecoveryReserve`, verified against the compiled storage layout
  /// and against `slots_of_claim_surface` in the CLAIM-1 brief.
  uint256 internal constant SLOT_DEFAULT_RECOVERY_RESERVE = 222;

  uint256 internal constant ALICE_DEPOSIT = 1_000e18;
  uint256 internal constant BOB_DEPOSIT = 2_000e18;
  uint256 internal constant CAROL_DEPOSIT = 3_000e18;
  uint256 internal constant EXTERNAL_RECOVERY = 500e18;

  address internal recoverySource = address(0xC1);
  address internal dave = address(0xB4);

  /// @notice `initialRecoveryReserve`, captured at the finalization checkpoint.
  uint256 internal initialRecoveryReserve;
  /// @notice `cumulativeRecoveryPayouts`, accumulated from observed recipient balance deltas.
  uint256 internal cumulativeRecoveryPayouts;

  // =====================================================================
  // conservation across the whole claim sequence
  // =====================================================================

  /// @notice `remainingReserve + cumulativeRecoveryPayouts == initialRecoveryReserve` and
  /// `strategyUnderlyingBalance >= remainingReserve` hold at the checkpoint and after every claim.
  function test_CLAIM_1_recoveryReserveConservationAcrossSequence() public {
    _buildDefaultedEpisode();

    // checkpoint: consistency established at finalization, not re-assumed per step
    _assertConservation("at finalization");
    assertGt(initialRecoveryReserve, 0, "initial recovery reserve must be non-zero");

    uint256 price = strategy.defaultRecoveryPrice();
    assertGt(price, 0, "the recovery price must be non-zero");
    assertGt(RECOVERY_FULL, price, "the episode must finalize below par");

    uint256 bobBasis = strategy.withdrawsRequestsByEpoch(bob, strategy.defaultRecoveryEpoch());
    assertGt(bobBasis, 0, "bob must hold a default-epoch receipt");
    uint256 expectedBobPayout = bobBasis * price / RECOVERY_FULL;
    assertGt(expectedBobPayout, 0, "bob's recovery payout must be non-zero");

    // --- step 1: default-epoch receipt, haircut at defaultRecoveryPrice ---
    uint256 reserveBefore = strategy.defaultRecoveryReserve();
    uint256 bobPaid = _claim(bob);
    assertEq(bobPaid, expectedBobPayout, "defaulted receipt must be paid at the finalized recovery price");
    assertEq(reserveBefore - strategy.defaultRecoveryReserve(), bobPaid, "reserve must decrease by exactly the payout");
    cumulativeRecoveryPayouts += bobPaid;
    _assertConservation("after the defaulted-epoch claim");

    // --- step 2: post-default receipt, already haircut, paid 1:1 ---
    uint256 carolRequest = _requestPostDefault(carol);
    assertGt(carolRequest, 0, "carol must hold a post-default receipt");
    reserveBefore = strategy.defaultRecoveryReserve();
    uint256 carolPaid = _claim(carol);
    assertGt(carolPaid, 0, "carol's recovery payout must be non-zero");
    assertEq(carolPaid, carolRequest, "post-default receipts are paid 1:1");
    assertEq(reserveBefore - strategy.defaultRecoveryReserve(), carolPaid, "reserve must decrease by exactly the payout");
    cumulativeRecoveryPayouts += carolPaid;
    _assertConservation("after the post-default claim");

    // --- step 3: old funded receipt must not touch the reserve ---
    reserveBefore = strategy.defaultRecoveryReserve();
    uint256 alicePaid = _claim(alice);
    assertGt(alicePaid, 0, "old funded receipt must still be claimable at par");
    assertEq(strategy.defaultRecoveryReserve(), reserveBefore, "old funded claims cannot spend the recovery reserve");
    _assertConservation("after the old funded claim");

    // cumulative payouts can never exceed the initial reserve, and the sequence really moved it
    assertGe(initialRecoveryReserve, cumulativeRecoveryPayouts, "cumulative payouts must not exceed the initial reserve");
    assertGt(cumulativeRecoveryPayouts, 0, "the claim sequence must have spent part of the reserve");
    assertGt(initialRecoveryReserve, strategy.defaultRecoveryReserve(), "the remaining reserve must have decreased");
  }

  // =====================================================================
  // payout-distribution invariants
  // =====================================================================

  /// @notice Post-default requests are recorded already haircut and paid 1:1 -- no second haircut.
  function test_CLAIM_1_postDefaultRequestsAreNotHaircutTwice() public {
    _buildDefaultedEpisode();

    uint256 price = strategy.defaultRecoveryPrice();
    assertGt(RECOVERY_FULL, price, "the episode must finalize below par so a second haircut would be visible");

    uint256 carolRequest = _requestPostDefault(carol);
    uint256 carolPaid = _claim(carol);

    assertEq(carolPaid, carolRequest, "post-default receipts are paid 1:1");
    assertNotEq(carolPaid, carolRequest * price / RECOVERY_FULL, "post-default receipts must not be multiplied by the recovery price again");

    cumulativeRecoveryPayouts += carolPaid;
    _assertConservation("after the post-default claim");
  }

  /// @notice A repeated claim returns 0 and never repays the same entitlement (SingleUseClaims).
  function test_CLAIM_1_repeatedClaimsNeverRepayTheSameEntitlement() public {
    _buildDefaultedEpisode();

    // default-epoch receipt
    uint256 bobFirst = _claim(bob);
    assertGt(bobFirst, 0, "first claim must pay");
    cumulativeRecoveryPayouts += bobFirst;

    uint256 reserveBefore = strategy.defaultRecoveryReserve();
    uint256 bobSecond = _claim(bob);
    assertEq(bobSecond, 0, "second claim must not repay the defaulted receipt");
    assertEq(strategy.defaultRecoveryReserve(), reserveBefore, "a repeated claim must not spend the reserve");
    assertEq(strategy.withdrawsRequestsByEpoch(bob, strategy.defaultRecoveryEpoch()), 0, "the receipt bucket stays cleared");

    // post-default receipt
    _requestPostDefault(carol);
    uint256 carolFirst = _claim(carol);
    assertGt(carolFirst, 0, "first post-default claim must pay");
    cumulativeRecoveryPayouts += carolFirst;

    reserveBefore = strategy.defaultRecoveryReserve();
    uint256 carolSecond = _claim(carol);
    assertEq(carolSecond, 0, "second claim must not repay the post-default receipt");
    assertEq(strategy.defaultRecoveryReserve(), reserveBefore, "a repeated claim must not spend the reserve");
    assertEq(strategy.postDefaultRequests(carol), 0, "the post-default bucket stays cleared");

    // old funded receipt
    uint256 aliceFirst = _claim(alice);
    assertGt(aliceFirst, 0, "first funded claim must pay");
    uint256 aliceSecond = _claim(alice);
    assertEq(aliceSecond, 0, "second claim must not repay the funded receipt");

    _assertConservation("after all repeated claims");
  }

  /// @notice Zero-payout clearing: an address with no entitlement clears without spending anything.
  function test_CLAIM_1_zeroPayoutClearingSpendsNothing() public {
    _buildDefaultedEpisode();

    uint256 reserveBefore = strategy.defaultRecoveryReserve();
    uint256 balanceBefore = underlying.balanceOf(address(strategy));

    uint256 paid = _claim(dave);

    assertEq(paid, 0, "an empty entitlement must pay nothing");
    assertEq(strategy.defaultRecoveryReserve(), reserveBefore, "zero-payout clearing must not touch the reserve");
    assertEq(underlying.balanceOf(address(strategy)), balanceBefore, "zero-payout clearing must not move underlyings");
    _assertConservation("after the zero-payout claim");
  }

  /// @notice `_transferDefaultRecovery` subtracts before hopping, so an overdraw reverts the
  /// whole transaction and the cumulative payouts can never exceed the reserve.
  /// @dev Replays the Lean kernel witness `recovery_overdraw_reverts`. The reserve is forced below
  /// the pending payout through the verified storage slot because no permitted call sequence can
  /// reach that state -- which is exactly what the conservation argument asserts.
  function test_CLAIM_1_recoveryOverdrawReverts() public {
    _buildDefaultedEpisode();

    uint256 bobBasis = strategy.withdrawsRequestsByEpoch(bob, strategy.defaultRecoveryEpoch());
    uint256 expectedBobPayout = bobBasis * strategy.defaultRecoveryPrice() / RECOVERY_FULL;
    assertGt(expectedBobPayout, 0, "bob's payout must be non-zero");

    // Starve the reserve by one unit below the payout.
    vm.store(
      address(strategy),
      bytes32(SLOT_DEFAULT_RECOVERY_RESERVE),
      bytes32(expectedBobPayout - 1)
    );
    assertEq(strategy.defaultRecoveryReserve(), expectedBobPayout - 1, "reserve must be starved for this replay");

    // `subPanic`: an underflowing subtraction raises Panic(0x11) before the ERC-20 hop.
    vm.expectRevert(abi.encodeWithSignature("Panic(uint256)", 0x11));
    vm.prank(bob);
    cdo.claimWithdrawRequest();

    // The revert rolled the whole transaction back: nothing was paid.
    assertEq(strategy.defaultRecoveryReserve(), expectedBobPayout - 1, "a reverted overdraw leaves the reserve untouched");
    assertEq(strategy.withdrawsRequestsByEpoch(bob, strategy.defaultRecoveryEpoch()), bobBasis, "a reverted overdraw leaves the receipt untouched");
  }

  /// @notice The reserve is isolated: funded (non-recovery) payouts leave it untouched and the
  /// strategy balance stays above it, which is what `_transferFundedClaim`'s guard enforces.
  function test_CLAIM_1_fundedClaimsCannotSpendTheRecoveryReserve() public {
    _buildDefaultedEpisode();

    uint256 reserveBefore = strategy.defaultRecoveryReserve();
    assertGt(underlying.balanceOf(address(strategy)), reserveBefore, "funded backing must sit above the reserve");

    uint256 alicePaid = _claim(alice);
    assertGt(alicePaid, 0, "alice's old funded receipt must be payable");
    assertEq(strategy.defaultRecoveryReserve(), reserveBefore, "funded claims must not spend the recovery reserve");
    assertGe(underlying.balanceOf(address(strategy)), strategy.defaultRecoveryReserve(), "balance must still cover the reserve");

    _assertConservation("after the funded claim");
  }

  // =====================================================================
  // helpers
  // =====================================================================

  /// @notice `Spec.RecoveryReserveConservation initialRecoveryReserve remainingReserve
  /// cumulativeRecoveryPayouts strategyUnderlyingBalance`.
  function _assertConservation(string memory where) internal view {
    uint256 remainingReserve = strategy.defaultRecoveryReserve();
    uint256 strategyUnderlyingBalance = underlying.balanceOf(address(strategy));
    require(
      remainingReserve + cumulativeRecoveryPayouts == initialRecoveryReserve,
      string(abi.encodePacked("reserve conservation broken ", where))
    );
    require(
      strategyUnderlyingBalance >= remainingReserve,
      string(abi.encodePacked("strategy balance below reserve ", where))
    );
  }

  /// @notice Claim through the CDO entry point and return the underlying actually received.
  function _claim(address user) internal returns (uint256 paid) {
    uint256 before = underlying.balanceOf(user);
    vm.prank(user);
    cdo.claimWithdrawRequest();
    paid = underlying.balanceOf(user) - before;
  }

  /// @notice Open a post-default withdraw request for an active LP and return its recorded amount.
  function _requestPostDefault(address user) internal returns (uint256 recorded) {
    // NOTE: read the tranche address first; an argument-position external call would consume the prank.
    address aa = cdo.AATranche();
    vm.prank(user);
    cdo.requestWithdraw(0, aa);
    recorded = strategy.postDefaultRequests(user);
  }

  /// @notice Drive the vault through one settled epoch and one defaulted epoch, then finalize.
  function _buildDefaultedEpisode() internal {
    _deployVault(INITIAL_APR);

    _depositAA(alice, ALICE_DEPOSIT);
    _depositAA(bob, BOB_DEPOSIT);
    _depositAA(carol, CAROL_DEPOSIT);

    address aa = cdo.AATranche();

    // epoch 0 receipt: funded by the successful epoch-1 stop, so it stays an OLD FUNDED claim.
    vm.prank(alice);
    cdo.requestWithdraw(0, aa);

    _startEpoch();
    _stopEpochFunded(NEXT_APR);
    _warpPastBuffer();

    assertFalse(cdo.isEpochRunning(), "epoch 1 must be settled");
    assertEq(strategy.pendingWithdraws(), 0, "alice's receipt must be fully funded");

    // epoch 1 receipt: still pending when the borrower funding fails.
    vm.prank(bob);
    cdo.requestWithdraw(0, aa);
    assertGt(strategy.pendingWithdraws(), 0, "bob's receipt must be pending at default");

    // startEpoch cannot deliver funds to the borrower -> catch branch reserves them instead.
    underlying.setBlockedRecipient(borrower);
    _startEpoch();
    assertTrue(cdo.defaulted(), "the borrower must have defaulted at epoch start");
    assertGt(strategy.defaultRecoveryReserve(), 0, "reserveDefaultRecovery must have run");
    underlying.setBlockedRecipient(address(0));

    // external recovery supplied by a third party
    underlying.mint(recoverySource, EXTERNAL_RECOVERY);
    vm.prank(recoverySource);
    underlying.approve(address(strategy), EXTERNAL_RECOVERY);

    vm.prank(manager);
    cdo.finalizeDefault(EXTERNAL_RECOVERY, recoverySource);

    assertTrue(strategy.defaultRecoveryFinalized(), "recovery must be finalized");
    initialRecoveryReserve = strategy.defaultRecoveryReserve();
    cumulativeRecoveryPayouts = 0;
  }
}
