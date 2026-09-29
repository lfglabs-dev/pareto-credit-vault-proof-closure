// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

/// @title CE-INTEREST-2 -- stop-epoch interest override on a fixed-APR vault
/// @notice Replays the INTEREST-2 finding on the pinned Solidity (idle-tranches `54502d1`).
///
/// `_stopEpoch` (IdleCDOEpochVariant L330-349) accepts an explicit `_interest > 1`
/// whenever `_interest >= pendingWithdrawFees` and the NEXT epoch's `_newApr == 0`.
/// The guard does not read the APR of the epoch being closed, so on a fixed-APR vault the
/// manager can replace the interest committed at `startEpoch` (`expectedEpochInterest`)
/// by any amount >= `pendingWithdrawFees` just by setting the next APR to 0.
/// In cash mode nothing bounds the override from below; in minted mode `maxApr`
/// bounds it only from above (L371-374).
contract Interest2OverrideTest is ParetoVaultFixture {
  uint256 internal constant APR = 10e18; // 10%, fixed-APR vault
  uint256 internal constant SEED_DEPOSIT = 1_000e18;

  function _fundBorrower() internal {
    underlying.mint(borrower, 1_000_000e18);
    vm.prank(borrower);
    underlying.approve(address(cdo), type(uint256).max);
  }

  /// @notice Baseline: without override the committed interest is what lenders receive.
  function _runEpoch(bool overrideInterest, uint256 overrideAmount)
    internal
    returns (uint256 committed, uint256 priceAfter, uint256 borrowerPaid)
  {
    _deployVault(APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();
    committed = cdo.expectedEpochInterest();
    assertGt(committed, 0, "fixed-APR epoch must commit interest");

    vm.warp(cdo.epochEndDate());
    _fundBorrower();
    uint256 borrowerBefore = underlying.balanceOf(borrower);
    vm.prank(manager);
    if (overrideInterest) {
      cdo.stopEpoch(0, overrideAmount);
    } else {
      cdo.stopEpoch(APR, 0);
    }
    borrowerPaid = borrowerBefore - underlying.balanceOf(borrower);
    priceAfter = cdo.virtualPrice(cdo.AATranche());
  }

  /// @notice The manager settles a fixed-APR epoch with far less than the committed interest.
  function test_CE_INTEREST_2_overrideBelowCommittedInterest() public {
    (uint256 committed, uint256 basePrice, uint256 basePaid) = _runEpoch(false, 0);
    assertEq(basePaid, committed, "baseline: borrower pays exactly the committed interest");

    uint256 tiny = 2; // > 1 (not the close-pool sentinel), >= pendingWithdrawFees (0)
    (uint256 committed2, uint256 overPrice, uint256 overPaid) = _runEpoch(true, tiny);
    assertEq(committed2, committed, "same committed interest in both runs");
    assertEq(overPaid, tiny, "override: borrower pays only the overridden amount");
    assertGt(basePrice, overPrice, "lenders' price is lower than with the committed interest");
  }

  /// @notice Control: the override is rejected when the next APR is non-zero.
  function test_CE_INTEREST_2_overrideNeedsNextAprZero() public {
    _deployVault(APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();
    vm.warp(cdo.epochEndDate());
    _fundBorrower();
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    vm.prank(manager);
    cdo.stopEpoch(APR, 2);
  }
}
