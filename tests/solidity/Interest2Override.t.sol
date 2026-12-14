// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

/// @title CE-INTEREST-2 -- stop-epoch interest override rules under `4b5b4a5`
/// @notice Verifies both `124ba24cf2` (override `_interest > 1` requires `_newApr == currentApr`)
/// and `d350209270` (single-tranche fixed-rate vaults require `_interest >= expectedEpochInterest`,
/// while multi-tranche vaults only require `_interest >= pendingWithdrawFees`).
contract Interest2OverrideTest is ParetoVaultFixture {
  uint256 internal constant APR = 10e18; // 10%, fixed-APR vault
  uint256 internal constant SEED_DEPOSIT = 1_000e18;

  function _fundBorrower() internal {
    underlying.mint(borrower, 1_000_000e18);
    vm.prank(borrower);
    underlying.approve(address(cdo), type(uint256).max);
  }

  function _deployMultiTranche(uint256 feeBps) internal returns (uint256 pendingFees) {
    vm.warp(DEPLOY_TIMESTAMP);
    underlying = new MockERC20("Mock USD", "mUSD", 18);
    strategy = IdleCreditVault(address(new TestProxy(address(new IdleCreditVault()))));
    strategy.initialize(address(underlying), owner, manager, borrower, "TEST", APR);
    cdo = IdleCDOEpochVariant(address(new TestProxy(address(new IdleCDOEpochVariant()))));
    cdo.initialize(0, address(underlying), govFund, owner, address(0), address(strategy), 80_000);
    vm.prank(owner);
    strategy.setWhitelistedCDO(address(cdo));
    vm.prank(owner);
    cdo.setFeeParams(feeReceiver, feeBps, 0, 0);
    vm.prank(owner);
    cdo.setBBDepositEnabled(true);

    _depositAA(alice, SEED_DEPOSIT);
    underlying.mint(bob, 200e18);
    vm.startPrank(bob);
    underlying.approve(address(cdo), 200e18);
    cdo.depositBB(200e18);
    vm.stopPrank();

    if (feeBps > 0) {
      address aa = cdo.AATranche();
      vm.prank(alice);
      cdo.requestWithdraw(100e18, aa);
      pendingFees = cdo.pendingWithdrawFees();
      assertGt(pendingFees, 0, "pending withdrawal fees booked");
    }
  }

  /// @notice On a single-tranche fixed-rate vault, overriding below `expectedEpochInterest`
  /// reverts with `NotAllowed()` regardless of `_newApr`, while `_interest >= expectedEpochInterest`
  /// succeeds only with `_newApr == currentApr`.
  function test_CE_INTEREST_2_overrideBelowCommittedInterest() public {
    _deployVault(APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();
    uint256 committed = cdo.expectedEpochInterest();
    assertGt(committed, 2, "fixed-APR epoch must commit interest");

    vm.warp(cdo.epochEndDate());
    _fundBorrower();

    // Below expectedEpochInterest with _newApr = 0 reverts
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    vm.prank(manager);
    cdo.stopEpoch(0, 2);

    // Below expectedEpochInterest with _newApr = currentApr also reverts
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    vm.prank(manager);
    cdo.stopEpoch(APR, committed - 1);

    // >= expectedEpochInterest with _newApr != currentApr reverts
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    vm.prank(manager);
    cdo.stopEpoch(APR + 1e18, committed);

    // >= expectedEpochInterest with _newApr == currentApr succeeds
    uint256 overrideInterest = committed + 1e18;
    uint256 borrowerBefore = underlying.balanceOf(borrower);
    vm.prank(manager);
    cdo.stopEpoch(APR, overrideInterest);
    assertEq(borrowerBefore - underlying.balanceOf(borrower), overrideInterest, "borrower pays overridden amount");
    assertEq(cdo.lastEpochInterest(), overrideInterest, "net interest matches override");
  }

  /// @notice Control: overriding with `_newApr == 0` is rejected on single-tranche fixed-rate vaults.
  function test_CE_INTEREST_2_overrideNeedsCurrentApr() public {
    _deployVault(APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();
    uint256 committed = cdo.expectedEpochInterest();
    vm.warp(cdo.epochEndDate());
    _fundBorrower();

    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    vm.prank(manager);
    cdo.stopEpoch(0, committed);
  }

  /// @notice On a multi-tranche vault (`_isSingleTrancheFixedRate == false`), overriding with
  /// `_newApr == currentApr` and `_pendingWithdrawFees <= _interest < expectedEpochInterest`
  /// succeeds, while `_newApr == 0` or `_interest < _pendingWithdrawFees` reverts `NotAllowed()`.
  function test_CE_INTEREST_2_multiTrancheAllowsLowerOverrideWithCurrentApr() public {
    uint256 pendingFees = _deployMultiTranche(10_000); // 10% performance fee
    _startEpoch();
    uint256 committed = cdo.expectedEpochInterest();
    assertGt(committed, pendingFees + 1, "committed exceeds pending fees");

    vm.warp(cdo.epochEndDate());
    _fundBorrower();

    // _newApr = 0 reverts even on a multi-tranche vault
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    vm.prank(manager);
    cdo.stopEpoch(0, pendingFees + 1);

    // _interest < _pendingWithdrawFees reverts
    if (pendingFees > 2) {
      vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
      vm.prank(manager);
      cdo.stopEpoch(APR, pendingFees - 1);
    }

    // _pendingWithdrawFees <= _interest < expectedEpochInterest with _newApr = APR succeeds
    uint256 overrideInterest = pendingFees + (committed - pendingFees) / 2;
    assertGt(committed, overrideInterest, "override below expectedEpochInterest");
    uint256 pendingWithdraws = strategy.pendingWithdraws();
    uint256 borrowerBefore = underlying.balanceOf(borrower);
    vm.prank(manager);
    cdo.stopEpoch(APR, overrideInterest);
    assertEq(
      borrowerBefore - underlying.balanceOf(borrower),
      overrideInterest + pendingWithdraws,
      "borrower pays overridden interest plus pending withdrawals"
    );
  }
}
