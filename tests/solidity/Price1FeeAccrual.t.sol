// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

/// @title CE-1 (finding F1) & FEE-OVERDUE-1 -- management-fee accrual behavior at 440fe500bf
/// @notice Replays the PRICE-1 counterexample CE-1 (`Source/Price1.lean`) on PR #112 (`440fe500bf`),
/// verifies PR #112's epoch-0 management fee waiver (`6180728`), and demonstrates `FEE-OVERDUE-1`
/// (unbounded management-fee accrual past `epochEndDate`).
contract Price1FeeAccrualTest is ParetoVaultFixture {
  uint256 internal constant APR = 10e18;
  uint256 internal constant MGMT_FEE = 2000; // MAX_FEE / 10 = 2% per year (FULL_ALLOC = 100000)

  /// @notice PR #112 (`6180728`) waives management fees while `epochNumber() == 0` so initial
  /// deposits before the first epoch never dip `priceAA` below `1e18`. Once `epochNumber() >= 1`,
  /// buffer-period management-fee accrual lowers `priceAA` as confirmed in CE-1.
  function test_CE_1_epoch0WaivesFeeAndPostEpoch1ManagementFeeLowersPriceAA() public {
    _deployVault(APR);
    vm.prank(owner);
    cdo.setFeeParams(feeReceiver, 0, 0, MGMT_FEE);

    _depositAA(alice, 1_000e18);
    assertEq(strategy.epochNumber(), 0, "epoch 0 before first startEpoch");
    vm.warp(block.timestamp + 30 days);
    _depositAA(bob, 1_000e18);
    assertEq(cdo.unclaimedFees(), 0, "epoch 0 waives management fee");
    assertEq(cdo.priceAA(), ONE_TRANCHE_TOKEN, "epoch 0 keeps 1e18 initial price");

    // Advance into post-epoch-1 buffer (`epochNumber == 1`, `isEpochRunning == false`).
    _startEpoch();
    _stopEpochFunded(APR);
    assertEq(strategy.epochNumber(), 1, "epochNumber == 1");
    assertFalse(cdo.isEpochRunning(), "buffer period: no epoch running");

    uint256 priceBefore = cdo.priceAA();
    assertGt(priceBefore, 0, "saved price initialised");

    vm.warp(block.timestamp + 30 days);
    _depositAA(carol, 1_000e18); // runs _updateAccounting -> _accrueManagementFee

    uint256 priceAfter = cdo.priceAA();
    assertGt(priceBefore, priceAfter, "saved AA price dropped without loss or default");
    assertFalse(cdo.defaulted(), "no default");
    // Drawdown ~= fee * elapsed / year: 2% * 30/365 ~= 0.164%
    uint256 drop = priceBefore - priceAfter;
    assertGt(drop * 10000, priceBefore * 15, "drop >= 0.15%");
    assertGt(priceBefore * 17, drop * 10000, "drop <= 0.17%");
  }

  /// @notice Control: with managementFee = 0 the post-epoch-1 buffer sequence keeps the saved price.
  function test_CE_1_noManagementFeeKeepsPriceAA() public {
    _deployVault(APR);
    _depositAA(alice, 1_000e18);
    _startEpoch();
    _stopEpochFunded(APR);

    uint256 priceBefore = cdo.priceAA();
    vm.warp(block.timestamp + 30 days);
    _depositAA(bob, 1_000e18);
    assertEq(cdo.priceAA(), priceBefore, "no fee: saved price unchanged");
  }

  /// @notice `FEE-OVERDUE-1`: borrower interest is fixed to `epochDuration` at `startEpoch`,
  /// whereas `_calculateManagementFee` uses uncapped `block.timestamp - latestHarvestBlock` once
  /// `epochNumber() >= 1` (after the first completed `stopEpoch`). When `stopEpoch` is delayed past
  /// `epochEndDate`, management fees continue accruing with zero additional borrower interest,
  /// eroding LP principal below the start-of-epoch price.
  function test_FEE_OVERDUE_1_uncappedManagementFeePastEpochEndDateErodesPrincipal() public {
    _deployVault(4e18); // 4% unscaled APR vs 2% annual management fee
    vm.prank(owner);
    cdo.setFeeParams(feeReceiver, 0, 0, MGMT_FEE);

    _depositAA(alice, 1_000e18);
    // Complete epoch 1 so `strategy.epochNumber() == 1` (activating management fees).
    _startEpoch();
    _stopEpochFunded(4e18);
    _warpPastBuffer();
    vm.prank(owner);
    cdo.updateAccounting(); // harvest post-epoch-1 buffer fees right before epoch 2 starts
    _startEpoch();

    uint256 priceAtStart = cdo.priceAA();
    uint256 navAtStart = cdo.lastNAVAA();
    uint256 fixedInterest = cdo.expectedEpochInterest();
    uint256 maturity = cdo.epochEndDate();

    // If settled on time at `maturity`, 4% APR over 30d exceeds 2% management fee over 30d.
    uint256 onTimeFee = navAtStart * MGMT_FEE * 30 days / (FULL_ALLOC * 365 days);
    assertGt(fixedInterest, onTimeFee, "on-time settlement is net-positive for LPs");

    // Epoch 2 settlement is delayed 90 days past `epochEndDate` (120 days total elapsed).
    // Borrower still owes only `fixedInterest` (30 days), while management fee accrues for 120 days.
    vm.warp(maturity + 90 days);
    underlying.mint(borrower, 1_000_000e18);
    vm.prank(borrower);
    underlying.approve(address(cdo), type(uint256).max);
    vm.prank(manager);
    cdo.stopEpoch(4e18, 0);

    uint256 overdueFee = navAtStart * MGMT_FEE * 120 days / (FULL_ALLOC * 365 days);
    assertGt(overdueFee, fixedInterest, "uncapped overdue fee exceeds fixed 30d borrower interest");
    assertEq(cdo.lastNAVAA(), navAtStart + fixedInterest - overdueFee, "LP principal eroded by overdue fee");
    assertGt(priceAtStart, cdo.priceAA(), "priceAA drops below start-of-epoch principal despite full borrower repayment");
  }
}
