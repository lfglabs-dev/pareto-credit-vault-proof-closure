// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

/// @title CE-1 (finding F1) -- management-fee accrual lowers the saved tranche price
/// @notice Replays the PRICE-1 counterexample CE-1 (`Source/Price1.lean`) on the pinned Solidity
/// (idle-tranches `54502d1`). `_updateAccounting` (IdleCDOCreditVault L222-249) first calls
/// `_accrueManagementFee` (L552-555), which grows `unclaimedFees` and therefore lowers
/// `getContractValue` (L127) before the new saved price is computed. With no loss, no default
/// and no epoch running, an ordinary deposit (which runs `_updateAccounting`) lowers `priceAA`.
/// Client-confirmed behaviour; PRICE-1 was restated with a management-fee exception.
contract Price1FeeAccrualTest is ParetoVaultFixture {
  uint256 internal constant APR = 10e18;
  uint256 internal constant MGMT_FEE = 2000; // MAX_FEE / 10 = 2% per year (FULL_ALLOC = 100000)

  function test_CE_1_managementFeeAccrualLowersPriceAA() public {
    _deployVault(APR);
    vm.prank(owner);
    cdo.setFeeParams(feeReceiver, 0, 0, MGMT_FEE);

    _depositAA(alice, 1_000e18);
    uint256 priceBefore = cdo.priceAA();
    assertGt(priceBefore, 0, "saved price initialised");
    assertFalse(cdo.isEpochRunning(), "no epoch: no interest, no loss");

    vm.warp(block.timestamp + 30 days);
    _depositAA(bob, 1_000e18); // runs _updateAccounting -> _accrueManagementFee

    uint256 priceAfter = cdo.priceAA();
    assertGt(priceBefore, priceAfter, "saved AA price dropped without loss or default");
    assertFalse(cdo.defaulted(), "no default");
    // Drawdown ~= fee * elapsed / year: 2% * 30/365 ~= 0.164%
    uint256 drop = priceBefore - priceAfter;
    assertGt(drop * 10000, priceBefore * 15, "drop >= 0.15%");
    assertGt(priceBefore * 17, drop * 10000, "drop <= 0.17%");
  }

  /// @notice Control: with managementFee = 0 the same sequence keeps the saved price.
  function test_CE_1_noManagementFeeKeepsPriceAA() public {
    _deployVault(APR);
    _depositAA(alice, 1_000e18);
    uint256 priceBefore = cdo.priceAA();
    vm.warp(block.timestamp + 30 days);
    _depositAA(bob, 1_000e18);
    assertEq(cdo.priceAA(), priceBefore, "no fee: saved price unchanged");
  }
}
