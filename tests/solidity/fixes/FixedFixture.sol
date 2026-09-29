// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;
import "../fixtures/ParetoVaultFixture.sol";
import {IdleCDOEpochVariant as AprEpoch} from "./copies/CE-APR-1/IdleCDOEpochVariant.sol";
import {IdleCreditVault as AprStrategy} from "./copies/CE-APR-1/IdleCreditVault.sol";
import {IdleCDOEpochVariant as InterestEpoch} from "./copies/CE-INTEREST-2/IdleCDOEpochVariant.sol";
import {IdleCDOEpochVariant as PriceEpoch} from "./copies/CE-4/IdleCDOEpochVariant.sol";

import {IdleCDOEpochVariant as NavOnlyEpoch} from "./copies/CE-4-NAV-only-rejected/IdleCDOEpochVariant.sol";

contract FixedFixture is ParetoVaultFixture {
  function _deployFixed(uint256 apr, uint256 kind, uint256 split) internal {
    vm.warp(DEPLOY_TIMESTAMP);
    underlying = new MockERC20("Mock USD", "mUSD", 18);
    address strategyImpl = kind == 1 ? address(new AprStrategy()) : address(new IdleCreditVault());
    strategy = IdleCreditVault(address(new TestProxy(strategyImpl)));
    strategy.initialize(address(underlying), owner, manager, borrower, "TEST", apr);
    address impl;
    if (kind == 1) impl = address(new AprEpoch());
    else if (kind == 2) impl = address(new InterestEpoch());
    else if (kind == 4) impl = address(new NavOnlyEpoch());
    else impl = address(new PriceEpoch());
    cdo = IdleCDOEpochVariant(address(new TestProxy(impl)));
    cdo.initialize(0, address(underlying), govFund, owner, address(0), address(strategy), split);
    vm.prank(owner);
    strategy.setWhitelistedCDO(address(cdo));
    vm.prank(owner);
    cdo.setFeeParams(feeReceiver, 0, 0, 0);
  }
}
