// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;
import "./FixedFixture.sol";

contract Apr1FixedTest is FixedFixture {
  function test_CE_APR_1_fixed_allSettersFrozenAndQuotesUnchanged() public {
    _deployFixed(10e18, 1, FULL_ALLOC);
    _depositAA(alice, 1000e18);
    _startEpoch();
    uint256 apr = strategy.getApr();
    uint256 unscaled = strategy.unscaledApr();
    uint256 cached = cdo.expectedEpochInterest();
    address aa = cdo.AATranche();
    uint256 quote = cdo.maxWithdrawable(alice, aa);
    _assertRemovedSelectorsReject();
    vm.startPrank(manager);
    vm.expectRevert(bytes("EPOCH_RUNNING")); strategy.setAprs(19e18, 19e18);
    vm.expectRevert(bytes("EPOCH_RUNNING")); strategy.setAprsWithBuffer(19e18, 30 days, 0);
    vm.stopPrank();
    vm.startPrank(owner);
    vm.expectRevert(bytes("EPOCH_RUNNING")); strategy.setMaxApr(0);
    vm.expectRevert(bytes("EPOCH_RUNNING")); strategy.setWhitelistedCDO(address(0x123));
    vm.stopPrank();
    assertEq(strategy.getApr(), apr, "scaled APR frozen");
    assertEq(strategy.unscaledApr(), unscaled, "unscaled write rolled back");
    assertEq(cdo.expectedEpochInterest(), cached, "cached interest unchanged");
    assertEq(cdo.maxWithdrawable(alice, aa), quote, "withdraw quote unchanged");
    vm.prank(manager); cdo.setIsDepositDuringEpochDisabled(false);
    vm.warp(cdo.epochEndDate() - 10 days);
    underlying.mint(bob, 500e18);
    vm.startPrank(bob);
    underlying.approve(address(cdo), 500e18);
    cdo.depositDuringEpoch(500e18, aa);
    vm.stopPrank();
    uint256 duration = cdo.epochDuration();
    uint256 buffer = cdo.bufferPeriod();
    uint256 remaining = cdo.epochEndDate() - block.timestamp;
    uint256 interest = 500e18 * (apr / 100) * duration / (365 days * 1e18);
    interest = interest * (remaining + buffer) / (duration + buffer);
    assertEq(cdo.expectedEpochInterest() - cached, interest, "deposit uses original APR");
  }

  function test_CE_APR_1_fixed_idleSettersAndEpochRolloverWork() public {
    _deployFixed(10e18, 1, FULL_ALLOC);
    _assertRemovedSelectorsReject();
    vm.startPrank(manager);
    strategy.setAprs(8e18, 9e18);
    assertEq(strategy.unscaledApr(), 8e18, "idle unscaled setter");
    assertEq(strategy.getApr(), 9e18, "idle scaled setter");
    strategy.setAprsWithBuffer(10e18, 30 days, 5 days);
    vm.stopPrank();
    _depositAA(alice, 1000e18);
    _startEpoch();
    uint256 committed = cdo.expectedEpochInterest();
    _stopEpochFunded(9e18);
    assertFalse(cdo.isEpochRunning(), "normal stop succeeds");
    assertEq(cdo.lastEpochInterest(), committed, "normal interest unchanged");
    assertEq(cdo.lastEpochApr(), 10e18, "closing APR preserved");
    assertEq(strategy.unscaledApr(), 9e18, "next APR set");
    _warpPastBuffer(); _startEpoch(); _stopEpochFunded(10e18);
    assertFalse(cdo.defaulted(), "second epoch settles");
  }

  function _assertRemovedSelectorsReject() internal {
    uint256 aprBefore = strategy.getApr();
    uint256 unscaledBefore = strategy.unscaledApr();
    vm.prank(manager);
    (bool oldSelectorSuccess,) = address(strategy).call(abi.encodeWithSignature("setApr(uint256)", 2e18));
    assertFalse(oldSelectorSuccess, "old public selector removed");
    vm.prank(manager);
    (bool internalSelectorSuccess,) = address(strategy).call(abi.encodeWithSignature("_setApr(uint256)", 2e18));
    assertFalse(internalSelectorSuccess, "internal helper not externally callable");
    assertEq(strategy.getApr(), aprBefore, "removed selectors preserve scaled APR");
    assertEq(strategy.unscaledApr(), unscaledBefore, "removed selectors preserve unscaled APR");
  }
}
