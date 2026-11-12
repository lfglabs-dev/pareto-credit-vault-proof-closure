// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

contract Apr1CounterexampleTest is ParetoVaultFixture {
  uint256 internal constant INITIAL_APR = 10e18;
  uint256 internal constant MID_EPOCH_APR = 19e18;
  uint256 internal constant SEED_DEPOSIT = 1_000e18;
  uint256 internal constant MID_EPOCH_DEPOSIT = 500e18;
  bytes4 internal constant NOT_ALLOWED_SEL = bytes4(keccak256("NotAllowed()"));

  function test_APR_BUFFER_BYPASS_1_removedSelectorsRejectDuringRunningEpoch() public {
    _deployVault(INITIAL_APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();
    _assertRemovedSelectorsReject();
  }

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

  function test_CE_APR_1_remediated_callerCapAndEpochGuardsAllActive() public {
    _deployVault(INITIAL_APR);
    uint256 aprBefore = strategy.getApr();
    uint256 unscaledBefore = strategy.unscaledApr();
    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(alice);
    strategy.setAprs(MID_EPOCH_APR, MID_EPOCH_APR);
    uint256 overCap = strategy.maxApr() + 1;
    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(manager);
    strategy.setAprs(overCap, overCap);
    assertEq(strategy.getApr(), aprBefore, "rejected idle calls preserve APR");
    assertEq(strategy.unscaledApr(), unscaledBefore, "rejected idle calls roll back unscaled APR");
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();
    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(manager);
    strategy.setAprs(MID_EPOCH_APR, MID_EPOCH_APR);
    _stopEpochFunded(9e18);
    assertFalse(cdo.isEpochRunning(), "epoch closed");
    assertEq(strategy.unscaledApr(), 9e18, "next epoch APR updated by stopEpoch");
  }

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
    strategy.setAprs(MID_EPOCH_APR, MID_EPOCH_APR);
    uint256 expectedBefore = cdo.expectedEpochInterest();
    underlying.mint(bob, MID_EPOCH_DEPOSIT);
    vm.startPrank(bob);
    underlying.approve(address(cdo), MID_EPOCH_DEPOSIT);
    cdo.depositDuringEpoch(MID_EPOCH_DEPOSIT, cdo.AATranche());
    vm.stopPrank();
    assertEq(cdo.expectedEpochInterest() - expectedBefore,
      _expectedDepositInterest(MID_EPOCH_DEPOSIT, startApr), "credits start-of-epoch APR");
  }

  function test_CE_APR_1_remediated_withdrawQuoteAndCachedInterestStayAligned() public {
    _deployVault(INITIAL_APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();
    address aa = cdo.AATranche();
    uint256 quoteAtStart = cdo.maxWithdrawable(alice, aa);
    uint256 cachedInterest = cdo.expectedEpochInterest();
    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(manager);
    strategy.setAprs(MID_EPOCH_APR, MID_EPOCH_APR);
    vm.expectRevert(NOT_ALLOWED_SEL);
    vm.prank(manager);
    strategy.setAprsWithBuffer(1e18, DEFAULT_EPOCH_DURATION, DEFAULT_BUFFER_PERIOD);
    assertEq(cdo.maxWithdrawable(alice, aa), quoteAtStart, "withdraw quote locked");
    assertEq(cdo.expectedEpochInterest(), cachedInterest, "cached interest locked");
  }

  function test_APR_BUFFER_BYPASS_1_removedSelectorsRejectInBufferAndPairedUpdatesWork() public {
    _deployVault(INITIAL_APR);
    _depositAA(alice, SEED_DEPOSIT);
    _startEpoch();
    _stopEpochFunded(INITIAL_APR);
    assertFalse(cdo.isEpochRunning(), "in buffer period");
    _assertRemovedSelectorsReject();
    vm.prank(manager);
    strategy.setAprs(3e18, _scaled(3e18));
    assertEq(strategy.unscaledApr(), 3e18, "paired setter updates unscaled APR");
    assertEq(strategy.getApr(), _scaled(3e18), "paired setter updates scaled APR");
    vm.prank(manager);
    strategy.setAprsWithBuffer(2e18, DEFAULT_EPOCH_DURATION, DEFAULT_BUFFER_PERIOD);
    assertEq(strategy.unscaledApr(), 2e18, "buffer setter updates unscaled APR");
    assertEq(strategy.getApr(), _scaled(2e18), "buffer setter updates scaled APR");
    vm.prank(manager);
    strategy.setAprsWithBuffer(4e18, 0, DEFAULT_BUFFER_PERIOD);
    assertEq(strategy.unscaledApr(), 4e18, "zero-duration unscaled APR");
    assertEq(strategy.getApr(), 4e18, "zero-duration scaled APR");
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

  function _scaled(uint256 apr) internal pure returns (uint256) {
    return apr * (DEFAULT_EPOCH_DURATION + DEFAULT_BUFFER_PERIOD) / DEFAULT_EPOCH_DURATION;
  }

  function _expectedDepositInterest(uint256 amount, uint256 apr) internal view returns (uint256) {
    uint256 epochDuration = cdo.epochDuration();
    uint256 buffer = cdo.bufferPeriod();
    uint256 remaining = cdo.epochEndDate() - block.timestamp;
    uint256 full = amount * (apr / 100) * epochDuration / (365 days * ONE_TRANCHE_TOKEN);
    return full * (remaining + buffer) / (epochDuration + buffer);
  }
}
