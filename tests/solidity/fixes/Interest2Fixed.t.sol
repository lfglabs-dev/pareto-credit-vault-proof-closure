// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;
import "./FixedFixture.sol";
contract Interest2FixedTest is FixedFixture {
  function _ready(uint256 apr, bool minted) internal {
    _deployFixed(apr, 2, FULL_ALLOC);
    if (minted) { vm.prank(owner); cdo.setIsInterestMinted(true); }
    _depositAA(alice, 1000e18); _startEpoch();
    vm.warp(cdo.epochEndDate());
    underlying.mint(borrower, 1_000_000e18);
    vm.prank(borrower); underlying.approve(address(cdo), type(uint256).max);
  }
  function test_CE_INTEREST_2_fixed_rejectsFixedAprOverrideCashAndMinted() public {
    for (uint256 mode; mode < 2; mode++) {
      _ready(10e18, mode == 1);
      uint256 committed = cdo.expectedEpochInterest();
      vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
      vm.prank(manager); cdo.stopEpoch(0, 2);
      assertTrue(cdo.isEpochRunning(), "rejection leaves epoch running");
      assertEq(cdo.expectedEpochInterest(), committed, "commitment preserved");
      vm.prank(manager); cdo.stopEpoch(0, 0);
      assertEq(cdo.lastEpochInterest(), committed, "normal settlement unchanged");
      assertFalse(cdo.defaulted(), "normal settlement succeeds");
    }
  }
  // The source's next-APR-zero rule is retained: pending withdraw requests
  // account next-epoch interest, so an override still requires next APR == 0
  // even when the closing epoch is APR0.
  function test_CE_INTEREST_2_fixed_apr0OverrideStillRequiresZeroNextApr() public {
    _ready(0, false);
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    vm.prank(manager); cdo.stopEpoch(10e18, 10e18);
    assertTrue(cdo.isEpochRunning(), "rejection leaves epoch running");
    uint256 before = underlying.balanceOf(borrower);
    vm.prank(manager); cdo.stopEpoch(0, 10e18);
    assertEq(before - underlying.balanceOf(borrower), 10e18, "APR0 realized interest paid");
    assertEq(cdo.lastEpochInterest(), 10e18, "realized interest saved");
    assertEq(strategy.unscaledApr(), 0, "next epoch APR0");
  }
  function test_CE_INTEREST_2_fixed_closePoolSentinelUnchanged() public {
    _ready(10e18, false);
    uint256 committed = cdo.expectedEpochInterest();
    vm.prank(manager); cdo.stopEpoch(0, 1);
    assertEq(cdo.lastEpochInterest(), committed, "principal not counted as interest");
    assertEq(cdo.epochEndDate(), 0, "pool closed");
  }

  function test_CE_INTEREST_2_fixed_inconsistentAprInputsCannotEnableOverride() public {
    for (uint256 direction; direction < 2; direction++) {
      _deployFixed(0, 2, FULL_ALLOC);
      vm.prank(manager);
      strategy.setAprs(direction == 0 ? 0 : 10e18, direction == 0 ? 10e18 : 0);
      _depositAA(alice, 1000e18); _startEpoch();
      vm.warp(cdo.epochEndDate());
      vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
      vm.prank(manager); cdo.stopEpoch(0, 2);
    }
  }
}
