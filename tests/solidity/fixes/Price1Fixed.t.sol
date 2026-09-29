// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./FixedFixture.sol";

contract Price1FixedTest is FixedFixture {
  function _supplyAA() internal view returns (uint256) {
    return ERC20(cdo.AATranche()).totalSupply();
  }

  function _run(uint256 n, uint256 a, uint256 dt) internal returns (uint256 p0, uint256 p1) {
    _deployFixed(10e18, 3, FULL_ALLOC);
    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);
    _depositAA(alice, n);
    _startEpoch();
    vm.warp(block.timestamp + dt);
    underlying.mint(bob, a);
    vm.startPrank(bob);
    underlying.approve(address(cdo), a);
    cdo.depositDuringEpoch(a, cdo.AATranche());
    vm.stopPrank();
    p0 = cdo.priceAA();
    assertGe(cdo.lastNAVAA() * 1e18, p0 * _supplyAA(), "A-P1 preserved");
    vm.prank(owner);
    cdo.updateAccounting();
    p1 = cdo.priceAA();
  }

  function test_CE_4_fixed_roundingDepositPreservesPriceAA() public {
    (uint256 p0, uint256 p1) = _run(1e18 + 3, 1e19 + 1e18, 0);
    assertGe(p1, p0, "rounding counterexample removed");
    assertFalse(cdo.defaulted(), "no default");
    assertEq(cdo.unclaimedFees(), 0, "no fee accrued");
  }

  function testFuzz_CE_4_fixed_noPriceDrop(uint256 n, uint256 a, uint256 dt) public {
    n = 1e18 + (n % 1_000_000e18);
    a = 1e18 + (a % 1_000_000e18);
    dt = dt % 30 days;
    _deployFixed(10e18, 3, FULL_ALLOC);
    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);
    _depositAA(alice, n);
    _startEpoch();
    vm.warp(block.timestamp + dt);
    underlying.mint(bob, a);
    vm.startPrank(bob);
    underlying.approve(address(cdo), a);
    cdo.depositDuringEpoch(a, cdo.AATranche());
    vm.stopPrank();
    uint256 p0 = cdo.priceAA();
    vm.prank(owner);
    cdo.updateAccounting();
    assertGe(cdo.priceAA(), p0, "no rounding drop");
  }

  function test_CE_4_fixed_juniorAdjustmentPreservesPriceAA() public {
    _deployFixed(10e18, 3, 80000);
    vm.prank(owner);
    cdo.setBBDepositEnabled(true);
    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);

    _depositAA(alice, 900e18);
    underlying.mint(carol, 100e18);
    vm.startPrank(carol);
    underlying.approve(address(cdo), 100e18);
    cdo.depositBB(100e18);
    vm.stopPrank();
    address bb = cdo.BBTranche();
    uint256 bbBal = ERC20(bb).balanceOf(carol);
    vm.prank(carol);
    cdo.requestWithdraw(bbBal, bb);
    assertTrue(int256(uint256(vm.load(address(cdo), bytes32(uint256(300))))) < 0, "negative adjustment (slot 300)");
    _startEpoch();

    underlying.mint(bob, 900e18);
    vm.startPrank(bob);
    underlying.approve(address(cdo), 900e18);
    cdo.depositDuringEpoch(900e18, cdo.AATranche());
    vm.stopPrank();
    uint256 p0 = cdo.priceAA();
    vm.prank(owner);
    cdo.updateAccounting();
    uint256 p1 = cdo.priceAA();
    assertGe(p1, p0, "junior adjustment counterexample removed");
    assertGe(cdo.lastNAVAA() * 1e18, p1 * _supplyAA(), "backed checkpoint");
  }

  function _normalDeposit(bool fixedCopy, bool junior) internal returns (uint256 minted, uint256 price, uint256 nav, uint256 interest) {
    if (fixedCopy) _deployFixed(10e18, 3, FULL_ALLOC);
    else _deployVault(10e18);
    vm.prank(owner); cdo.setBBDepositEnabled(true);
    vm.prank(manager); cdo.setIsDepositDuringEpochDisabled(false);
    _depositAA(alice, 1000e18);
    if (junior) {
      underlying.mint(carol, 100e18);
      vm.startPrank(carol); underlying.approve(address(cdo), 100e18);
      cdo.depositBB(100e18); vm.stopPrank();
    }
    _startEpoch(); vm.warp(block.timestamp + 15 days);
    address tranche = junior ? cdo.BBTranche() : cdo.AATranche();
    underlying.mint(bob, 100e18);
    vm.startPrank(bob); underlying.approve(address(cdo), 100e18);
    minted = cdo.depositDuringEpoch(100e18, tranche); vm.stopPrank();
    price = junior ? cdo.priceBB() : cdo.priceAA();
    nav = junior ? cdo.lastNAVBB() : cdo.lastNAVAA();
    interest = cdo.expectedEpochInterest();
    assertGe(nav * 1e18, price * ERC20(tranche).totalSupply(), "AA/BB checkpoint");
    vm.prank(owner); cdo.updateAccounting();
    assertGe(junior ? cdo.priceBB() : cdo.priceAA(), price, "forced price preserved");
    _stopEpochFunded(10e18);
    assertFalse(cdo.defaulted(), "settlement unaffected");
  }

  function test_CE_4_fixed_normalAAAndBBDepositsMatchOriginal() public {
    for (uint256 side; side < 2; side++) {
      (uint256 m, uint256 p, uint256 n, uint256 i) = _normalDeposit(false, side == 1);
      (uint256 mf, uint256 pf, uint256 nf, uint256 ifixed) = _normalDeposit(true, side == 1);
      assertEq(mf, m, "normal minted amount unchanged");
      assertEq(pf, p, "normal saved price unchanged");
      assertEq(nf, n, "normal NAV unchanged");
      assertEq(ifixed, i, "interest unchanged");
    }
  }

  // Negative control: the requested NAV-only credit fixes A-P1 momentarily,
  // but does not add backing; the next forced accounting still reduces price.
  function test_CE_4_evaluation_navCreditAloneStillLowersPrice() public {
    _deployFixed(10e18, 4, FULL_ALLOC);
    vm.prank(manager); cdo.setIsDepositDuringEpochDisabled(false);
    _depositAA(alice, 1e18 + 3); _startEpoch();
    underlying.mint(bob, 11e18);
    vm.startPrank(bob); underlying.approve(address(cdo), 11e18);
    cdo.depositDuringEpoch(11e18, cdo.AATranche()); vm.stopPrank();
    uint256 price = cdo.priceAA();
    assertGe(cdo.lastNAVAA() * 1e18, price * _supplyAA(), "NAV-only credit restores A-P1");
    assertGt(cdo.lastNAVAA(), cdo.getContractValue(), "credit has no backing");
    vm.prank(owner); cdo.updateAccounting();
    assertGt(price, cdo.priceAA(), "NAV-only fix does not remove counterexample");
  }
}
