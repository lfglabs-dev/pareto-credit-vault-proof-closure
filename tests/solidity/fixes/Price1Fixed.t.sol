// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./FixedFixture.sol";

contract Price1FixedTest is FixedFixture {
  function _supplyAA() internal view returns (uint256) {
    return ERC20(cdo.AATranche()).totalSupply();
  }

  // Storage slot of `priceAA` in IdleCDOEpochVariant (and the patched copies, which add no
  // storage): `forge inspect ... storageLayout` reports slot 220.
  uint256 internal constant PRICE_AA_SLOT = 220;

  struct Pre { uint256 price; uint256 nav; uint256 supply; }

  function _pre(address tranche) internal view returns (Pre memory s) {
    bool aa = tranche == cdo.AATranche();
    s.price = aa ? cdo.priceAA() : cdo.priceBB();
    s.nav = aa ? cdo.lastNAVAA() : cdo.lastNAVBB();
    s.supply = ERC20(tranche).totalSupply();
  }

  function _deposit(address user, uint256 a, address tranche) internal returns (uint256 minted) {
    underlying.mint(user, a);
    vm.startPrank(user);
    underlying.approve(address(cdo), a);
    minted = cdo.depositDuringEpoch(a, tranche);
    vm.stopPrank();
  }

  /// Shares minted by the patched copy are nonzero, never exceed the checkpoint cap, and
  /// are worth (at the saved price) at least the prorated principal `a * f`, where
  /// `f = (remaining + buffer) / (duration + buffer)` is the share of the scaled APR period
  /// the deposit participates in.
  /// Uncapped: value = a * (1 + x*f) / (1 + x) >= a * f for f <= 1 (x = full-period
  /// tranche rate). Capped: see `_assertCapBinds`, value >= a - price/1e18 - 1 >= a * f - eps.
  /// eps = price/1e18 + 2 (flooring of `_minted` loses < 1 share, the value floor 1 wei, the
  /// interest floors a few wei) + a/1e12 (the saved price is `floor(nav*1e18/supply)`, a
  /// relative error below 1e-18 per share; 1e-12 of the amount bounds it with wide margin).
  function _assertBacked(uint256 minted, Pre memory s, uint256 a, uint256 remaining) internal view {
    assertGt(minted, 0, "depositor receives shares");
    uint256 cap = (s.nav + a) * 1e18 / s.price - s.supply;
    assertGe(cap, minted, "minted within checkpoint cap");
    uint256 value = minted * s.price / 1e18;
    uint256 eps = s.price / 1e18 + 2 + a / 1e12;
    uint256 buffer = cdo.bufferPeriod();
    assertGe((value + eps) * (cdo.epochDuration() + buffer), a * (remaining + buffer), "prorated principal value");
  }

  /// When the cap binds, the depositor is short by at most one share's rounding
  /// (given A-P1 `supply * price <= nav * 1e18` before the deposit):
  /// cap * price > (nav + a) * 1e18 - price - supply * price >= a * 1e18 - price.
  function _assertCapBinds(uint256 minted, Pre memory s, uint256 a) internal pure {
    assertGe(s.nav * 1e18, s.price * s.supply, "A-P1 before deposit");
    assertEq(minted, (s.nav + a) * 1e18 / s.price - s.supply, "cap binds");
    assertGe(minted * s.price / 1e18 + s.price / 1e18 + 1, a, "capped value >= amount - one share rounding");
  }

  function _run(uint256 n, uint256 a, uint256 dt, bool expectCap) internal returns (uint256 p0, uint256 p1) {
    _deployFixed(10e18, 3, FULL_ALLOC);
    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);
    _depositAA(alice, n);
    _startEpoch();
    vm.warp(block.timestamp + dt);
    address aa = cdo.AATranche();
    Pre memory s = _pre(aa);
    uint256 remaining = cdo.epochEndDate() - block.timestamp;
    uint256 minted = _deposit(bob, a, aa);
    assertEq(cdo.priceAA(), s.price, "saved price unchanged by deposit");
    _assertBacked(minted, s, a, remaining);
    p0 = cdo.priceAA();
    assertGe(cdo.lastNAVAA() * 1e18, p0 * _supplyAA(), "A-P1 preserved");
    if (expectCap) _assertCapBinds(minted, s, a);
    vm.prank(owner);
    cdo.updateAccounting();
    p1 = cdo.priceAA();
  }

  function test_CE_4_fixed_roundingDepositPreservesPriceAA() public {
    (uint256 p0, uint256 p1) = _run(1e18 + 3, 1e19 + 1e18, 0, true);
    assertGe(p1, p0, "rounding counterexample removed");
    assertFalse(cdo.defaulted(), "no default");
    assertEq(cdo.unclaimedFees(), 0, "no fee accrued");
  }

  function testFuzz_CE_4_fixed_noPriceDrop(uint256 n, uint256 a, uint256 dt) public {
    n = 1e18 + (n % 1_000_000e18);
    a = 1e18 + (a % 1_000_000e18);
    dt = dt % 30 days;
    (uint256 p0, uint256 p1) = _run(n, a, dt, false);
    assertGe(p1, p0, "no rounding drop");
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

    Pre memory s = _pre(cdo.AATranche());
    uint256 remaining = cdo.epochEndDate() - block.timestamp;
    uint256 minted = _deposit(bob, 900e18, cdo.AATranche());
    _assertBacked(minted, s, 900e18, remaining);
    _assertCapBinds(minted, s, 900e18);
    uint256 p0 = cdo.priceAA();
    assertEq(p0, s.price, "saved price unchanged by deposit");
    vm.prank(owner);
    cdo.updateAccounting();
    uint256 p1 = cdo.priceAA();
    assertGe(p1, p0, "junior adjustment counterexample removed");
    assertGe(cdo.lastNAVAA() * 1e18, p1 * _supplyAA(), "backed checkpoint");
  }

  function _normalDeposit(bool fixedCopy, bool junior) internal returns (uint256 minted, uint256 price, uint256 nav, uint256 interest) {
    if (fixedCopy) _deployFixed(10e18, 3, FULL_ALLOC);
    else _deployVault(10e18);
    if (junior) {
      vm.prank(owner); cdo.setBBDepositEnabled(true);
    }
    vm.prank(manager); cdo.setIsDepositDuringEpochDisabled(false);
    _depositAA(alice, 1000e18);
    if (junior) {
      underlying.mint(carol, 100e18);
      vm.startPrank(carol); underlying.approve(address(cdo), 100e18);
      cdo.depositBB(100e18); vm.stopPrank();
    }
    _startEpoch(); vm.warp(block.timestamp + 15 days);
    address tranche = junior ? cdo.BBTranche() : cdo.AATranche();
    Pre memory s = _pre(tranche);
    uint256 remaining = cdo.epochEndDate() - block.timestamp;
    minted = _deposit(bob, 100e18, tranche);
    _assertBacked(minted, s, 100e18, remaining);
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
    // AA-only fixed-rate mid-epoch deposit succeeds on original (4b5b4a5) and matches fixed copy.
    (uint256 m, uint256 p, uint256 n, uint256 i) = _normalDeposit(false, false);
    (uint256 mf, uint256 pf, uint256 nf, uint256 ifixed) = _normalDeposit(true, false);
    assertEq(mf, m, "normal minted amount unchanged");
    assertEq(pf, p, "normal saved price unchanged");
    assertEq(nf, n, "normal NAV unchanged");
    assertEq(ifixed, i, "interest unchanged");

    // 2-tranche mid-epoch deposit succeeds on pre-4b5b4a5 fixed copy, but reverts on original (4b5b4a5).
    _normalDeposit(true, true);

    _deployVault(10e18);
    vm.prank(owner); cdo.setBBDepositEnabled(true);
    vm.prank(manager); cdo.setIsDepositDuringEpochDisabled(false);
    _depositAA(alice, 1000e18);
    underlying.mint(carol, 100e18);
    vm.startPrank(carol); underlying.approve(address(cdo), 100e18);
    cdo.depositBB(100e18); vm.stopPrank();
    _startEpoch(); vm.warp(block.timestamp + 15 days);

    address aa = cdo.AATranche();
    address bb = cdo.BBTranche();
    underlying.mint(bob, 200e18);
    vm.startPrank(bob);
    underlying.approve(address(cdo), 200e18);
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    cdo.depositDuringEpoch(100e18, aa);
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    cdo.depositDuringEpoch(100e18, bb);
    vm.stopPrank();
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

  function _zeroShareSetup(bool fixedCopy) internal {
    if (fixedCopy) _deployFixed(10e18, 3, FULL_ALLOC);
    else _deployVault(10e18);
    vm.prank(manager); cdo.setIsDepositDuringEpochDisabled(false);
    _depositAA(alice, 1000e18);
    _startEpoch(); vm.warp(block.timestamp + 15 days);
  }

  function _expectZeroShareRevert(uint256 a) internal {
    address aa = cdo.AATranche();
    uint256 supply = _supplyAA();
    uint256 nav = cdo.lastNAVAA();
    underlying.mint(bob, a);
    vm.startPrank(bob);
    underlying.approve(address(cdo), a);
    vm.expectRevert(abi.encodeWithSignature("NotAllowed()"));
    cdo.depositDuringEpoch(a, aa);
    vm.stopPrank();
    assertEq(underlying.balanceOf(bob), a, "deposit not taken");
    assertEq(_supplyAA(), supply, "no shares minted");
    assertEq(cdo.lastNAVAA(), nav, "NAV unchanged");
  }

  // Dust: the proposed share amount floors to 0. The original takes the funds for 0
  // shares (pre-existing behaviour); the patched copy reverts.
  function test_CE_4_fixed_dustDepositRevertsInsteadOfZeroShares() public {
    _zeroShareSetup(false);
    uint256 minted = _deposit(bob, 1, cdo.AATranche());
    assertEq(minted, 0, "original mints zero shares");
    assertEq(underlying.balanceOf(bob), 0, "original takes the dust");
    _zeroShareSetup(true);
    _expectZeroShareRevert(1);
  }

  // Cap-to-zero: the `maxSupply <= supply` branch of `_checkpointMintLimit`. It is only
  // reachable from a state where the saved checkpoint is already overvalued (A-P1 violated);
  // this is forced synthetically by writing a saved price of 2e18 over a 1:1 NAV.
  function test_CE_4_fixed_capToZeroReverts() public {
    _zeroShareSetup(true);
    vm.store(address(cdo), bytes32(PRICE_AA_SLOT), bytes32(uint256(2e18)));
    assertEq(cdo.priceAA(), 2e18, "slot 220 is priceAA");
    assertGe(_supplyAA(), (cdo.lastNAVAA() + 100e18) * 1e18 / 2e18, "maxSupply <= supply");
    _expectZeroShareRevert(100e18);
  }
}
