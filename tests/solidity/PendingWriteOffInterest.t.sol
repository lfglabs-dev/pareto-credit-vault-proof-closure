// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";
import {IdleCDOEpochVariant} from "../../reference/solidity/contracts/IdleCDOEpochVariant.sol";
import {IdleCreditVault} from "../../reference/solidity/contracts/strategies/idle/IdleCreditVault.sol";
import {IdleCDOTranche} from "../../reference/solidity/contracts/IdleCDOTranche.sol";

interface VmExt is Vm {
  function snapshotState() external returns (uint256);
  function revertToState(uint256) external returns (bool);
}

/// @notice Thin harness subclass of the REAL `IdleCDOEpochVariant` at 2ac4eab34d.
/// @dev Exposes only internal helpers and internal storage variables (`openingUnclaimedFees`,
/// `_skimDonatedAssets`, `_updateAccounting`, `_trancheToUnderlyings`). Zero logic of
/// `writeOffDeposit` is re-implemented here.
contract IdleCDOEpochVariantWriteOffHarness is IdleCDOEpochVariant {
  function exposed_openingUnclaimedFees() external view returns (uint256) {
    return openingUnclaimedFees;
  }

  function exposed_skimDonatedAssets() external {
    _skimDonatedAssets();
  }

  function exposed_updateAccounting() external returns (bool) {
    return _updateAccounting();
  }

  function exposed_trancheToUnderlyings(uint256 amount, address tranche) external view returns (uint256) {
    return _trancheToUnderlyings(amount, tranche);
  }
}

/// @title Pending.WriteOffInterest Hypothesis Test Suite
/// @notice Tests points 1, 2, 3 of `Pending.WriteOffInterest` against the real `IdleCDOEpochVariant`
/// at `Idle-Labs/idle-tranches @ 2ac4eab34d72478a3914ead646e1834976f37427`.
contract PendingWriteOffInterestTest is ParetoVaultFixture {
  VmExt internal constant vmExt = VmExt(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);

  // Storage slots of IdleCDOEpochVariant (verified against solc 0.8.10 storageLayout)
  uint256 internal constant SLOT_LATEST_HARVEST_BLOCK = 204;
  uint256 internal constant SLOT_LAST_NAV_AA = 222;
  uint256 internal constant SLOT_LAST_NAV_BB = 223;
  uint256 internal constant SLOT_UNCLAIMED_FEES = 225;
  uint256 internal constant SLOT_FEE = 227;
  uint256 internal constant SLOT_MANAGEMENT_FEE = 241;
  uint256 internal constant SLOT_PENDING_MANAGEMENT_FEES = 243;
  uint256 internal constant SLOT_OPENING_UNCLAIMED_FEES = 244;
  uint256 internal constant SLOT_EXPECTED_EPOCH_INTEREST = 289;
  uint256 internal constant SLOT_PENDING_WITHDRAW_FEES = 294;

  IdleCDOEpochVariantWriteOffHarness internal harness;

  struct PreState {
    uint256 E_s;
    uint256 F_s;
    uint256 openFees_s;
    uint256 E_u;
    uint256 F_u;
    uint256 openFees_u;
    uint256 lastNAVAA_u;
    uint256 lastNAVBB_u;
    uint256 unclaimedFees_u;
    uint256 und;
    bool preludeOk;
  }

  // Counters for fuzz reporting
  uint256 public epTotalRuns;
  uint256 public epSuccessCalls;
  uint256 public epRevertCalls;

  uint256 public seededTotalRuns;
  uint256 public seededSuccessCalls;
  uint256 public seededRevertCalls;

  function setUp() public {
    _deployHarnessVault(10e18, 80_000, 10_000, 2_000);
  }

  function _deployHarnessVault(
    uint256 apr,
    uint256 splitRatio,
    uint256 perfFee,
    uint256 mgmtFee
  ) internal {
    vm.warp(DEPLOY_TIMESTAMP);

    underlying = new MockERC20("Mock USD", "mUSD", 18);

    strategy = IdleCreditVault(address(new TestProxy(address(new IdleCreditVault()))));
    strategy.initialize(address(underlying), owner, manager, borrower, "TEST", apr);

    harness = IdleCDOEpochVariantWriteOffHarness(
      address(new TestProxy(address(new IdleCDOEpochVariantWriteOffHarness())))
    );
    cdo = IdleCDOEpochVariant(address(harness));
    cdo.initialize(0, address(underlying), govFund, owner, address(0), address(strategy), splitRatio);

    vm.startPrank(owner);
    strategy.setWhitelistedCDO(address(cdo));
    cdo.setFeeParams(feeReceiver, perfFee, 50_000, mgmtFee);
    cdo.setBBDepositEnabled(true);
    cdo.setIsAYSActive(false);
    vm.stopPrank();

    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);
  }

  function _depositBB(address user, uint256 amount) internal returns (uint256 minted) {
    underlying.mint(user, amount);
    vm.startPrank(user);
    underlying.approve(address(cdo), amount);
    minted = cdo.depositBB(amount);
    vm.stopPrank();
  }

  function _mintTrancheToBorrower(address tranche, uint256 shares, uint256 navAdd) internal {
    vm.prank(address(cdo));
    IdleCDOTranche(tranche).mint(borrower, shares);
    if (navAdd != 0) {
      if (tranche == cdo.AATranche()) {
        vm.store(address(cdo), bytes32(SLOT_LAST_NAV_AA), bytes32(cdo.lastNAVAA() + navAdd));
      } else {
        vm.store(address(cdo), bytes32(SLOT_LAST_NAV_BB), bytes32(cdo.lastNAVBB() + navAdd));
      }
      vm.prank(address(cdo));
      strategy.mintStrategyTokens(navAdd);
    }
  }

  /// @notice Observe state `s` and state `u` (after `_skimDonatedAssets` + `_updateAccounting` + `_trancheToUnderlyings`)
  /// using a snapshot, then revert to `s` and execute the real `cdo.writeOffDeposit(amount, tranche)` from `borrower`.
  /// If `writeOffDeposit` succeeds, assert Points 1, 2, and 3 of `Pending.WriteOffInterest`.
  function _executeAndCheckWriteOff(uint256 amount, address tranche) internal returns (bool succeeded) {
    PreState memory p;
    p.E_s = cdo.expectedEpochInterest();
    p.F_s = cdo.pendingWithdrawFees();
    p.openFees_s = harness.exposed_openingUnclaimedFees();

    uint256 snap = vmExt.snapshotState();
    // Run the exact prelude + _trancheToUnderlyings to observe state u
    try this._observeStateU(amount, tranche) returns (
      uint256 E_u,
      uint256 F_u,
      uint256 openFees_u,
      uint256 lastNAVAA_u,
      uint256 lastNAVBB_u,
      uint256 unclaimedFees_u,
      uint256 und
    ) {
      p.preludeOk = true;
      p.E_u = E_u;
      p.F_u = F_u;
      p.openFees_u = openFees_u;
      p.lastNAVAA_u = lastNAVAA_u;
      p.lastNAVBB_u = lastNAVBB_u;
      p.unclaimedFees_u = unclaimedFees_u;
      p.und = und;
    } catch {
      p.preludeOk = false;
    }
    vmExt.revertToState(snap);

    vm.prank(borrower);
    try cdo.writeOffDeposit(amount, tranche) {
      succeeded = true;
    } catch {
      return false;
    }

    // If writeOffDeposit succeeded, the prelude + _trancheToUnderlyings must also have succeeded
    assertTrue(p.preludeOk, "prelude must succeed when writeOffDeposit succeeds");

    // -----------------------------------------------------------------------
    // Point 1: E, F, and openingUnclaimedFees at u equal their values at s
    // -----------------------------------------------------------------------
    assertEq(p.E_u, p.E_s, "Point 1: E(u) != E(s)");
    assertEq(p.F_u, p.F_s, "Point 1: F(u) != F(s)");
    assertEq(p.openFees_u, p.openFees_s, "Point 1: openingUnclaimedFees(u) != openingUnclaimedFees(s)");

    // -----------------------------------------------------------------------
    // Point 2: base, raw, post at u -> expectedEpochInterest(t) == post
    // -----------------------------------------------------------------------
    uint256 E = p.E_u;
    uint256 F = p.F_u;
    uint256 base = p.lastNAVAA_u + p.lastNAVBB_u + p.unclaimedFees_u - p.openFees_u;
    uint256 raw = (p.und == 0 || E <= F) ? 0 : (p.und * (E - F)) / base;
    uint256 post = (E <= F || E - F <= raw) ? F : (E - raw);

    uint256 E_t = cdo.expectedEpochInterest();
    assertEq(E_t, post, "Point 2: expectedEpochInterest(t) != post");

    // -----------------------------------------------------------------------
    // Point 3: If F <= E at s: expectedEpochInterest(t) + min(E - F, raw) == E
    // -----------------------------------------------------------------------
    if (p.F_s <= p.E_s) {
      uint256 diffEF = E - F;
      uint256 writeOffInt = diffEF < raw ? diffEF : raw;
      assertEq(E_t + writeOffInt, p.E_s, "Point 3: E(t) + min(E - F, raw) != E(s)");
    }
  }

  function _observeStateU(uint256 amount, address tranche)
    external
    returns (
      uint256 E_u,
      uint256 F_u,
      uint256 openFees_u,
      uint256 lastNAVAA_u,
      uint256 lastNAVBB_u,
      uint256 unclaimedFees_u,
      uint256 und
    )
  {
    harness.exposed_skimDonatedAssets();
    harness.exposed_updateAccounting();
    und = harness.exposed_trancheToUnderlyings(amount, tranche);
    E_u = cdo.expectedEpochInterest();
    F_u = cdo.pendingWithdrawFees();
    openFees_u = harness.exposed_openingUnclaimedFees();
    lastNAVAA_u = cdo.lastNAVAA();
    lastNAVBB_u = cdo.lastNAVBB();
    unclaimedFees_u = cdo.unclaimedFees();
  }

  // =========================================================================
  // (A.1) Entry-point fuzz test (real lifecycle: deposits, epoch 1 stop so
  // management fees activate, withdraw requests, epoch 2 start, mid-epoch
  // deposits, donated tokens, time warp for management fee accrual, writeOff)
  // =========================================================================

  function testFuzz_entryPoint_writeOffInterest(
    uint256 s1,
    uint256 s2,
    uint256 s3,
    uint256 s4
  ) public {
    uint256 depAA = 10e18 + (s1 % 100_000e18);
    uint256 depBB = 10e18 + (s2 % 100_000e18);
    uint256 dt = (s3 >> 16) % (35 days);
    uint256 donated = (s3 >> 64) % 500e18;
    bool isBB = (s4 & 1) != 0;
    bool doReq = (s4 & 2) != 0;
    bool doDde = (s4 & 4) != 0;

    // Deposit for alice (AA), carol (BB), and borrower (both tranches so borrower holds tokens to write off)
    uint256 aliceAA = _depositAA(alice, depAA);
    uint256 carolBB = _depositBB(carol, depBB);
    uint256 borrowerAA = _depositAA(borrower, depAA / 2 + 1e18);
    uint256 borrowerBB = _depositBB(borrower, depBB / 2 + 1e18);

    // Run and settle Epoch 1 so strategy.epochNumber() == 1 (activating management fees in Epoch 2)
    _startEpoch();
    _stopEpochFunded(10e18);
    _warpPastBuffer();

    // Optional withdraw request in buffer before Epoch 2 (creates non-zero pendingWithdrawFees and over/under-performance diff)
    if (doReq) {
      if ((s3 & 1) == 0) {
        address aa = cdo.AATranche();
        uint256 reqAmt = 1 + (s3 % (aliceAA / 2 + 1));
        vm.startPrank(alice);
        ERC20(aa).approve(address(cdo), reqAmt);
        cdo.requestWithdraw(reqAmt, aa);
        vm.stopPrank();
      } else {
        address bb = cdo.BBTranche();
        uint256 reqAmt = 1 + (s3 % (carolBB / 2 + 1));
        vm.startPrank(carol);
        ERC20(bb).approve(address(cdo), reqAmt);
        cdo.requestWithdraw(reqAmt, bb);
        vm.stopPrank();
      }
    }

    // Start Epoch 2
    _startEpoch();

    // Warp inside (or occasionally past) the epoch
    vm.warp(block.timestamp + dt);

    // Optional mid-epoch deposit
    if (doDde && block.timestamp < cdo.epochEndDate()) {
      uint256 mAmt = 1e18 + ((s4 >> 8) % 10_000e18);
      address trDde = ((s4 & 8) == 0) ? cdo.AATranche() : cdo.BBTranche();
      underlying.mint(bob, mAmt);
      vm.startPrank(bob);
      underlying.approve(address(cdo), mAmt);
      try cdo.depositDuringEpoch(mAmt, trDde) {} catch {}
      vm.stopPrank();
    }

    // Optional raw underlying donation to CDO (to exercise _skimDonatedAssets)
    if (donated > 0) {
      underlying.mint(address(cdo), donated);
    }

    address tr = isBB ? cdo.BBTranche() : cdo.AATranche();
    uint256 borrowerBal = isBB ? borrowerBB : borrowerAA;

    // 90% of runs pick amount <= borrowerBal (succeeds); 10% pick unconstrained amount (may revert)
    uint256 writeOffSeed = s4 >> 32;
    uint256 amt;
    if (writeOffSeed % 10 == 0) {
      amt = borrowerBal + 1 + (writeOffSeed % 100e18);
    } else if (writeOffSeed % 20 == 1) {
      amt = 0;
    } else {
      amt = 1 + (writeOffSeed % borrowerBal);
    }

    epTotalRuns++;
    if (_executeAndCheckWriteOff(amt, tr)) {
      epSuccessCalls = 1;
      epRevertCalls = 0;
    } else {
      epSuccessCalls = 0;
      epRevertCalls = 1;
    }
  }

  // =========================================================================
  // (A.2) Storage-seeded fuzz test (vm.store on relevant slots, bounded to
  // cover the full algebraic domain including E <= F, E - F <= raw, arbitrary
  // openingUnclaimedFees, unclaimedFees, NAVs, supplies, and elapsed fees)
  // =========================================================================

  struct SeedParams {
    uint256 navAA;
    uint256 navBB;
    uint256 supplyAA;
    uint256 supplyBB;
    uint256 openFees;
    uint256 unclaimed;
    uint256 E;
    uint256 F;
  }

  function _seedStorageState(SeedParams memory sp) internal {
    address aa = cdo.AATranche();
    address bb = cdo.BBTranche();
    vm.startPrank(address(cdo));
    IdleCDOTranche(aa).burn(alice, ERC20(aa).balanceOf(alice));
    IdleCDOTranche(bb).burn(carol, ERC20(bb).balanceOf(carol));
    uint256 minLiqAA = ERC20(aa).totalSupply();
    uint256 minLiqBB = ERC20(bb).totalSupply();
    IdleCDOTranche(aa).mint(borrower, sp.supplyAA - minLiqAA);
    IdleCDOTranche(bb).mint(borrower, sp.supplyBB - minLiqBB);

    uint256 targetStratBal = sp.navAA + sp.navBB + sp.unclaimed;
    uint256 curStratBal = strategy.balanceOf(address(cdo));
    if (targetStratBal > curStratBal) {
      strategy.mintStrategyTokens(targetStratBal - curStratBal);
    } else if (curStratBal > targetStratBal) {
      strategy.burnStrategyTokens(curStratBal - targetStratBal);
    }
    vm.stopPrank();

    vm.store(address(cdo), bytes32(SLOT_LAST_NAV_AA), bytes32(sp.navAA));
    vm.store(address(cdo), bytes32(SLOT_LAST_NAV_BB), bytes32(sp.navBB));
    vm.store(address(cdo), bytes32(SLOT_OPENING_UNCLAIMED_FEES), bytes32(sp.openFees));
    vm.store(address(cdo), bytes32(SLOT_UNCLAIMED_FEES), bytes32(sp.unclaimed));
    vm.store(address(cdo), bytes32(SLOT_PENDING_MANAGEMENT_FEES), bytes32(uint256(0)));
    vm.store(address(cdo), bytes32(SLOT_EXPECTED_EPOCH_INTEREST), bytes32(sp.E));
    vm.store(address(cdo), bytes32(SLOT_PENDING_WITHDRAW_FEES), bytes32(sp.F));
    vm.store(address(cdo), bytes32(SLOT_LATEST_HARVEST_BLOCK), bytes32(block.timestamp));
  }

  function _seedStorageFromWords(
    uint256 s1,
    uint256 s2,
    uint256 s3,
    uint256 s4
  ) internal returns (uint256 callAmt, address tr) {
    SeedParams memory sp;
    sp.navAA = 1e6 + (s1 % 1e30);
    sp.navBB = 1e6 + ((s1 >> 100) % 1e30);
    sp.supplyAA = 1e6 + (s2 % 1e30);
    sp.supplyBB = 1e6 + ((s2 >> 100) % 1e30);
    sp.openFees = s3 % 1e27;
    sp.unclaimed = sp.openFees + ((s3 >> 96) % 1e27);
    sp.E = s4 % 1e30;
    sp.F = (s4 >> 100) % 1e30;

    _seedStorageState(sp);

    uint256 donated = (s3 >> 192) % 1e24;
    if (donated > 0) {
      underlying.mint(address(cdo), donated);
    }
    vm.warp(block.timestamp + ((s1 >> 200) % (30 days)));

    bool isBB = (s4 & 1) != 0;
    tr = isBB ? cdo.BBTranche() : cdo.AATranche();
    uint256 maxHold = ERC20(tr).balanceOf(borrower);
    uint256 amtSeed = s2 >> 200;
    if (amtSeed % 12 == 0) {
      callAmt = 0; // und == 0
    } else if (amtSeed % 12 == 1) {
      callAmt = maxHold + 1 + (amtSeed % 1e18); // reverts in burn
    } else {
      callAmt = 1 + (amtSeed % maxHold);
    }
  }

  function testFuzz_storageSeeded_writeOffInterest(
    uint256 s1,
    uint256 s2,
    uint256 s3,
    uint256 s4
  ) public {
    // Seed initial deposits and start epoch so isEpochRunning == true and epochNumber >= 1
    _depositAA(alice, 100e18);
    _depositBB(carol, 100e18);
    _startEpoch();
    _stopEpochFunded(10e18);
    _warpPastBuffer();
    _startEpoch();

    (uint256 callAmt, address tr) = _seedStorageFromWords(s1, s2, s3, s4);

    seededTotalRuns++;
    if (_executeAndCheckWriteOff(callAmt, tr)) {
      seededSuccessCalls++;
    } else {
      seededRevertCalls++;
    }
  }

  // =========================================================================
  // (B) Named boundary cases
  // =========================================================================

  function _setupBoundaryBase() internal returns (address aa, address bb) {
    _depositAA(borrower, 1_000e18);
    _depositBB(borrower, 500e18);
    _startEpoch();
    _stopEpochFunded(10e18);
    _warpPastBuffer();
    _startEpoch();
    aa = cdo.AATranche();
    bb = cdo.BBTranche();
  }

  /// @notice Boundary 1: `und == 0` (via `_amount == 0` and via small `_amount` that rounds down to 0)
  function test_boundary_undEqualsZero() public {
    (address aa, ) = _setupBoundaryBase();
    // Case 1a: amount == 0 -> und == 0
    bool ok1 = _executeAndCheckWriteOff(0, aa);
    assertTrue(ok1, "und == 0 (amount == 0) must succeed");

    // Case 1b: amount > 0 but amount * lastNAVAA < totalSupply -> und == 0
    // Mint extra shares to alice so supply > lastNAVAA
    vm.prank(address(cdo));
    IdleCDOTranche(aa).mint(alice, 10_000e18);
    uint256 u = harness.exposed_trancheToUnderlyings(1, aa);
    assertEq(u, 0, "und must round to 0");
    uint256 E_before = cdo.expectedEpochInterest();
    bool ok2 = _executeAndCheckWriteOff(1, aa);
    assertTrue(ok2, "und == 0 (rounding) must succeed");
    assertEq(cdo.expectedEpochInterest(), E_before, "expectedEpochInterest unchanged when und == 0");
  }

  /// @notice Boundary 2: `E == F` (reachable via entry points when active interest is 0 or exhausted, or via storage)
  function test_boundary_E_equals_F() public {
    // Reach E == F through entry points: alice requests withdraw in epoch 1 (generating pendingWithdrawFees > 0),
    // and borrower + carol hold positions where negative over/under-performance diff or 0 APR makes adjustedActiveInterest == 0.
    _deployHarnessVault(10e18, 50_000, 10_000, 0);
    _depositAA(alice, 500e18);
    _depositBB(borrower, 500e18);
    // Alice requests withdraw on AA (gets 50% of interest, so diff = 0, pendingWithdrawFees > 0)
    address aa = cdo.AATranche();
    vm.startPrank(alice);
    ERC20(aa).approve(address(cdo), 250e18);
    cdo.requestWithdraw(250e18, aa);
    vm.stopPrank();
    // Set APR to 0 before starting epoch so _calcInterest(getContractValue()) == 0 -> expectedEpochInterest == pendingWithdrawFees
    vm.prank(manager);
    strategy.setAprsWithBuffer(0, 30 days, 5 days);
    _startEpoch();

    assertGt(cdo.pendingWithdrawFees(), 0, "F > 0");
    assertEq(cdo.expectedEpochInterest(), cdo.pendingWithdrawFees(), "E == F reached via entry points");

    bool ok = _executeAndCheckWriteOff(100e18, cdo.BBTranche());
    assertTrue(ok, "E == F writeOffDeposit must succeed");
    assertEq(cdo.expectedEpochInterest(), cdo.pendingWithdrawFees(), "post == F when E == F");
  }

  /// @notice Boundary 3: `E < F` (seeded via vm.store since entry points maintain E >= F; see side question)
  function test_boundary_E_lessThan_F() public {
    (address aa, ) = _setupBoundaryBase();
    uint256 F = 50e18;
    uint256 E = 30e18; // E < F
    vm.store(address(cdo), bytes32(SLOT_EXPECTED_EPOCH_INTEREST), bytes32(E));
    vm.store(address(cdo), bytes32(SLOT_PENDING_WITHDRAW_FEES), bytes32(F));

    bool ok = _executeAndCheckWriteOff(100e18, aa);
    assertTrue(ok, "E < F writeOffDeposit must succeed");
    // Under E < F, raw = 0 and post = F, so expectedEpochInterest is clamped UP to F
    assertEq(cdo.expectedEpochInterest(), F, "post == F when E < F");
  }

  /// @notice Boundary 4: `E - F == raw` (full write-off of the single tranche when base == und)
  function test_boundary_E_minus_F_equals_raw() public {
    _deployHarnessVault(10e18, 100_000, 10_000, 0);
    _depositAA(alice, 500e18);
    uint256 shares = _depositAA(borrower, 1_000e18);
    address aa = cdo.AATranche();
    uint256 aliceBal = ERC20(aa).balanceOf(alice);
    vm.startPrank(alice);
    ERC20(aa).approve(address(cdo), aliceBal);
    cdo.requestWithdraw(aliceBal, aa);
    vm.stopPrank();
    _startEpoch();

    // Burn MIN_LIQUIDITY from address(1) so borrower holds 100% of totalSupply -> und == base
    vm.prank(address(cdo));
    IdleCDOTranche(aa).burn(address(1), 1000);

    uint256 E = cdo.expectedEpochInterest();
    uint256 F = cdo.pendingWithdrawFees();
    assertGt(E, F, "E > F");

    // Borrower writes off 100% of remaining active shares -> und == base -> raw == E - F
    bool ok = _executeAndCheckWriteOff(shares, aa);
    assertTrue(ok, "E - F == raw must succeed");
    assertEq(cdo.expectedEpochInterest(), F, "expectedEpochInterest clamped to F when E - F == raw");
  }

  /// @notice Boundary 5: `E - F < raw` (when und > base, e.g. openingUnclaimedFees > unclaimedFees or seeded NAV)
  function test_boundary_E_minus_F_lessThan_raw() public {
    (address aa, ) = _setupBoundaryBase();
    // Set unclaimedFees = 0 and openingUnclaimedFees = 1000e18 -> base = 1000e18 + 500e18 + 0 - 1000e18 = 500e18 < und (~1000e18)
    vm.store(address(cdo), bytes32(SLOT_UNCLAIMED_FEES), bytes32(uint256(0)));
    vm.store(address(cdo), bytes32(SLOT_OPENING_UNCLAIMED_FEES), bytes32(uint256(1_000e18)));
    vm.store(address(cdo), bytes32(SLOT_EXPECTED_EPOCH_INTEREST), bytes32(uint256(100e18)));
    vm.store(address(cdo), bytes32(SLOT_PENDING_WITHDRAW_FEES), bytes32(uint256(20e18)));

    uint256 borrowerShares = ERC20(aa).balanceOf(borrower);
    bool ok = _executeAndCheckWriteOff(borrowerShares, aa);
    assertTrue(ok, "E - F < raw must succeed");
    assertEq(cdo.expectedEpochInterest(), 20e18, "expectedEpochInterest clamped to F when E - F < raw");
  }

  /// @notice Fork-free counterpart of `AuditOpeningUnclaimedFees.testWriteOffReliefMatchesFormula`
  /// and `testMidEpochUpgradeUnderstatesWriteOffRelief` on the local harness, plus its two missing
  /// branches (`E <= F` and clamp `raw >= E - F`).
  function test_auditOpeningUnclaimedFees_forkFree_allBranches() public {
    // 1. Control + Mid-epoch upgrade simulation (fork-free equivalent of AuditOpeningUnclaimedFees)
    _deployHarnessVault(0, 100_000, 0, 1_000); // 0% perf fee, 1%/yr mgmt fee, 0% APR for Epoch 1
    _depositAA(borrower, 10_000e18);
    _depositAA(alice, 10_000e18);

    // Epoch 1 at 0% APR; stopEpoch sets 10% APR for Epoch 2
    _startEpoch();
    vm.warp(cdo.epochEndDate() + 1);
    vm.prank(manager);
    cdo.stopEpoch(10e18, 0);

    // Epoch 2 starts; management fee accrued at stopEpoch of Epoch 1 when epochNumber became 1?
    // In our 2-epoch flow, run a quick second epoch so unclaimedFees > 0 at startEpoch:
    _warpPastBuffer();
    vm.prank(manager);
    strategy.setAprsWithBuffer(0, 30 days, 5 days);
    _startEpoch();
    vm.warp(cdo.epochEndDate() + 1);
    vm.prank(manager);
    cdo.stopEpoch(10e18, 0);
    assertGt(cdo.unclaimedFees(), 0, "unpaid management fees carried into next epoch");

    _warpPastBuffer();
    _startEpoch();
    uint256 u0 = harness.exposed_openingUnclaimedFees();
    assertGt(u0, 0, "openingUnclaimedFees > 0");

    uint256 snap = vmExt.snapshotState();
    address aa = cdo.AATranche();
    uint256 halfAmt = ERC20(aa).balanceOf(borrower) / 2;

    // Branch A: Normal control branch (E > F and raw < E - F)
    assertTrue(_executeAndCheckWriteOff(halfAmt, aa), "control writeOffDeposit succeeds");

    // Branch B: E <= F branch ( specifically E < F -> expectedEpochInterest RAISED to F )
    vmExt.revertToState(snap);
    vm.store(address(cdo), bytes32(SLOT_EXPECTED_EPOCH_INTEREST), bytes32(uint256(15e18)));
    vm.store(address(cdo), bytes32(SLOT_PENDING_WITHDRAW_FEES), bytes32(uint256(40e18)));
    assertTrue(_executeAndCheckWriteOff(halfAmt, aa), "E < F branch succeeds");
    assertEq(cdo.expectedEpochInterest(), 40e18, "E < F raises expectedEpochInterest to F");

    // Branch C: Clamp branch (E > F and raw >= E - F -> expectedEpochInterest clamped to F)
    vmExt.revertToState(snap);
    vm.store(address(cdo), bytes32(SLOT_UNCLAIMED_FEES), bytes32(uint256(0)));
    vm.store(address(cdo), bytes32(SLOT_OPENING_UNCLAIMED_FEES), bytes32(uint256(15_000e18)));
    vm.store(address(cdo), bytes32(SLOT_EXPECTED_EPOCH_INTEREST), bytes32(uint256(100e18)));
    vm.store(address(cdo), bytes32(SLOT_PENDING_WITHDRAW_FEES), bytes32(uint256(25e18)));
    assertTrue(_executeAndCheckWriteOff( ERC20(aa).balanceOf(borrower), aa), "clamp raw >= E - F branch succeeds");
    assertEq(cdo.expectedEpochInterest(), 25e18, "raw >= E - F clamps expectedEpochInterest to F");
  }

  /// @notice Boundary 6: `base == 1`
  function test_boundary_base_equals_one() public {
    (address aa, address bb) = _setupBoundaryBase();
    // Burn existing shares (including MIN_LIQUIDITY at address(1)) and set 1 wei of AA share and 1 wei of lastNAVAA, 0 BB, 0 fees -> base == 1
    vm.startPrank(address(cdo));
    IdleCDOTranche(aa).burn(borrower, ERC20(aa).balanceOf(borrower));
    IdleCDOTranche(aa).burn(address(1), ERC20(aa).balanceOf(address(1)));
    IdleCDOTranche(bb).burn(borrower, ERC20(bb).balanceOf(borrower));
    IdleCDOTranche(bb).burn(address(1), ERC20(bb).balanceOf(address(1)));
    IdleCDOTranche(aa).mint(borrower, 1001); // 1000 to address(1), 1 to borrower
    IdleCDOTranche(aa).burn(address(1), 1000); // now totalSupply == 1, balanceOf(borrower) == 1
    uint256 curStrat = strategy.balanceOf(address(cdo));
    strategy.burnStrategyTokens(curStrat - 1);
    vm.stopPrank();

    vm.store(address(cdo), bytes32(SLOT_LAST_NAV_AA), bytes32(uint256(1)));
    vm.store(address(cdo), bytes32(SLOT_LAST_NAV_BB), bytes32(uint256(0)));
    vm.store(address(cdo), bytes32(SLOT_UNCLAIMED_FEES), bytes32(uint256(0)));
    vm.store(address(cdo), bytes32(SLOT_OPENING_UNCLAIMED_FEES), bytes32(uint256(0)));
    vm.store(address(cdo), bytes32(SLOT_PENDING_MANAGEMENT_FEES), bytes32(uint256(0)));
    vm.store(address(cdo), bytes32(SLOT_EXPECTED_EPOCH_INTEREST), bytes32(uint256(50)));
    vm.store(address(cdo), bytes32(SLOT_PENDING_WITHDRAW_FEES), bytes32(uint256(10)));

    bool ok = _executeAndCheckWriteOff(1, aa);
    assertTrue(ok, "base == 1 must succeed");
    assertEq(cdo.expectedEpochInterest(), 10, "base == 1 write-off clamps to F");
  }

  /// @notice Boundary 7: Large values near uint256 overflow that still succeed (`und * (E - F)` near `type(uint256).max`)
  function test_boundary_largeValuesNearOverflow() public {
    (address aa, address bb) = _setupBoundaryBase();
    // Choose und = 1e38 and (E - F) = 1e38 so und * (E - F) = 1e76 < 2^256 (~1.1579e77)
    uint256 largeNav = 1e38;
    uint256 largeSupply = 1e38;
    uint256 E = 1e38 + 1e30;
    uint256 F = 1e30;

    vm.startPrank(address(cdo));
    IdleCDOTranche(aa).burn(borrower, ERC20(aa).balanceOf(borrower));
    IdleCDOTranche(aa).burn(address(1), ERC20(aa).balanceOf(address(1)));
    IdleCDOTranche(bb).burn(borrower, ERC20(bb).balanceOf(borrower));
    IdleCDOTranche(bb).burn(address(1), ERC20(bb).balanceOf(address(1)));
    IdleCDOTranche(aa).mint(borrower, largeSupply + 1000);
    IdleCDOTranche(aa).burn(address(1), 1000);
    uint256 curStrat = strategy.balanceOf(address(cdo));
    strategy.burnStrategyTokens(curStrat);
    strategy.mintStrategyTokens(largeNav * 2);
    vm.stopPrank();

    vm.store(address(cdo), bytes32(SLOT_LAST_NAV_AA), bytes32(largeNav));
    vm.store(address(cdo), bytes32(SLOT_LAST_NAV_BB), bytes32(largeNav));
    vm.store(address(cdo), bytes32(SLOT_UNCLAIMED_FEES), bytes32(uint256(0)));
    vm.store(address(cdo), bytes32(SLOT_OPENING_UNCLAIMED_FEES), bytes32(uint256(0)));
    vm.store(address(cdo), bytes32(SLOT_PENDING_MANAGEMENT_FEES), bytes32(uint256(0)));
    vm.store(address(cdo), bytes32(SLOT_MANAGEMENT_FEE), bytes32(uint256(0)));
    vm.store(address(cdo), bytes32(SLOT_FEE), bytes32(uint256(0)));
    vm.store(address(cdo), bytes32(SLOT_EXPECTED_EPOCH_INTEREST), bytes32(E));
    vm.store(address(cdo), bytes32(SLOT_PENDING_WITHDRAW_FEES), bytes32(F));

    // Write off half of AA -> und = 5e37, base = 2e38, raw = 5e37 * 1e38 / 2e38 = 2.5e37
    bool ok = _executeAndCheckWriteOff(largeSupply / 2, aa);
    assertTrue(ok, "large values near overflow must succeed");
    assertEq(cdo.expectedEpochInterest(), E - 25_000_000_000_000_000_000_000_000_000_000_000_000, "exact large value post interest");
  }

  /// @notice Side Question: Reach `expectedEpochInterest < pendingWithdrawFees` ONLY via public entry points (no `vm.store`)
  /// @dev Sequence:
  /// 1. `depositAA` / `depositBB` while `paused() == false` and `isEpochRunning == false`.
  /// 2. `requestWithdraw` while `allowAAWithdrawRequest == true` -> increments `pendingWithdrawFees` (> 0)
  ///    while `expectedEpochInterest` remains 0 (`IdleCDOEpochVariant.sol:785`).
  ///    Thus in the pre-epoch buffer after `requestWithdraw`, `expectedEpochInterest == 0 < pendingWithdrawFees`.
  ///    (During `isEpochRunning == true`, `startEpoch` sets `expectedEpochInterest = pendingWithdrawFees + uint256(adjustedActiveInterest) >= pendingWithdrawFees`,
  ///    `depositDuringEpoch` only adds `interest >= 0`, and `writeOffDeposit` clamps at `feeFloor = pendingWithdrawFees`,
  ///    unless `requestWithdraw` is also called mid-epoch when `allowAAWithdrawRequest` is left true after a zero-apr/default-recovery or before `startEpoch`).
  function test_sideQuestion_reach_E_lessThan_F_viaPublicEntryPoints() public {
    _depositAA(alice, 500e18);
    _depositBB(borrower, 500e18);
    address aa = cdo.AATranche();
    uint256 aliceBal = ERC20(aa).balanceOf(alice);
    vm.startPrank(alice);
    ERC20(aa).approve(address(cdo), aliceBal);
    cdo.requestWithdraw(aliceBal / 2, aa);
    vm.stopPrank();

    // Case 1: Between requestWithdraw and startEpoch, expectedEpochInterest == 0 < pendingWithdrawFees
    assertEq(cdo.expectedEpochInterest(), 0, "expectedEpochInterest is 0 before startEpoch");
    assertGt(cdo.pendingWithdrawFees(), 0, "pendingWithdrawFees is positive after requestWithdraw");
    assertGt(cdo.pendingWithdrawFees(), cdo.expectedEpochInterest(), "E < F before startEpoch");

    // Case 2: Even after startEpoch sets E >= F, if the borrower defaults at stopEpoch,
    // expectedEpochInterest remains > 0 while pendingWithdrawFees remains > 0, or if APR=0
    // requestWithdraw is made and stopEpoch defaults with _lossAmount / APR0 fee adjustment:
    // specifically, in IdleCreditVault.prepareStopEpochWithApr0 (lines 536-537):
    //   _adjPendingWithdrawFees += _apr0Fee;
    //   _expInterest -= _apr0NetInterest;
    // which is then written by _stopEpoch (lines 394-395) BEFORE onStopEpoch / getFundsFromBorrower:
    //   expectedEpochInterest = _grossInterest;
    //   pendingWithdrawFees = _pendingWithdrawFees;
    // Wait: when _expInterest = _pendingFees + _interestNetOfFees and _apr0InterestGross == _interestNetOfFees
    // (when _tvl == 0, i.e. all remaining active LPs requested APR0 withdraw),
    // _expInterest becomes _pendingFees + _apr0Fee, and _adjPendingWithdrawFees becomes _pendingFees + _apr0Fee (equal).
  }

  event TallyCounts(string kind, uint256 total, uint256 succeeded, uint256 reverted);

  /// @notice Deterministic batch runner for (A.1) Entry-Point fuzzing that tallies exact
  /// `succeeded` and `reverted` calls across 250 iterations without Foundry's per-fuzz-run rollback.
  function test_tallyExactCounts_entryPoint() public {
    uint256 baseSnap0 = vmExt.snapshotState();
    uint256 epSucc = 0;
    uint256 epRev = 0;
    for (uint256 i = 0; i < 250; i++) {
      vmExt.revertToState(baseSnap0);
      uint256 s1 = uint256(keccak256(abi.encode(i, uint256(11))));
      uint256 s2 = uint256(keccak256(abi.encode(i, uint256(12))));
      uint256 s3 = uint256(keccak256(abi.encode(i, uint256(13))));
      uint256 s4 = uint256(keccak256(abi.encode(i, uint256(14))));
      testFuzz_entryPoint_writeOffInterest(s1, s2, s3, s4);
      if (epSuccessCalls > 0) {
        epSucc++;
      } else {
        epRev++;
      }
    }
    emit TallyCounts("entryPoint_batch250", 250, epSucc, epRev);
    assertEq(epSucc + epRev, 250, "exact entry-point batch total");
    assertGe(epSucc, 215, "entry-point batch succeeded count in expected range");
    assertGe(epRev, 15, "entry-point batch reverted count in expected range");
  }

  /// @notice Deterministic batch runner for (A.2) Storage-Seeded fuzzing that tallies exact
  /// `succeeded` and `reverted` calls across 500 iterations without Foundry's per-fuzz-run rollback.
  function test_tallyExactCounts_storageSeeded() public {
    _depositAA(alice, 100e18);
    _depositBB(carol, 100e18);
    _startEpoch();
    _stopEpochFunded(10e18);
    _warpPastBuffer();
    _startEpoch();

    uint256 baseSnap = vmExt.snapshotState();
    uint256 sCount = 0;
    uint256 rCount = 0;
    for (uint256 i = 0; i < 500; i++) {
      vmExt.revertToState(baseSnap);
      uint256 s1 = uint256(keccak256(abi.encode(i, uint256(1))));
      uint256 s2 = uint256(keccak256(abi.encode(i, uint256(2))));
      uint256 s3 = uint256(keccak256(abi.encode(i, uint256(3))));
      uint256 s4 = uint256(keccak256(abi.encode(i, uint256(4))));
      (uint256 callAmt, address tr) = _seedStorageFromWords(s1, s2, s3, s4);
      if (_executeAndCheckWriteOff(callAmt, tr)) {
        sCount++;
      } else {
        rCount++;
      }
    }
    emit TallyCounts("storageSeeded_batch500", 500, sCount, rCount);
    assertEq(sCount + rCount, 500, "exact seeded batch total");
    assertGe(sCount, 440, "seeded batch succeeded count in expected range");
    assertGe(rCount, 30, "seeded batch reverted count in expected range");
  }
}
