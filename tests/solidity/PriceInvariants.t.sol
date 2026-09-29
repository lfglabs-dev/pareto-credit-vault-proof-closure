// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";
import {IdleCDOEpochVariant} from "../../reference/solidity/contracts/IdleCDOEpochVariant.sol";
import {IdleCreditVault} from "../../reference/solidity/contracts/strategies/idle/IdleCreditVault.sol";

interface ITrancheSupply {
  function totalSupply() external view returns (uint256);
  function balanceOf(address) external view returns (uint256);
}

/// @notice Shape the invariant fuzzer expects back from `targetSelectors()`.
/// @dev Declared locally for the same reason as `Vm` in the fixture: no forge-std dependency.
struct FuzzSelector {
  address addr;
  bytes4[] selectors;
}

/// @notice Random-sequence driver for the invariant fuzzer. Every action is wrapped in
/// try/catch: sequences the pinned source rejects are skipped, not reported.
contract PriceHandler {
  Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

  IdleCDOEpochVariant public cdo;
  IdleCreditVault public strategy;
  MockERC20 public underlying;
  address public manager;
  address public borrower;
  address public owner;
  address[3] internal users;

  /// @dev set by an action that legitimately lowers the NAV (registered loss); A-P2 is
  /// only asserted on steps without one.
  bool public lossStep;
  uint256 public calls;
  mapping(bytes32 => uint256) public ok;

  /// @dev Mid-epoch-deposit switch of the handler VARIANT, not of the vault. `immutable`, so the
  /// fuzzer cannot flip it: the A-P1 invariant below is fuzzed on a handler where this is false
  /// (`depositDuringEpoch` is a no-op) and CE-4 is fuzzed on one where it is true.
  /// The vault's own gate (`isDepositDuringEpochDisabled`) is read, never written, by the handler.
  bool public immutable midEpochDepositsEnabled;

  /// @dev How many times the fuzzer reached the mid-epoch-deposit action (successful or not),
  /// and why the attempts that did not execute were skipped. Skips are classified by the source's
  /// own preconditions (IdleCDOEpochVariant L657-668), read from the vault, never worked around.
  uint256 public midEpochDepositAttempts;
  uint256 public ddeSkipDisabledVariant;
  uint256 public ddeSkipEpochNotRunning;
  uint256 public ddeSkipGateClosed;
  uint256 public ddeSkipDefaulted;
  uint256 public ddeSkipPastEpochEnd;
  uint256 public ddeSkipEmptyTranche;
  uint256 public ddeSourceReverted;

  constructor(
    IdleCDOEpochVariant _cdo,
    IdleCreditVault _strategy,
    MockERC20 _u,
    address _m,
    address _b,
    address _o,
    bool _midEpochDepositsEnabled
  ) {
    owner = _o;
    cdo = _cdo; strategy = _strategy; underlying = _u; manager = _m; borrower = _b;
    users[0] = address(0xC1); users[1] = address(0xC2); users[2] = address(0xC3);
    midEpochDepositsEnabled = _midEpochDepositsEnabled;
  }

  function _user(uint256 seed) internal view returns (address) { return users[seed % 3]; }

  function depositAA(uint256 seed, uint256 amt) external {
    lossStep = false; calls++;
    amt = 1e18 + (amt % 10_000e18);
    address u = _user(seed);
    underlying.mint(u, amt);
    vm.startPrank(u);
    underlying.approve(address(cdo), amt);
    try cdo.depositAA(amt) { ok[keccak256("depositAA")]++; } catch {}
    vm.stopPrank();
  }

  function depositBB(uint256 seed, uint256 amt) external {
    lossStep = false; calls++;
    amt = 1e18 + (amt % 10_000e18);
    address u = _user(seed);
    underlying.mint(u, amt);
    vm.startPrank(u);
    underlying.approve(address(cdo), amt);
    try cdo.depositBB(amt) { ok[keccak256("depositBB")]++; } catch {}
    vm.stopPrank();
  }

  /// @notice Mid-epoch deposit through the dedicated source entry point
  /// (`IdleCDOEpochVariant.depositDuringEpoch`, L656-733).
  /// @dev Bounded as the mission specifies: only attempted while `isEpochRunning` and before
  /// `epochEndDate`, amounts in [1e18, 1e24], AA and BB (`bb`), and only when the vault's own
  /// `isDepositDuringEpochDisabled` gate is open. The gate is respected, not bypassed.
  function depositDuringEpoch(uint256 seed, uint256 amt, bool bb) external {
    lossStep = false; calls++; midEpochDepositAttempts++;
    if (!midEpochDepositsEnabled) { ddeSkipDisabledVariant++; return; }
    if (!cdo.isEpochRunning()) { ddeSkipEpochNotRunning++; return; }
    if (cdo.isDepositDuringEpochDisabled()) { ddeSkipGateClosed++; return; }
    if (cdo.defaulted()) { ddeSkipDefaulted++; return; }
    if (block.timestamp >= cdo.epochEndDate()) { ddeSkipPastEpochEnd++; return; }
    address t = bb ? cdo.BBTranche() : cdo.AATranche();
    // the source rejects the first mid-epoch deposit of an empty tranche (pricing discontinuity)
    if (ITrancheSupply(t).totalSupply() == 0) { ddeSkipEmptyTranche++; return; }
    amt = 1e18 + (amt % (1e24 - 1e18 + 1)); // [1e18, 1e24]
    address u = _user(seed);
    underlying.mint(u, amt);
    vm.startPrank(u);
    underlying.approve(address(cdo), amt);
    try cdo.depositDuringEpoch(amt, t) { ok[keccak256("dde")]++; } catch { ddeSourceReverted++; }
    vm.stopPrank();
  }

  function startEpoch(uint256 dt) external {
    lossStep = false; calls++;
    uint256 ready = cdo.epochEndDate() + cdo.bufferPeriod();
    if (block.timestamp < ready) vm.warp(ready);
    vm.warp(block.timestamp + (dt % 3 days));
    vm.prank(manager);
    try cdo.startEpoch() { ok[keccak256("start")]++; } catch {}
  }

  function stopEpoch(uint256 newApr) external {
    lossStep = false; calls++;
    if (!cdo.isEpochRunning()) return;
    vm.warp(cdo.epochEndDate());
    underlying.mint(borrower, 1_000_000e18);
    vm.prank(borrower);
    underlying.approve(address(cdo), type(uint256).max);
    vm.prank(manager);
    try cdo.stopEpoch(1e18 + (newApr % 19e18), 0) { ok[keccak256("stop")]++; } catch {}
  }

  function stopEpochWithLoss(uint256 loss) external {
    calls++;
    if (!cdo.isEpochRunning()) return;
    vm.warp(cdo.epochEndDate());
    underlying.mint(borrower, 1_000_000e18);
    vm.prank(borrower);
    underlying.approve(address(cdo), type(uint256).max);
    uint256 d = cdo.epochDuration();
    vm.prank(manager);
    try cdo.stopEpochWithDuration(10e18, 0, d, 1 + (loss % 1_000e18)) { lossStep = true; ok[keccak256("loss")]++; } catch { lossStep = false; }
  }

  function requestWithdraw(uint256 seed, uint256 frac, bool bb) external {
    lossStep = false; calls++;
    address u = _user(seed);
    address t = bb ? cdo.BBTranche() : cdo.AATranche();
    uint256 bal = ITrancheSupply(t).balanceOf(u);
    if (bal == 0) return;
    vm.prank(u);
    try cdo.requestWithdraw(1 + (frac % bal), t) { ok[keccak256("req")]++; } catch {}
  }

  function claim(uint256 seed) external {
    lossStep = false; calls++;
    vm.prank(_user(seed));
    try cdo.claimWithdrawRequest() { ok[keccak256("claim")]++; } catch {}
  }

  function updateAccounting(uint256 dt) external {
    lossStep = false; calls++;
    vm.warp(block.timestamp + (dt % 10 days));
    vm.prank(owner);
    try cdo.updateAccounting() { ok[keccak256("acct")]++; } catch {}
  }
}

/// @notice Shared deployment for the two handler variants below, plus the invariants that hold
/// on both of them (A-P2, A-P3). A-P1 is asserted only by the without-mid-epoch-deposit variant;
/// with the action enabled it is refuted, see `PriceCE4FuzzTest`.
abstract contract PriceFuzzBase is ParetoVaultFixture {
  PriceHandler internal handler;

  /// @param midEpochDeposits enable the handler's `depositDuringEpoch` action and open the
  /// vault's `isDepositDuringEpochDisabled` gate (manager call, as the source requires).
  function _deployPriceFuzzHarness(bool midEpochDeposits) internal {
    vm.warp(DEPLOY_TIMESTAMP);
    underlying = new MockERC20("Mock USD", "mUSD", 18);
    strategy = IdleCreditVault(address(new TestProxy(address(new IdleCreditVault()))));
    strategy.initialize(address(underlying), owner, manager, borrower, "TEST", 10e18);
    cdo = IdleCDOEpochVariant(address(new TestProxy(address(new IdleCDOEpochVariant()))));
    // 80% of the interest to AA, 20% to BB: both tranches active (AA/BB coverage).
    cdo.initialize(0, address(underlying), govFund, owner, address(0), address(strategy), 80000);
    vm.prank(owner);
    strategy.setWhitelistedCDO(address(cdo));
    vm.prank(owner);
    cdo.setFeeParams(feeReceiver, 10000, 0, 0); // 10% performance fee, no management fee
    vm.prank(owner);
    cdo.setBBDepositEnabled(true);
    if (midEpochDeposits) {
      vm.prank(manager);
      cdo.setIsDepositDuringEpochDisabled(false);
    }
    handler = new PriceHandler(cdo, strategy, underlying, manager, borrower, owner, midEpochDeposits);
  }

  function targetContracts() public view returns (address[] memory t) {
    t = new address[](1);
    t[0] = address(handler);
  }

  /// A-P2 (management fee 0): outside a registered-loss step the contract value never falls
  /// below the saved checkpoint.
  function invariant_AP2_noUnregisteredNavDrop() public view {
    if (handler.lossStep() || cdo.defaulted()) return;
    assertTrue(cdo.getContractValue() + 1 >= cdo.lastNAVAA() + cdo.lastNAVBB(), "A-P2");
  }

  /// A-P3: performance fee within FULL_ALLOC.
  function invariant_AP3_feeBound() public view {
    assertTrue(cdo.fee() <= 100000, "A-P3");
  }

  /// A-P1, AA and BB: saved price * supply <= saved tranche NAV * 1e18 (one price unit of
  /// rounding tolerance). Shared predicate so that the invariant below and the CE-4 refutation
  /// in `PriceCE4FuzzTest` are literally the same relation.
  function _ap1Holds() internal view returns (bool) {
    uint256 sAA = ITrancheSupply(cdo.AATranche()).totalSupply();
    uint256 sBB = ITrancheSupply(cdo.BBTranche()).totalSupply();
    return cdo.priceAA() * sAA <= cdo.lastNAVAA() * 1e18 + sAA
      && cdo.priceBB() * sBB <= cdo.lastNAVBB() * 1e18 + sBB;
  }
}

/// @title Forge invariant fuzzing of the PRICE-1 named assumptions on the pinned Solidity
/// @notice Empirical evidence for A-P1 (checkpoint coherence, both tranches), A-P2 (no
/// unregistered NAV drop; management fee 0 so the fee term vanishes) and A-P3 (fee bound),
/// over random sequences of deposits (AA and BB), epochs, losses, withdraw requests, claims
/// and accounting updates. Complements the Lean invariant proofs; not a substitute.
/// @dev The handler's `depositDuringEpoch` action is DISABLED here. A-P1 is not weakened: the
/// relation is unchanged, only its domain is named. `PriceCE4FuzzTest` refutes the same
/// relation once mid-epoch deposits are allowed (finding F4 / CE-4).
contract PriceInvariantsTest is PriceFuzzBase {
  function setUp() public {
    _deployPriceFuzzHarness(false);
  }

  /// Non-vacuity: a fixed sequence through the handler exercises every action successfully.
  function test_handlerNonVacuous() public {
    handler.depositAA(0, 500e18); handler.depositBB(1, 300e18); handler.depositAA(2, 100e18);
    handler.startEpoch(0); handler.stopEpoch(0);
    handler.requestWithdraw(0, 10e18, false); handler.requestWithdraw(1, 5e18, true);
    handler.startEpoch(0); handler.stopEpochWithLoss(50e18);
    handler.startEpoch(0); handler.stopEpoch(0);
    handler.claim(0); handler.claim(1); handler.updateAccounting(1 days);
    string[8] memory k = ["depositAA","depositBB","start","stop","req","claim","acct","loss"];
    for (uint256 i; i < 8; i++) assertGt(handler.ok(keccak256(bytes(k[i]))), 0, k[i]);
    invariant_AP1_withoutMidEpochDeposit(); invariant_AP3_feeBound();
  }

  /// The A-P1 domain of this suite is real: the mid-epoch-deposit action is reached by the
  /// driver but never executes, so the invariant below says nothing about `depositDuringEpoch`.
  function test_midEpochDepositIsOffInThisVariant() public {
    handler.depositAA(0, 500e18);
    handler.startEpoch(0);
    handler.depositDuringEpoch(1, 100e18, false);
    assertGt(handler.midEpochDepositAttempts(), 0, "action not reached");
    assertEq(handler.ok(keccak256("dde")), 0, "mid-epoch deposit executed in the disabled variant");
    assertTrue(cdo.isDepositDuringEpochDisabled(), "vault gate left closed");
  }

  /// A-P1, AA and BB: saved price * supply <= saved tranche NAV * 1e18. Same relation as the
  /// previous `invariant_AP1_checkpointCoherence`; the name records the handler domain it holds on.
  function invariant_AP1_withoutMidEpochDeposit() public view {
    uint256 sAA = ITrancheSupply(cdo.AATranche()).totalSupply();
    uint256 sBB = ITrancheSupply(cdo.BBTranche()).totalSupply();
    assertTrue(cdo.priceAA() * sAA <= cdo.lastNAVAA() * 1e18 + sAA, "A-P1 AA");
    assertTrue(cdo.priceBB() * sBB <= cdo.lastNAVBB() * 1e18 + sBB, "A-P1 BB");
  }
}

/// @title Same random-sequence fuzzing WITH mid-epoch deposits enabled
/// @notice A-P2 and A-P3 (inherited) are fuzzed over sequences that do include
/// `depositDuringEpoch`; A-P1 is deliberately absent because CE-4 refutes it on this domain
/// (see `PriceCE4FuzzTest`). All nine handler actions are live here.
contract PriceMidEpochInvariantsTest is PriceFuzzBase {
  function setUp() public {
    _deployPriceFuzzHarness(true);
  }

  /// Non-vacuity, deterministic: a fixed sequence through the handler executes
  /// `depositDuringEpoch` on both tranches, so the call counter the guard in
  /// `PriceMidEpochNonVacuityTest` reads is a real counter.
  function test_handlerExecutesDepositDuringEpoch() public {
    handler.depositAA(0, 500e18); handler.depositBB(1, 300e18);
    handler.startEpoch(0);
    handler.depositDuringEpoch(0, 10e18, false); // AA
    handler.depositDuringEpoch(1, 10e18, true);  // BB
    assertEq(handler.ok(keccak256("dde")), 2, "both mid-epoch deposits executed");
    assertFalse(cdo.isDepositDuringEpochDisabled(), "vault gate open in this variant");
    // On this vault (10% performance fee, no junior withdraw request) the dilution stays inside
    // the one-price-unit rounding tolerance of A-P1, which is why the invariant needs the
    // bounded regime of `PriceCE4FuzzTest` to be refuted rather than any mid-epoch deposit.
    assertTrue(_ap1Holds(), "A-P1 still inside tolerance on this sequence");
  }
}

/// @title Per-run non-vacuity of the mid-epoch-deposit action
/// @notice `afterInvariant` runs at the end of every invariant run and requires that the run
/// executed at least one successful `depositDuringEpoch`. This is the call-counter guard the
/// mission asks for: without it a passing A-P2/A-P3 campaign would say nothing about the new
/// action. A-P2 and A-P3 are inherited, so this is also the "many mid-epoch deposits in one
/// epoch" dilution domain: up to 500 consecutive deposits, both tranches, three users, amounts
/// spread over six orders of magnitude.
/// @dev The domain is chosen so that the per-run claim is true by construction rather than with
/// high probability. `setUp` seeds both tranches and starts an epoch, and `targetSelectors`
/// keeps only the three deposit actions -- none of which calls `vm.warp`, stops the epoch, or
/// can reach `_emergencyShutdown`. So `isEpochRunning`, `block.timestamp < epochEndDate`,
/// `!isDepositDuringEpochDisabled`, `!defaulted` and a non-empty tranche supply all hold on
/// every call of every run, and the guard below also asserts that (`ddeSkip*` are zero).
///
/// The nine-action campaign cannot carry the same per-run guarantee, which is why it is a
/// separate contract (`PriceMidEpochInvariantsTest`) with no `afterInvariant`:
/// `stopEpochWithLoss` can wipe BB and reach `_emergencyShutdown` (IdleCDOCreditVault L245),
/// which latches `skipDefaultCheck` -- a word `depositDuringEpoch` is gated on (L661) and no
/// handler action clears; and `startEpoch` warps to `epochEndDate + bufferPeriod` before it
/// tries the call, so a rejected `startEpoch` leaves the clock past `epochEndDate`, where the
/// source refuses mid-epoch deposits (L667). Both were observed as genuine zero-execution runs.
/// Its `depositDuringEpoch` call count is in `forge-test-run.log` instead.
contract PriceMidEpochNonVacuityTest is PriceFuzzBase {
  function setUp() public {
    _deployPriceFuzzHarness(true);
    handler.depositAA(0, 500e18);
    handler.depositBB(1, 300e18);
    handler.startEpoch(0);
  }

  function targetSelectors() public view returns (FuzzSelector[] memory t) {
    bytes4[] memory s = new bytes4[](3);
    s[0] = PriceHandler.depositAA.selector;          // rejected: the source pauses during an epoch
    s[1] = PriceHandler.depositBB.selector;          // rejected: same
    s[2] = PriceHandler.depositDuringEpoch.selector; // the dedicated mid-epoch path
    t = new FuzzSelector[](1);
    t[0] = FuzzSelector(address(handler), s);
  }

  /// Runs once at the end of every invariant run.
  function afterInvariant() public view {
    assertGt(handler.midEpochDepositAttempts(), 0, "mid-epoch deposit action never reached");
    // the run really stayed inside the mid-epoch window, so the counter below is not vacuous
    assertEq(handler.ddeSkipDisabledVariant(), 0, "action disabled in this variant");
    assertEq(handler.ddeSkipEpochNotRunning(), 0, "epoch stopped during the run");
    assertEq(handler.ddeSkipGateClosed(), 0, "vault gate closed during the run");
    assertEq(handler.ddeSkipDefaulted(), 0, "vault defaulted during the run");
    assertEq(handler.ddeSkipPastEpochEnd(), 0, "clock left the epoch window");
    assertEq(handler.ddeSkipEmptyTranche(), 0, "a tranche was empty");
    // every admissible attempt executed, and there was at least one
    assertEq(handler.ddeSourceReverted(), 0, "an admissible mid-epoch deposit reverted");
    assertGt(handler.ok(keccak256("dde")), 0, "no successful depositDuringEpoch in this run");
  }

  /// The ordinary deposit entry points are closed while the epoch runs, so the executions the
  /// guard above counts can only come from `depositDuringEpoch`.
  function test_ordinaryDepositsAreClosedMidEpoch() public {
    uint256 before = handler.ok(keccak256("depositAA"));
    handler.depositAA(0, 500e18);
    handler.depositBB(1, 300e18);
    assertEq(handler.ok(keccak256("depositAA")), before, "depositAA executed mid-epoch");
    handler.depositDuringEpoch(2, 7e18, false);
    assertGt(handler.ok(keccak256("dde")), 0, "depositDuringEpoch executed mid-epoch");
  }
}

/// @title CE-4 under bounded fuzzing: `depositDuringEpoch` breaks A-P1 and the next forced
/// accounting lowers `priceAA`
/// @notice Finding F4 (`tests/solidity/Price1DepositDuringEpoch.t.sol`, brief
/// `audit/briefs/guarantee-price-1.md`) as a search over inputs rather than one witness.
/// @dev `depositDuringEpoch` (L656-733) mints
/// `(amount + trancheInterest) * supply / (lastTrancheNAV + trancheExpected)` shares but adds
/// only `amount` to `lastNAVAA` (`_mintShares`). The shares are worth more than `amount` at the
/// saved price exactly when `trancheInterest * lastNAVAA > amount * trancheExpected`, i.e. when
/// the rate the new deposit is credited at exceeds the rate baked into `expectedEpochInterest`.
/// The bounds below put the run in that regime with margin: a junior holder requests its whole
/// position before the epoch, so `interestForOverUnderPerformance` is negative (the junior's 20%
/// interest share exceeds its <= 6% share of TVL) and `startEpoch` sets `expectedEpochInterest`
/// about 8-9% below `_calcInterest(lastNAVAA)`. `dt <= 2 days` keeps the prorating factor
/// `(remaining + buffer) / (epochDuration + buffer) >= 33/35` above that gap. Fees are zero, so
/// the subsequent `priceAA` reduction is neither a loss, a default, nor fee accrual.
contract PriceCE4FuzzTest is ParetoVaultFixture {
  function _supplyAA() internal view returns (uint256) {
    return ERC20(cdo.AATranche()).totalSupply();
  }

  /// A-P1 (AA leg) exactly as `PriceInvariantsTest.invariant_AP1_withoutMidEpochDeposit` states it.
  function _ap1AAHolds() internal view returns (bool) {
    uint256 s = _supplyAA();
    return cdo.priceAA() * s <= cdo.lastNAVAA() * 1e18 + s;
  }

  function _deployTwoTrancheVault() internal {
    vm.warp(DEPLOY_TIMESTAMP);
    underlying = new MockERC20("Mock USD", "mUSD", 18);
    strategy = IdleCreditVault(address(new TestProxy(address(new IdleCreditVault()))));
    strategy.initialize(address(underlying), owner, manager, borrower, "TEST", 10e18);
    cdo = IdleCDOEpochVariant(address(new TestProxy(address(new IdleCDOEpochVariant()))));
    // two-tranche vault: 80% of the interest to AA
    cdo.initialize(0, address(underlying), govFund, owner, address(0), address(strategy), 80000);
    vm.prank(owner);
    strategy.setWhitelistedCDO(address(cdo));
    // no performance fee, no management fee: the price reduction cannot be a fee
    vm.prank(owner);
    cdo.setFeeParams(feeReceiver, 0, 0, 0);
    vm.prank(owner);
    cdo.setBBDepositEnabled(true);
    vm.prank(manager);
    cdo.setIsDepositDuringEpochDisabled(false);
  }

  function _depositBB(address user, uint256 amount) internal {
    underlying.mint(user, amount);
    vm.startPrank(user);
    underlying.approve(address(cdo), amount);
    cdo.depositBB(amount);
    vm.stopPrank();
  }

  /// @param nAA senior seed deposit, bounded to [1e21, 1e24)
  /// @param bbPart junior seed deposit, bounded to [1%, 6%) of the senior seed
  /// @param amt mid-epoch senior deposit, bounded to [1e18, 1e24)
  /// @param dt how far into the epoch the mid-epoch deposit lands, bounded to [0, 2 days)
  function test_CE4_fuzzFindsAP1Break(uint256 nAA, uint256 bbPart, uint256 amt, uint256 dt) public {
    nAA = 1_000e18 + (nAA % (1e24 - 1_000e18));
    uint256 nBB = nAA / 100 + (bbPart % (nAA / 20));
    amt = 1e18 + (amt % (1e24 - 1e18));
    dt = dt % 2 days;

    _deployTwoTrancheVault();
    _depositAA(alice, nAA);
    _depositBB(carol, nBB);

    // the junior holder requests its whole position before the epoch: its 20% interest share
    // exceeds its share of TVL, so the over/under-performance adjustment is negative
    address bb = cdo.BBTranche();
    uint256 bbBal = ERC20(bb).balanceOf(carol);
    vm.prank(carol);
    cdo.requestWithdraw(bbBal, bb);
    assertTrue(
      int256(uint256(vm.load(address(cdo), bytes32(uint256(300))))) < 0,
      "negative adjustment (slot 300)"
    );

    _startEpoch();
    assertTrue(_ap1AAHolds(), "A-P1 holds at epoch start");
    assertGt(cdo.expectedEpochInterest(), 0, "epoch interest expected");

    vm.warp(block.timestamp + dt);
    underlying.mint(bob, amt);
    vm.startPrank(bob);
    underlying.approve(address(cdo), amt);
    cdo.depositDuringEpoch(amt, cdo.AATranche());
    vm.stopPrank();

    // (1) the mid-epoch deposit breaks the A-P1 checkpoint relation
    assertFalse(_ap1AAHolds(), "A-P1 broken by depositDuringEpoch");
    uint256 p0 = cdo.priceAA();

    // (2) the next forced accounting turns the mismatch into a saved-price reduction
    vm.prank(owner);
    cdo.updateAccounting();
    assertGt(p0, cdo.priceAA(), "forced accounting lowered priceAA");

    // and it is none of the permitted exceptions
    assertFalse(cdo.defaulted(), "no default");
    assertEq(cdo.unclaimedFees(), 0, "no fee accrued");
  }
}
