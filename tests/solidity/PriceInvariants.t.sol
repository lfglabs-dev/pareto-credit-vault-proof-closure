// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";
import {IdleCDOEpochVariant} from "../../reference/solidity/contracts/IdleCDOEpochVariant.sol";
import {IdleCreditVault} from "../../reference/solidity/contracts/strategies/idle/IdleCreditVault.sol";

interface ITrancheSupply {
  function totalSupply() external view returns (uint256);
  function balanceOf(address) external view returns (uint256);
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

  constructor(IdleCDOEpochVariant _cdo, IdleCreditVault _strategy, MockERC20 _u, address _m, address _b, address _o) {
    owner = _o;
    cdo = _cdo; strategy = _strategy; underlying = _u; manager = _m; borrower = _b;
    users[0] = address(0xC1); users[1] = address(0xC2); users[2] = address(0xC3);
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

/// @title Forge invariant fuzzing of the PRICE-1 named assumptions on the pinned Solidity
/// @notice Empirical evidence for A-P1 (checkpoint coherence, both tranches), A-P2 (no
/// unregistered NAV drop; management fee 0 so the fee term vanishes) and A-P3 (fee bound),
/// over random sequences of deposits (AA and BB), epochs, losses, withdraw requests, claims
/// and accounting updates. Complements the Lean invariant proofs; not a substitute.
contract PriceInvariantsTest is ParetoVaultFixture {
  PriceHandler internal handler;

  function setUp() public {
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
    handler = new PriceHandler(cdo, strategy, underlying, manager, borrower, owner);
  }

  function targetContracts() public view returns (address[] memory t) {
    t = new address[](1);
    t[0] = address(handler);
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
    invariant_AP1_checkpointCoherence(); invariant_AP3_feeBound();
  }

  /// A-P1, AA and BB: saved price * supply <= saved tranche NAV * 1e18.
  function invariant_AP1_checkpointCoherence() public view {
    uint256 sAA = ITrancheSupply(cdo.AATranche()).totalSupply();
    uint256 sBB = ITrancheSupply(cdo.BBTranche()).totalSupply();
    assertTrue(cdo.priceAA() * sAA <= cdo.lastNAVAA() * 1e18 + sAA, "A-P1 AA");
    assertTrue(cdo.priceBB() * sBB <= cdo.lastNAVBB() * 1e18 + sBB, "A-P1 BB");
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
}
