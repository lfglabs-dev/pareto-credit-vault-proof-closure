// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

/// Only the CDO views used by this initialized AA-only recovery episode.
contract M7RecoveryCdoViews {
  function defaulted() external pure returns (bool) { return true; }
  function expectedEpochInterest() external pure returns (uint256) { return 0; }
  function pendingWithdrawFees() external pure returns (uint256) { return 0; }
  function lastNAVAA() external pure returns (uint256) { return 0; }
  function lastNAVBB() external pure returns (uint256) { return 0; }
  function getContractValue() external pure returns (uint256) { return 1; }
  function finalize(IdleCreditVault vault, address source) external returns (uint256) {
    return vault.finalizeDefaultRecovery(1, source);
  }
}

/// Replays an arbitrary-state Lean witness, not a reachable ERC20 episode.
/// vm.store deliberately violates total-supply consistency: the standard
/// token's unchecked incoming addition then wraps while recovery succeeds.
contract M7RecoveryBackingOverflowTest {
  Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

  function test_M7_arbitraryTokenStateCanLoseFundedBacking() public {
    MockERC20 token = new MockERC20("Recovery", "REC", 18);
    IdleCreditVault vault = IdleCreditVault(address(new TestProxy(address(new IdleCreditVault()))));
    vault.initialize(address(token), address(this), address(this), address(0xA2), "REC", 0);
    M7RecoveryCdoViews cdo = new M7RecoveryCdoViews();
    vault.setWhitelistedCDO(address(cdo));
    vm.store(address(vault), bytes32(uint256(231)), bytes32(uint256(1)));
    vm.store(address(vault), keccak256(abi.encode(address(cdo), uint256(101))), bytes32(uint256(1)));
    vm.store(address(vault), bytes32(uint256(103)), bytes32(uint256(1)));
    vm.store(address(vault), keccak256(abi.encode(address(9), uint256(227))), bytes32(uint256(1)));
    token.mint(address(this), 1);
    token.approve(address(vault), type(uint256).max);
    vm.store(address(token), keccak256(abi.encode(address(vault), uint256(0))), bytes32(type(uint256).max));
    require(vault.balanceOf(address(cdo)) == 1, "active basis setup");
    require(vault.defaultRecoveryInitialized(), "initialization setup");
    require(token.balanceOf(address(vault)) == type(uint256).max, "cash setup");
    require(vault.postDefaultRequests(address(9)) == 1, "funded receipt setup");
    require(cdo.finalize(vault, address(this)) == 0, "BB NAV");
    require(vault.defaultRecoveryFinalized(), "finalized");
    require(token.balanceOf(address(vault)) == 0, "cash wraps to zero");
    require(vault.postDefaultRequests(address(9)) == 1, "receipt preserved");
  }
}
