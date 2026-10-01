// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import "./fixtures/ParetoVaultFixture.sol";

/// Constructs the conditional A-UPG-LAYOUT storage projection, not a replay
/// of the upstream legacy implementation or a physical layout proof.
contract UpgradeStrategyHarness is IdleCreditVault {
  function seedLegacy(address user, uint256 normal, uint256 instant, uint256 principal) external {
    defaultRecoveryInitialized = false;
    canTransfer = true;
    pendingWithdraws = normal;
    pendingInstantWithdraws = instant;
    apr0TotalPrincipal = principal;
    apr0Users[user].principal = principal;
    apr0Users[user].principalEpoch = epochNumber;
    withdrawsRequests[user] = normal - principal;
    instantWithdrawsRequests[user] = instant;
    _mint(user, normal + instant);
  }

  function markApr0FundedWithoutEpochAdvance() external {
    pendingWithdraws = 0;
    apr0TotalPrincipal = 0;
    _mint(idleCDO, 1);
  }
}

contract UpgradeCdoStub {
  uint256 public epochEndDate = 1;
  bool public defaulted;
  function configure(uint256 end, bool def) external { epochEndDate = end; defaulted = def; }
  function isInterestMinted() external pure returns (bool) { return false; }
  function expectedEpochInterest() external pure returns (uint256) { return 0; }
  function pendingWithdrawFees() external pure returns (uint256) { return 0; }
  function lastNAVAA() external pure returns (uint256) { return 1e18; }
  function lastNAVBB() external pure returns (uint256) { return 0; }
  function getContractValue() external pure returns (uint256) { return 1e18; }
  function fee() external pure returns (uint256) { return 0; }
}

contract UpgradePathTest is ParetoVaultFixture {
  UpgradeStrategyHarness internal vault;
  UpgradeCdoStub internal caller;
  MockERC20 internal cash;
  bytes4 internal constant NOT_ALLOWED = bytes4(keccak256("NotAllowed()"));

  function setUp() public {
    cash = new MockERC20("USD", "USD", 18);
    caller = new UpgradeCdoStub();
    vault = UpgradeStrategyHarness(address(new TestProxy(address(new UpgradeStrategyHarness()))));
    vault.initialize(address(cash), address(this), address(this), address(11), "UPGRADE", 0);
    vault.setWhitelistedCDO(address(caller));
  }

  function test_zeroPendingMigratesDuringRunningEpoch() public {
    vault.seedLegacy(alice, 0, 0, 0);
    assertTrue(vault.canTransfer(), "legacy transfers start enabled");
    vm.prank(address(caller));
    vault.requestWithdraw(0, alice, 0);
    assertTrue(vault.defaultRecoveryInitialized(), "migration initializes recovery");
    assertFalse(vault.canTransfer(), "migration disables transfers");
  }

  function test_runningPendingBlocksRequestsPartialFundingAndLoss() public {
    vault.seedLegacy(alice, 200, 0, 0);
    vm.expectRevert(NOT_ALLOWED);
    vm.prank(address(caller));
    vault.requestWithdraw(0, alice, 0);
    vm.expectRevert(NOT_ALLOWED);
    vm.prank(address(caller));
    vault.requestInstantWithdraw(0, alice);
    vm.expectRevert(NOT_ALLOWED);
    vm.prank(address(caller));
    vault.collectWithdrawFunds(199);
    vm.expectRevert(NOT_ALLOWED);
    vault.previewLossAdjustedWithdrawFunds(1);
    assertFalse(vault.defaultRecoveryInitialized(), "reverted calls do not migrate");
    assertEq(vault.pendingWithdraws(), 200, "failed partial funding preserves pending basis");
    (uint256 pending, uint256 active) = vault.previewLossAdjustedWithdrawFunds(0);
    assertEq(pending, 200, "zero loss remains fully fundable");
    assertEq(active, 0, "zero loss has no active allocation");
  }

  function test_fullFundingAllowsRunningMigrationAndLegacyNormalClaim() public {
    vault.seedLegacy(alice, 200, 0, 0);
    cash.mint(address(caller), 200);
    vm.prank(address(caller));
    cash.approve(address(vault), 200);
    vm.prank(address(caller));
    vault.collectWithdrawFunds(200);
    assertEq(vault.pendingWithdraws(), 0, "full funding clears pending aggregate");
    vm.prank(address(caller));
    vault.requestWithdraw(0, alice, 0);
    caller.configure(0, false);
    vm.prank(address(caller));
    assertEq(vault.claimWithdrawRequest(alice), 200, "legacy normal receipt pays at par");
    assertEq(cash.balanceOf(alice), 200, "cash reaches user");
  }

  function test_closedApr0ResetPreservesAndPaysPrincipal() public {
    vault.seedLegacy(alice, 200, 0, 200);
    caller.configure(0, false);
    cash.mint(address(vault), 200);
    vm.prank(address(caller));
    vault.requestWithdraw(0, alice, 0);
    assertEq(vault.pendingWithdraws(), 0, "normal aggregate reset");
    assertEq(vault.apr0TotalPrincipal(), 0, "APR0 aggregate reset");
    (uint256 principal,,,) = vault.apr0Users(alice);
    assertEq(principal, 200, "user principal survives");
    assertEq(vault.balanceOf(alice), 200, "burn backing survives");
    vm.prank(address(caller));
    assertEq(vault.claimWithdrawRequest(alice), 200, "open closed-pool APR0 principal pays");
    assertEq(cash.balanceOf(alice), 200, "user receives principal");
    assertEq(vault.balanceOf(alice), 0, "shares burned exactly once");
  }

  function test_closedResetDoesNotCreateCash() public {
    vault.seedLegacy(alice, 200, 0, 200);
    caller.configure(0, false);
    vm.prank(address(caller));
    vault.requestWithdraw(0, alice, 0);
    vm.expectRevert();
    vm.prank(address(caller));
    vault.claimWithdrawRequest(alice);
    (uint256 principal,,,) = vault.apr0Users(alice);
    assertEq(principal, 200, "failed claim rolls receipt deletion back");
    assertEq(vault.balanceOf(alice), 200, "failed claim rolls burn back");
  }

  function test_instantPendingRequiresFundingBeforeMigration() public {
    vault.seedLegacy(alice, 0, 200, 0);
    caller.configure(0, false);
    vm.expectRevert(NOT_ALLOWED);
    vm.prank(address(caller));
    vault.requestWithdraw(0, alice, 0);
    cash.mint(address(caller), 200);
    vm.prank(address(caller));
    cash.approve(address(vault), 200);
    vm.prank(address(caller));
    vault.collectInstantWithdrawFunds(200);
    vm.prank(address(caller));
    vault.requestWithdraw(0, alice, 0);
    vm.prank(address(caller));
    vault.claimInstantWithdrawRequest(alice);
    assertEq(cash.balanceOf(alice), 200, "funded legacy instant receipt remains payable");
  }

  function test_defaultedPendingBlocksRecoveryFinalization() public {
    vault.seedLegacy(alice, 200, 0, 0);
    caller.configure(0, true);
    vm.expectRevert(NOT_ALLOWED);
    vm.prank(address(caller));
    vault.finalizeDefaultRecovery(0, alice);
    assertFalse(vault.defaultRecoveryInitialized(), "blocked finalization does not migrate");
    assertFalse(vault.defaultRecoveryFinalized(), "blocked finalization does not finalize");
  }

  /// Zero pending counters alone do not classify retained APR0 principal as
  /// old funded data. The missing old stop/epoch semantics are an assumption.
  function test_defaultedZeroPendingCurrentApr0ReceiptCannotClaimDespiteCash() public {
    vault.seedLegacy(alice, 200, 0, 200);
    vault.markApr0FundedWithoutEpochAdvance();
    cash.mint(address(vault), 200);
    caller.configure(0, true);
    vm.prank(address(caller));
    vault.finalizeDefaultRecovery(0, alice);
    assertTrue(vault.defaultRecoveryInitialized(), "zero pending permits migration");
    assertTrue(vault.defaultRecoveryFinalized(), "default finalization succeeds");
    assertEq(vault.pendingWithdraws(), 0, "funded aggregate remains zero");
    assertEq(cash.balanceOf(address(vault)), 200, "funded receipt cash remains held");
    vm.expectRevert(abi.encodeWithSignature("Panic(uint256)", 0x11));
    vm.prank(address(caller));
    vault.claimWithdrawRequest(alice);
    (uint256 principal,,,) = vault.apr0Users(alice);
    assertEq(principal, 200, "reverting default claim retains principal");
    assertEq(vault.balanceOf(alice), 200, "shares remain backed yet cannot be claimed");
    assertEq(cash.balanceOf(alice), 0, "user receives no cash");
  }
}
