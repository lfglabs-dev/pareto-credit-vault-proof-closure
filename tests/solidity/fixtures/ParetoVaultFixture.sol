// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.10;

import {ERC20} from "@openzeppelin/contracts/token/ERC20/ERC20.sol";

import {IdleCDOEpochVariant} from "../../../reference/solidity/contracts/IdleCDOEpochVariant.sol";
import {IdleCreditVault} from "../../../reference/solidity/contracts/strategies/idle/IdleCreditVault.sol";

/// @notice Minimal subset of the Foundry cheatcode interface.
/// @dev Declared locally so these replay artifacts build against the pinned
/// `foundry.toml` (`libs = []`) without adding a forge-std dependency or a remapping.
interface Vm {
  function warp(uint256) external;
  function prank(address) external;
  function startPrank(address) external;
  function stopPrank() external;
  function expectRevert(bytes4) external;
  function expectRevert() external;
  function expectRevert(bytes calldata) external;
  function label(address, string calldata) external;
  function store(address, bytes32, bytes32) external;
  function load(address, bytes32) external view returns (bytes32);
}

/// @notice Mintable underlying used as the vault's `token`.
/// @dev `blockedRecipient` lets a test force the `safeTransfer` to the borrower to revert,
/// which is the source-faithful way to drive `startEpoch` into its `catch` branch
/// (`_transferUnderlyings(strategy)` + `reserveDefaultRecovery` + `_handleBorrowerDefault`).
contract MockERC20 is ERC20 {
  uint8 private immutable _decimals;
  address public blockedRecipient;

  constructor(string memory n, string memory s, uint8 d) ERC20(n, s) {
    _decimals = d;
  }

  function decimals() public view override returns (uint8) {
    return _decimals;
  }

  function mint(address to, uint256 amount) external {
    _mint(to, amount);
  }

  function setBlockedRecipient(address who) external {
    blockedRecipient = who;
  }

  function _transfer(address from, address to, uint256 amount) internal override {
    require(to != blockedRecipient, "MockERC20: recipient blocked");
    super._transfer(from, to, amount);
  }
}

/// @notice Minimal delegatecall proxy.
/// @dev Both `IdleCreditVault` and `IdleCDOCreditVault` set `token = address(1)` in their
/// constructor to block initialization of the implementation, so the pinned contracts can
/// only be exercised behind a proxy.
contract TestProxy {
  address private immutable _implementation;

  constructor(address impl) {
    _implementation = impl;
  }

  fallback() external payable {
    address impl = _implementation;
    assembly {
      calldatacopy(0, 0, calldatasize())
      let result := delegatecall(gas(), impl, 0, calldatasize(), 0, 0)
      returndatacopy(0, 0, returndatasize())
      switch result
      case 0 { revert(0, returndatasize()) }
      default { return(0, returndatasize()) }
    }
  }

  receive() external payable {}
}

/// @notice Shared deployment fixture plus dependency-free assertion helpers.
contract ParetoVaultFixture {
  Vm internal constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);

  uint256 internal constant FULL_ALLOC = 100_000;
  uint256 internal constant ONE_TRANCHE_TOKEN = 1e18;
  uint256 internal constant DEFAULT_EPOCH_DURATION = 30 days;
  uint256 internal constant DEFAULT_BUFFER_PERIOD = 5 days;
  /// @dev `_additionalInit` sets `epochEndDate = block.timestamp - 5 days`, which underflows at
  /// Foundry's default timestamp of 1. Every fixture warps here before deploying the CDO.
  uint256 internal constant DEPLOY_TIMESTAMP = 1_700_000_000;

  MockERC20 internal underlying;
  IdleCreditVault internal strategy;
  IdleCDOEpochVariant internal cdo;

  address internal owner = address(0xA0);
  address internal manager = address(0xA1);
  address internal borrower = address(0xA2);
  address internal feeReceiver = address(0xA3);
  address internal govFund = address(0xA4);

  address internal alice = address(0xB1);
  address internal bob = address(0xB2);
  address internal carol = address(0xB3);

  // -------------------------------------------------------------------------
  // deployment
  // -------------------------------------------------------------------------

  /// @notice Deploy an AA-only credit vault with `_apr` (scaled, 1e18 = 100%) as the initial APR.
  function _deployVault(uint256 _apr) internal {
    vm.warp(DEPLOY_TIMESTAMP);

    underlying = new MockERC20("Mock USD", "mUSD", 18);

    strategy = IdleCreditVault(address(new TestProxy(address(new IdleCreditVault()))));
    strategy.initialize(address(underlying), owner, manager, borrower, "TEST", _apr);

    cdo = IdleCDOEpochVariant(address(new TestProxy(address(new IdleCDOEpochVariant()))));
    // limit = 0 (unlimited), trancheAPRSplitRatio = FULL_ALLOC -> AA-only vault (client answers 3/4).
    cdo.initialize(0, address(underlying), govFund, owner, address(0), address(strategy), FULL_ALLOC);

    vm.prank(owner);
    strategy.setWhitelistedCDO(address(cdo));

    // fee = 0, feeSplit = 0, managementFee = 0 keeps the replay arithmetic exact.
    vm.prank(owner);
    cdo.setFeeParams(feeReceiver, 0, 0, 0);

    vm.label(address(underlying), "underlying");
    vm.label(address(strategy), "strategy");
    vm.label(address(cdo), "cdo");
  }

  // -------------------------------------------------------------------------
  // actions
  // -------------------------------------------------------------------------

  function _depositAA(address user, uint256 amount) internal returns (uint256 minted) {
    underlying.mint(user, amount);
    vm.startPrank(user);
    underlying.approve(address(cdo), amount);
    minted = cdo.depositAA(amount);
    vm.stopPrank();
  }

  function _startEpoch() internal {
    vm.prank(manager);
    cdo.startEpoch();
  }

  /// @notice Stop a running epoch after funding the borrower so it can repay interest + receipts.
  function _stopEpochFunded(uint256 newApr) internal {
    vm.warp(cdo.epochEndDate());
    // Fund the borrower generously; `_stopEpoch` pulls exactly what the source computes.
    underlying.mint(borrower, 1_000_000e18);
    vm.prank(borrower);
    underlying.approve(address(cdo), type(uint256).max);
    vm.prank(manager);
    cdo.stopEpoch(newApr, 0);
  }

  /// @notice Warp past the buffer so the next epoch may start.
  function _warpPastBuffer() internal {
    vm.warp(cdo.epochEndDate() + cdo.bufferPeriod());
  }

  // -------------------------------------------------------------------------
  // assertions (dependency-free)
  // -------------------------------------------------------------------------

  function assertTrue(bool cond, string memory err) internal pure {
    require(cond, err);
  }

  function assertFalse(bool cond, string memory err) internal pure {
    require(!cond, err);
  }

  function assertEq(uint256 a, uint256 b, string memory err) internal pure {
    require(a == b, err);
  }

  function assertNotEq(uint256 a, uint256 b, string memory err) internal pure {
    require(a != b, err);
  }

  function assertGt(uint256 a, uint256 b, string memory err) internal pure {
    require(a > b, err);
  }

  function assertGe(uint256 a, uint256 b, string memory err) internal pure {
    require(a >= b, err);
  }
}
