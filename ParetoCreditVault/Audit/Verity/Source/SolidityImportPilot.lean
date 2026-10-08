import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Transactions

/-! Direct imports of the unchanged vendored Solidity. Runtime closures only:
constructors and initialization are not certified by this pilot. -/
namespace ParetoCreditVault.Audit.Verity.Source.SolidityImportPilot

solidity_profile paretoBuild where
  solc := "0.8.10+commit.fc410830"
  evmVersion := "london"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import ownable from "reference/solidity"
  entry "packages/openzeppelin/contracts-upgradeable/access/OwnableUpgradeable.sol"
  using paretoBuild
  contract OwnableUpgradeable
  function owner()
  function _checkOwner()
  function _transferOwnership(address)
  function renounceOwnership()
  function transferOwnership(address)

solidity_import pausable from "reference/solidity"
  entry "packages/openzeppelin/contracts-upgradeable/security/PausableUpgradeable.sol"
  using paretoBuild
  contract PausableUpgradeable
  function paused()
  function _requireNotPaused()
  function _requirePaused()
  function _pause()
  function _unpause()

solidity_import reentrancy from "reference/solidity"
  entry "packages/openzeppelin/contracts-upgradeable/security/ReentrancyGuardUpgradeable.sol"
  using paretoBuild
  contract ReentrancyGuardUpgradeable
  function _nonReentrantBefore()
  function _nonReentrantAfter()
  function _reentrancyGuardEntered()

solidity_import erc20 from "reference/solidity"
  entry "packages/openzeppelin/contracts/token/ERC20/ERC20.sol"
  using paretoBuild
  contract ERC20
  function decimals()
  function totalSupply()
  function balanceOf(address)
  function allowance(address,address)
  function transfer(address,uint256)
  function approve(address,uint256)
  function transferFrom(address,address,uint256)
  function increaseAllowance(address,uint256)
  function decreaseAllowance(address,uint256)
  function _transfer(address,address,uint256)
  function _mint(address,uint256)
  function _burn(address,uint256)
  function _approve(address,address,uint256)
  function _spendAllowance(address,address,uint256)

solidity_import tranche from "reference/solidity"
  entry "contracts/IdleCDOTranche.sol"
  using paretoBuild
  contract IdleCDOTranche
  function mint(address,uint256)
  function burn(address,uint256)
  function totalSupply()
  function balanceOf(address)
  function allowance(address,address)
  function transfer(address,uint256)
  function approve(address,uint256)

end ParetoCreditVault.Audit.Verity.Source.SolidityImportPilot
