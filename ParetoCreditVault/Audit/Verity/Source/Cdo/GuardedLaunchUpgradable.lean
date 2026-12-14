import ParetoCreditVault.Audit.Verity.Source.Cdo.Initializable
import ParetoCreditVault.Audit.Verity.Source.Cdo.OwnableUpgradeable
import ParetoCreditVault.Audit.Verity.Source.Cdo.ReentrancyGuardUpgradeable

/-!
Source: `contracts/GuardedLaunchUpgradable.sol` (idle-tranches 54502d1), lines 14-86.
Solidity: `abstract contract GuardedLaunchUpgradable is Initializable, OwnableUpgradeable,
ReentrancyGuardUpgradeable`. CDO chain layout: `limit` slot 201,
`governanceRecoveryFund` slot 202.

Deviations (all VERITY-GAP, see `audit/source-map.yaml`):
* `getContractValue()` is abstract in Solidity; Verity has no abstract
  functions, so the parent slot reverts and `IdleCDOCreditVault` overrides it.
* Helpers are declared before their callers: the executable plane elaborates
  Lean `def`s in source order and rejects forward references.
* `transferToken` uses SafeERC20; under assumption A2 (standard ERC-20)
  `safeTransfer` is `transfer` whose `bool` result must be true.
* `_checkOnlyOwner` is `view` in Solidity; the marker is dropped because the
  automatic view-frame proof fails on `require`/`revert` paths.
* `IERC20Upgradeable` is a `deferred` binding (Verity PR #2441, pin 3e08b8dc, G15): the
  one interface is called on several different contracts (`token`, the
  underlying ERC-20, and `strategyToken`, the strategy's own ERC-20), so no
  single named callee is faithful; a deferred typed call is answered by the
  threaded `ExecutableCallContext`, and proofs instantiate it with the faithful
  per-target responder of `Source/Links.lean` (or `ExecutableCallContext.stub`
  where no deferred site is reached). Every function that reaches
  `_erc20BalanceOf`/`transferToken` therefore takes the context binder.
* Zero-argument calls to context-taking helpers are spelled `f()` (VERITY-GAP
  G20: the bare spelling is not threaded).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Cdo

open _root_.Verity hiding pure bind
open _root_.Verity.EVM.Uint256
open _root_.Verity.Stdlib.Math
open Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber

verity_contract GuardedLaunchUpgradable is Initializable, OwnableUpgradeable, ReentrancyGuardUpgradeable where
  storage
    limit : Uint256 := slot 201
    governanceRecoveryFund : Address := slot 202

  errors
    error Is0()
    error ContractLimitReached()
    error NotAuthorized()
    error StrategyTokenProtected()

  interfaces
    interface IERC20Upgradeable where
      function totalSupply() view returns (Uint256)
      function balanceOf(Address) view returns (Uint256)
      function transfer(Address, Uint256) returns (Bool)
      function allowance(Address, Address) view returns (Uint256)
      function approve(Address, Uint256) returns (Bool)
      function transferFrom(Address, Address, Uint256) returns (Bool)
    end

  -- Deferred binding (G15): see the header. `_erc20BalanceOf` is called on the
  -- underlying `token` and on `strategyToken` (the strategy), and the rescue
  -- `transferToken` on an arbitrary token (A4), so the callee is chosen per
  -- target by the proof's responder, never fixed here.
  linked_contracts
    erc20Deferred : IERC20Upgradeable := deferred

  -- L78-80: `_checkIs0(bool _revertCondition) internal pure`
  function internal pure _checkIs0 (_revertCondition : Bool) : Unit := do
    if _revertCondition then
      revert Is0()
    else
      pure ()

  -- L84-86: `_checkNotAuthorized(bool _revertCondition) internal pure`
  function internal pure _checkNotAuthorized (_revertCondition : Bool) : Unit := do
    if _revertCondition then
      revert NotAuthorized()
    else
      pure ()

  -- VERITY-GAP wrapper (belongs to IdleCDOCreditVault L546 in the source): an
  -- `override` body is elaborated at the parent's position, so the child's
  -- `getContractValue` can only call helpers that exist here.
  function internal _erc20BalanceOf (_token : IERC20Upgradeable, _account : Address) : Uint256 := do
    let bal ← _token.balanceOf _account
    return bal

  -- L59: `getContractValue() public virtual view returns (uint256)` (abstract in Solidity).
  function virtual getContractValue () : Uint256 := do
    require false "GuardedLaunchUpgradable: abstract getContractValue"
    return 0

  -- L46-51: `_guarded(uint256 _amount) internal view`
  function internal _guarded (_amount : Uint256) : Unit := do
    let _limit ← getStorage limit
    if _limit > 0 then
      let value ← getContractValue()  -- G20 spelling
      let total ← addPanic value _amount
      if total > _limit then
        revert ContractLimitReached()
      else
        pure ()
    else
      pure ()

  -- L54-56: `_checkOnlyOwner() internal view`
  function allow_post_interaction_writes internal _checkOnlyOwner () : Unit := do
    let o ← owner
    let sender ← msgSender
    _checkNotAuthorized (o != sender)

  -- L63-66: `_setLimit(uint256 _limit) external`
  function allow_post_interaction_writes _setLimit (_limit : Uint256) : Unit := do
    _checkOnlyOwner
    setStorage limit _limit

  -- L91: `_protectedStrategyToken() internal view virtual returns (address)` (abstract in Solidity).
  function internal virtual _protectedStrategyToken () : Address := do
    require false "GuardedLaunchUpgradable: abstract _protectedStrategyToken"
    return zeroAddress

  -- L68-72: `transferToken(address _token, uint256 _value) external`
  function allow_post_interaction_writes reentrancy_trusted transferToken (_token : IERC20Upgradeable, _value : Uint256) : Unit := do
    _checkOnlyOwner
    let protectedToken ← _protectedStrategyToken
    if _token == protectedToken then
      revert StrategyTokenProtected()
    else
      pure ()
    let recovery ← getStorageAddr governanceRecoveryFund
    let ok ← _token.transfer recovery _value
    require ok "SafeERC20: ERC20 operation did not succeed"

end ParetoCreditVault.Audit.Verity.Source.Cdo
