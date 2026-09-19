import ParetoCreditVault.Audit.Verity.Source.Cdo.ContextUpgradeable

/-!
Source: `@openzeppelin/contracts-upgradeable/security/PausableUpgradeable.sol` (4.9.6).
CDO chain layout: `bool _paused` at slot 51 (stored as a 0/1 word: Verity
rejects `Bool` storage, VERITY-GAP), `uint256[49] __gap` at slots 52..100 (not
declarable, see ContextUpgradeable).

Modifiers `whenNotPaused` / `whenPaused` inline the bodies of
`_requireNotPaused` / `_requirePaused`: a Verity modifier that calls an internal
helper fails the macro's automatic frame proof (VERITY-GAP: modifier helper
calls). The helpers are still declared so call sites read like the source.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Cdo

open _root_.Verity hiding pure bind
open _root_.Verity.EVM.Uint256
open _root_.Verity.Stdlib.Math
open Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber

verity_contract PausableUpgradeable is ContextUpgradeable where
  storage
    _paused : Uint256 := slot 51

  event_defs
    event Paused(account : Address)
    event Unpaused(account : Address)

  modifier whenNotPaused := do
    let p ← getStorage _paused
    require (p == 0) "Pausable: paused"

  modifier whenPaused := do
    let p ← getStorage _paused
    require (p != 0) "Pausable: not paused"

  function view paused () : Bool := do
    let p ← getStorage _paused
    return (p != 0)

  -- `view` dropped on both helpers: VERITY-GAP (auto view-frame proof fails on `require`).
  function internal _requireNotPaused () : Unit := do
    let p ← getStorage _paused
    require (p == 0) "Pausable: paused"

  function internal _requirePaused () : Unit := do
    let p ← getStorage _paused
    require (p != 0) "Pausable: not paused"

  function allow_post_interaction_writes internal virtual _pause () with whenNotPaused : Unit := do
    setStorage _paused 1
    let account ← _msgSender
    emit "Paused" [account]

  function allow_post_interaction_writes internal virtual _unpause () with whenPaused : Unit := do
    setStorage _paused 0
    let account ← _msgSender
    emit "Unpaused" [account]

end ParetoCreditVault.Audit.Verity.Source.Cdo
