import Contracts.Common

/-!
Source: `@openzeppelin/contracts-upgradeable/access/OwnableUpgradeable.sol` (4.9.6).
strategy chain layout: `address _owner` at slot 51, `uint256[49] __gap` at 52..100
(not declarable). `_msgSender()` is read as `msgSender` directly because
`ContextUpgradeable` is reached through `ERC20Upgradeable` in the strategy chain
and Verity rejects diamonds. The `onlyOwner` modifier inlines `_checkOwner` (VERITY-GAP:
modifier helper calls).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Strategy

open _root_.Verity hiding pure bind
open _root_.Verity.EVM.Uint256
open _root_.Verity.Stdlib.Math
open Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber

verity_contract OwnableUpgradeable where
  storage
    _owner : Address := slot 51

  event_defs
    event OwnershipTransferred(@indexed previousOwner : Address, @indexed newOwner : Address)

  modifier onlyOwner := do
    let current ← getStorageAddr _owner
    let sender ← msgSender
    require (current == sender) "Ownable: caller is not the owner"

  function view owner () : Address := do
    let o ← getStorageAddr _owner
    return o

  -- `view` dropped: VERITY-GAP (auto view-frame proof fails on `require`).
  function internal _checkOwner () : Unit := do
    let o ← owner
    let sender ← msgSender
    require (o == sender) "Ownable: caller is not the owner"

  function internal _transferOwnership (newOwner : Address) : Unit := do
    let oldOwner ← getStorageAddr _owner
    setStorageAddr _owner newOwner
    emit "OwnershipTransferred" [oldOwner, newOwner]

  function allow_post_interaction_writes renounceOwnership () with onlyOwner : Unit := do
    _transferOwnership zeroAddress

  function allow_post_interaction_writes transferOwnership (newOwner : Address) with onlyOwner : Unit := do
    require (newOwner != zeroAddress) "Ownable: new owner is the zero address"
    _transferOwnership newOwner

end ParetoCreditVault.Audit.Verity.Source.Strategy
