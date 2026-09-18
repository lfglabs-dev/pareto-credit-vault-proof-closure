import Contracts.Common

/-!
Source: `@openzeppelin/contracts-upgradeable/security/ReentrancyGuardUpgradeable.sol` (4.9.6).
strategy chain layout: `uint256 _status` at slot 151, `uint256[49] __gap` at 152..200
(not declarable). The `nonReentrant` modifier has a postlude (`_nonReentrantAfter`
after the body); Verity modifiers are precondition-only (documented out of scope
in docs/MODIFIERS_AND_INHERITANCE.md), so the modifier is not declared. No
in-scope Pareto function uses `nonReentrant`; the two halves are translated as
the source's private helpers.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Strategy

open _root_.Verity hiding pure bind
open _root_.Verity.EVM.Uint256
open _root_.Verity.Stdlib.Math
open Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber

verity_contract ReentrancyGuardUpgradeable where
  storage
    _status : Uint256 := slot 151

  constants
    _NOT_ENTERED : Uint256 := 1
    _ENTERED : Uint256 := 2

  function internal _nonReentrantBefore () : Unit := do
    let s ← getStorage _status
    require (s != _ENTERED) "ReentrancyGuard: reentrant call"
    setStorage _status _ENTERED

  function internal _nonReentrantAfter () : Unit := do
    setStorage _status _NOT_ENTERED

  function internal view _reentrancyGuardEntered () : Bool := do
    let s ← getStorage _status
    return (s == _ENTERED)

end ParetoCreditVault.Audit.Verity.Source.Strategy
