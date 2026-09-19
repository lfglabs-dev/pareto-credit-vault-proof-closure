import Contracts.Common

/-!
Source: `@openzeppelin/contracts-upgradeable/proxy/utils/Initializable.sol` (4.9.6),
strategy chain layout (solc 0.8.10 storage layout of `IdleCreditVault`).

Slot 0 packs `uint8 _initialized` (offset 0) and `bool _initializing` (offset 1).
Verity cannot pack two scalars into one slot and rejects `Bool` storage
(VERITY-GAP: packed bool/uint8 slots), so `_initialized` is a word at slot 0
and `_initializing` (offset 1) is declared at the logical slot
`1000000 + 0 * 1000 + 1 = 1000001` (see `audit/source-map.yaml`). The `initializer`/`reinitializer`/
`onlyInitializing` modifiers wrap initialization only; initialization history is
outside the analysed domain (assumption A1), so their bodies are not translated,
and neither are `_disableInitializers()` (constructor-only) and `_isInitializing()`
(modifier-only); both are unreachable from the analysed contracts.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Strategy

open _root_.Verity hiding pure bind
open _root_.Verity.EVM.Uint256
open _root_.Verity.Stdlib.Math
open Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber

verity_contract Initializable where
  storage
    _initialized : Uint256 := slot 0
    _initializing : Uint256 := slot 1000001

  event_defs
    event Initialized(version : Uint256)

  -- Solidity: `_getInitializedVersion() internal view returns (uint8)`.
  function internal view _getInitializedVersion () : Uint256 := do
    let v ← getStorage _initialized
    return v

end ParetoCreditVault.Audit.Verity.Source.Strategy
