import Contracts.Common

/-!
Source: `@openzeppelin/contracts-upgradeable/utils/ContextUpgradeable.sol` (4.9.6).
Storage: `uint256[50] __gap` at slots 1..50 in the strategy chain. Verity fixed
storage arrays support only `Uint128` elements (VERITY-GAP: `FixedArray Uint256`
storage), so the gap is not declared; slots 1..50 stay unused.
`_msgData` returns `bytes calldata` and is not needed by the analysed code.

The strategy chain reaches `ContextUpgradeable` through `PausableUpgradeable` only;
`OwnableUpgradeable` reads `msgSender` directly, because Verity rejects the
Solidity diamond (`ContextUpgradeable` reached twice).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Strategy

open _root_.Verity hiding pure bind
open _root_.Verity.EVM.Uint256
open _root_.Verity.Stdlib.Math
open Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber

verity_contract ContextUpgradeable where
  storage

  function internal view _msgSender () : Address := do
    let s ← msgSender
    return s

  function internal pure _contextSuffixLength () : Uint256 := do
    return 0

end ParetoCreditVault.Audit.Verity.Source.Strategy
