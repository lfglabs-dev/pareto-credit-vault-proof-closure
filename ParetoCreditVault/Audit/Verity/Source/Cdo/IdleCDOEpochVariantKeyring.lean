import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant

/-! The epoch variant with the opaque IKeyring view boundary registered.
All entry bodies and storage come from the source transcription. The only
changed elaboration choice is the formerly unbound external interface. The
legacy generated base remains available to downstream keyring-zero proofs. -/
namespace ParetoCreditVault.Audit.Verity.Source.Cdo

open _root_.Verity hiding pure bind
open _root_.Verity.EVM.Uint256
open _root_.Verity.Stdlib.Math
open Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber

verity_contract IdleCDOEpochVariantKeyring is IdleCDOEpochVariant where
  storage
  linked_contracts
    keyringOracle : IKeyring := deferred

end ParetoCreditVault.Audit.Verity.Source.Cdo
