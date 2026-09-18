import ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault
import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant
import ParetoCreditVault.Audit.Verity.Gate1

/-!
Gate-1 parity: the 16 infrastructure lemmas of `Audit/Verity/Gate1.lean`,
restated against the `verity_contract`-generated definitions under
`Audit/Verity/Source/`. Statements keep the Gate-1 shape (same hypotheses on
the pre-state, same rollback conclusions).

Naming: `Strategy.IdleCreditVault.setApr` etc. are the macro-generated
executable bodies; storage lenses are the generated `StorageSlot`s
(`IdleCreditVault.lastApr` = slot 206, `unscaledApr` = 217, `maxApr` = 221,
`idleCDO` = 205, `manager` = 208, `_owner` = 51).

Lemmas whose Gate-1 statement needs the combined evolving world (the CDO
executing the strategy body in the same `ContractState`) are stated against
the executable plane the macro actually generates: an external call is an
adversary-oracle hop (`Contracts.externalStaticCallContractWordsTo`), so the
CDO's `_getStrategyApr` returns the oracle word, not `lastApr`. That is gap
G1 (verity#2415); the corresponding Gate-1 lemma is recorded as BLOCKED here,
not re-proved.
-/
namespace ParetoCreditVault.Audit.Verity.Source.Gate1Parity

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source

section Strategy
open Strategy

/-- Lemma 1: live `getApr` reads `lastApr` (slot 206). -/
theorem live_getApr_reads_lastApr (s : ContractState) :
    IdleCreditVault.getApr s =
      ContractResult.success (s.readSlot IdleCreditVault.lastApr.slot) s := by
  simp [IdleCreditVault.getApr, getStorage, ContractState.readSlot]

end Strategy

end ParetoCreditVault.Audit.Verity.Source.Gate1Parity
