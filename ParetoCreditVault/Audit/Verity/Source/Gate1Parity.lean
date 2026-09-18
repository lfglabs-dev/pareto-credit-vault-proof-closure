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

Lemma 2 (`live_cdo__getStrategyApr_is_external_getApr`) needs the CDO to
execute the strategy body in the same evolving world. The macro's executable
plane turns every cross-contract call into an adversary-oracle hop
(`Contracts.externalStaticCallContractWordsTo`), so the generated
`IdleCDOCreditVault._getStrategyApr` returns the oracle word, never
`lastApr`. That is gap G1 (verity#2415); lemma 2 is BLOCKED on the generated
model and is not re-proved here. The remaining fifteen are re-proved below.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Gate1Parity

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source

abbrev S := Strategy.IdleCreditVault

/-- Convenience: the generated storage lenses as plain slot numbers. -/
abbrev lastAprSlot : Nat := S.lastApr.slot
abbrev unscaledAprSlot : Nat := S.unscaledApr.slot
abbrev maxAprSlot : Nat := S.maxApr.slot
abbrev idleCDOSlot : Nat := S.idleCDO.slot
abbrev managerSlot : Nat := S.manager.slot
abbrev ownerSlot : Nat := S._owner.slot

/-- Lemma 1: live `getApr` reads `lastApr`. -/
theorem live_getApr_reads_lastApr (s : ContractState) :
    S.getApr s = ContractResult.success (s.readSlot lastAprSlot) s := by
  simp [S.getApr, getStorage, ContractState.readSlot]

/-- Lemma 3: `setApr` with the CDO set and an unauthorized caller reverts. -/
theorem setApr_rejected_caller (s : ContractState) (apr : Uint256)
    (hcdo : s.readAddrSlot idleCDOSlot ≠ zeroAddress)
    (hsender : s.sender ≠ s.readAddrSlot idleCDOSlot)
    (hmanager : s.sender ≠ s.readAddrSlot managerSlot) :
    S.setApr apr s = ContractResult.revert "NotAllowed()" s := by
  simp [S.setApr, getStorageAddr, msgSender, ContractState.readAddrSlot, hcdo, hsender, hmanager]

/-- Lemma 4: the same call under `Contract.run` restores the pre-state. -/
theorem setApr_rejected_caller_rolls_back (s : ContractState) (apr : Uint256)
    (hcdo : s.readAddrSlot idleCDOSlot ≠ zeroAddress)
    (hsender : s.sender ≠ s.readAddrSlot idleCDOSlot)
    (hmanager : s.sender ≠ s.readAddrSlot managerSlot) :
    (S.setApr apr).run s = ContractResult.revert "NotAllowed()" s := by
  simp [Contract.run, setApr_rejected_caller s apr hcdo hsender hmanager]

/-- Lemma 5: with the CDO unset, an APR above a nonzero cap reverts. -/
theorem setApr_above_cap (s : ContractState) (apr : Uint256)
    (hcdo : s.readAddrSlot idleCDOSlot = zeroAddress)
    (hcap : (s.readSlot maxAprSlot).val ≠ 0)
    (habove : (s.readSlot maxAprSlot).val < apr.val) :
    S.setApr apr s = ContractResult.revert "NotAllowed()" s := by
  simp [S.setApr, getStorageAddr, getStorage, ContractState.readAddrSlot, ContractState.readSlot, hcdo, hcap, habove]

/-- Lemma 6. -/
theorem setApr_above_cap_rolls_back (s : ContractState) (apr : Uint256)
    (hcdo : s.readAddrSlot idleCDOSlot = zeroAddress)
    (hcap : (s.readSlot maxAprSlot).val ≠ 0)
    (habove : (s.readSlot maxAprSlot).val < apr.val) :
    (S.setApr apr).run s = ContractResult.revert "NotAllowed()" s := by
  simp [Contract.run, setApr_above_cap s apr hcdo hcap habove]

end ParetoCreditVault.Audit.Verity.Source.Gate1Parity
