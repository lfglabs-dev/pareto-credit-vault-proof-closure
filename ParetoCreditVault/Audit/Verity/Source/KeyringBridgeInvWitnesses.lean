import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeConfig

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
namespace ParetoCreditVault.Audit.Verity.Source.KeyringBridge.Witness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Steps Steps.Witness Invariant Keyring.Witness

def depositBefore : ContractState := withKeyring CE4Deployed.before
def requestBefore : ContractState := withKeyring CdoRequestNonvacuity.before

theorem depositBefore_InvD : InvD depositBefore := config_InvD CE4Deployed.before_InvD
theorem requestBefore_InvD : InvD requestBefore := config_InvD CdoRequestNonvacuity.before_InvD

theorem depositBefore_refines : RefinesPareto ctx depositBefore.thisAddress (strategyOf depositBefore) (tokenOf depositBefore) := by
  have hc : depositBefore.thisAddress = cdo := by decide +kernel
  have hs : strategyOf depositBefore = strat := by decide +kernel
  have ht : tokenOf depositBefore = tok := by decide +kernel
  rw [hc, hs, ht]
  exact pareto_refines _ _ _

theorem requestBefore_refines : RefinesPareto ctx requestBefore.thisAddress (strategyOf requestBefore) (tokenOf requestBefore) := by
  have hc : requestBefore.thisAddress = cdo := by decide +kernel
  have hs : strategyOf requestBefore = strat := by decide +kernel
  have ht : tokenOf requestBefore = tok := by decide +kernel
  rw [hc, hs, ht]
  exact pareto_refines _ _ _

theorem depositDuringEpoch_InvD_nonvacuous : ∃ s t v, InvD s ∧
    s.readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa s = .success v t ∧
    ReserveBound t := by
  have hok : okB ((IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa).run depositBefore) = true := by decide +kernel
  obtain ⟨v, t, h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨depositBefore, t, v, depositBefore_InvD, withKeyring_nonzero _, hr,
    KeyringBridge.depositDuringEpoch_preserves_reserve (fun _ _ => true) (fun _ _ => false)
      depositBefore_refines depositBefore_InvD hr⟩

theorem requestWithdraw_InvD_nonvacuous : ∃ s t v, InvD s ∧
    s.readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    IdleCDOEpochVariantKeyring.requestWithdraw yes 1000000000000000000 aa s = .success v t ∧
    CdoNoReceipts t ∧
    ((t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 1))).val ≤
      (t.storageWords (.contractSlot (strategyOf t).toNat 216)).val ∧
    (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 0)) = 0 →
      t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 1)) = 0)) := by
  have hok : okB ((IdleCDOEpochVariantKeyring.requestWithdraw yes 1000000000000000000 aa).run requestBefore) = true := by decide +kernel
  obtain ⟨v, t, h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  have hn : CdoDoesNotRequestItself requestBefore := by unfold CdoDoesNotRequestItself; decide +kernel
  exact ⟨requestBefore, t, v, requestBefore_InvD, withKeyring_nonzero _, hr,
    KeyringBridge.cdo_requestWithdraw_preserves_cdoNoReceipts (fun _ _ => true) (fun _ _ => false)
      requestBefore_refines requestBefore_InvD hn hr,
    KeyringBridge.cdo_requestWithdraw_preserves_foreign_stampRange (fun _ _ => true) (fun _ _ => false)
      requestBefore_refines requestBefore_InvD (Ne.symm hn) hr⟩

/-- Live credentials do not repair CE-4's checkpoint failure. -/
theorem depositDuringEpoch_can_break_InvD : ∃ s t v, InvD s ∧
    s.readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa s = .success v t ∧ ¬ InvD t := by
  have hok : okB ((IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa).run depositBefore) = true := by decide +kernel
  obtain ⟨v, t, h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  have hj := (KeyringBridge.depositDuringEpoch_success ctx (fun _ _ => true) (fun _ _ => false)
    depositBefore_refines depositBefore_InvD.1.deployment.cdo hr).2.2.2.2
  refine ⟨depositBefore, t, v, depositBefore_InvD, withKeyring_nonzero _, hr, ?_⟩
  obtain ⟨e, c, r, rfl⟩ := hj.exists'
  have hb : ¬ EmptyOrCheckpoint
      (ddState depositBefore (strategyOf depositBefore) (tokenOf depositBefore) aa 1000000)
      (aaOf (ddState depositBefore (strategyOf depositBefore) (tokenOf depositBefore) aa 1000000))
      IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot := by
    unfold EmptyOrCheckpoint Checkpoint
    decide +kernel
  intro hi
  apply hb
  simpa only [EmptyOrCheckpoint, Checkpoint, Price1Proof.supplyOf, aaOf, withJ,
    ContractState.readSlot, ContractState.storage, ContractState.readAddrSlot,
    ContractState.storageAddr] using hi.2.aa

end ParetoCreditVault.Audit.Verity.Source.KeyringBridge.Witness
