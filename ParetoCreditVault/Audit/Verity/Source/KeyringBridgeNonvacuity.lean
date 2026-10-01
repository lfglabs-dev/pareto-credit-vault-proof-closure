import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeWitnesses
namespace ParetoCreditVault.Audit.Verity.Source.KeyringBridge.Witness
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Steps Steps.Witness Keyring.Witness

theorem baseAA_bridge_nonvacuous : ∃ v t,
    IdleCDOCreditVault.depositAA yes 1000000 (withKeyring cdoBase) = .success v t ∧
    (withKeyring cdoBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    v = depositReturn (withKeyring cdoBase) strat tok aa 1000000 ∧ Jrnl (depositState (withKeyring cdoBase) strat tok aa 1000000) t := by
  obtain ⟨v, t, h, hk⟩ := baseAA_success
  have hw : CdoWired strat tok aa bb (withKeyring cdoBase) := by
    constructor <;> decide +kernel
  have href : RefinesPareto ctx (withKeyring cdoBase).thisAddress strat tok := pareto_refines cdo strat tok
  have hs := (Steps.depositAA_success (Keyring.context_refines href (fun _ _ => true) (fun _ _ => false)) hw h)
  exact ⟨v, t, h, hk, hs⟩

theorem baseBB_bridge_nonvacuous : ∃ v t,
    IdleCDOCreditVault.depositBB yes 1000000 (withKeyring cdoBase) = .success v t ∧
    (withKeyring cdoBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    v = depositReturn (withKeyring cdoBase) strat tok bb 1000000 ∧ Jrnl (depositState (withKeyring cdoBase) strat tok bb 1000000) t := by
  obtain ⟨v, t, h, hk⟩ := baseBB_success
  have hw : CdoWired strat tok aa bb (withKeyring cdoBase) := by
    constructor <;> decide +kernel
  have href : RefinesPareto ctx (withKeyring cdoBase).thisAddress strat tok := pareto_refines cdo strat tok
  have hs := (Steps.depositBB_success (Keyring.context_refines href (fun _ _ => true) (fun _ _ => false)) hw h).2
  exact ⟨v, t, h, hk, hs⟩

theorem epochAA_bridge_nonvacuous : ∃ v t,
    IdleCDOEpochVariantKeyring.depositAA yes 1000000 (withKeyring cdoBase) = .success v t ∧
    (withKeyring cdoBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    v = epochDepositReturn (withKeyring cdoBase) strat tok aa 1000000 ∧ Jrnl (epochDepositState (withKeyring cdoBase) strat tok aa 1000000) t := by
  obtain ⟨v, t, h, hk⟩ := epochAA_success
  have hw : CdoWired strat tok aa bb (withKeyring cdoBase) := by
    constructor <;> decide +kernel
  have href : RefinesPareto ctx (withKeyring cdoBase).thisAddress strat tok := pareto_refines cdo strat tok
  have hs := (KeyringBridge.epochDepositAA_success ctx (fun _ _ => true) (fun _ _ => false) href hw h).2
  exact ⟨v, t, h, hk, hs⟩

theorem epochBB_bridge_nonvacuous : ∃ v t,
    IdleCDOEpochVariantKeyring.depositBB yes 1000000 (withKeyring cdoBase) = .success v t ∧
    (withKeyring cdoBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    v = epochDepositReturn (withKeyring cdoBase) strat tok bb 1000000 ∧ Jrnl (epochDepositState (withKeyring cdoBase) strat tok bb 1000000) t := by
  obtain ⟨v, t, h, hk⟩ := epochBB_success
  have hw : CdoWired strat tok aa bb (withKeyring cdoBase) := by
    constructor <;> decide +kernel
  have href : RefinesPareto ctx (withKeyring cdoBase).thisAddress strat tok := pareto_refines cdo strat tok
  have hs := (KeyringBridge.epochDepositBB_success ctx (fun _ _ => true) (fun _ _ => false) href hw h).2.2
  exact ⟨v, t, h, hk, hs⟩

theorem duringAA_bridge_nonvacuous : ∃ v t,
    IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa (withKeyring epochDD) = .success v t ∧
    (withKeyring epochDD).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    v = ddReturn (withKeyring epochDD) strat tok aa 1000000 ∧ Jrnl (ddState (withKeyring epochDD) strat tok aa 1000000) t := by
  obtain ⟨v, t, h, hk⟩ := duringAA_success
  have hw : CdoWired strat tok aa bb (withKeyring epochDD) := by
    constructor <;> decide +kernel
  have href : RefinesPareto ctx (withKeyring epochDD).thisAddress strat tok := pareto_refines cdo strat tok
  have hs := (KeyringBridge.depositDuringEpoch_success ctx (fun _ _ => true) (fun _ _ => false) href hw h).2.2.2
  exact ⟨v, t, h, hk, hs⟩

theorem duringBB_bridge_nonvacuous : ∃ v t,
    IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 bb (withKeyring bbDuringState) = .success v t ∧
    (withKeyring bbDuringState).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    v = ddReturn (withKeyring bbDuringState) strat tok bb 1000000 ∧ Jrnl (ddState (withKeyring bbDuringState) strat tok bb 1000000) t := by
  obtain ⟨v, t, h, hk⟩ := duringBB_success
  have hw : CdoWired strat tok aa bb (withKeyring bbDuringState) := by
    constructor <;> decide +kernel
  have href : RefinesPareto ctx (withKeyring bbDuringState).thisAddress strat tok := pareto_refines cdo strat tok
  have hs := (KeyringBridge.depositDuringEpoch_success ctx (fun _ _ => true) (fun _ _ => false) href hw h).2.2.2
  exact ⟨v, t, h, hk, hs⟩

theorem requestAA_bridge_nonvacuous : ∃ v t,
    IdleCDOEpochVariantKeyring.requestWithdraw yes 500000000 aa (withKeyring epochBase) = .success v t ∧
    (withKeyring epochBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    v = requestWithdrawReturn (withKeyring epochBase) strat tok aa 500000000 ∧ Jrnl (requestWithdrawState (withKeyring epochBase) strat tok aa 500000000) t := by
  obtain ⟨v, t, h, hk⟩ := requestAA_success
  have hw : CdoWired strat tok aa bb (withKeyring epochBase) := by
    constructor <;> decide +kernel
  have href : RefinesPareto ctx (withKeyring epochBase).thisAddress strat tok := pareto_refines cdo strat tok
  have hs := (KeyringBridge.cdo_requestWithdraw_success ctx (fun _ _ => true) (fun _ _ => false) href hw h).2.2
  exact ⟨v, t, h, hk, hs.1, hs.2.1⟩

end ParetoCreditVault.Audit.Verity.Source.KeyringBridge.Witness
