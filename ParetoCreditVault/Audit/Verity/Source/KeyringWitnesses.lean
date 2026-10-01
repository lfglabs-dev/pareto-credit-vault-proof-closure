import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariantKeyring
import ParetoCreditVault.Audit.Verity.Source.KeyringRefinement
import ParetoCreditVault.Audit.Verity.Source.Steps.Witnesses
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochDepositEntry

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace ParetoCreditVault.Audit.Verity.Source.Keyring.Witness

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps.Witness

abbrev key : Address := (13 : Address)

def withKeyring (s : ContractState) : ContractState :=
  (s.writeAddrSlot IdleCDOEpochVariantKeyring.keyring.slot key).writeSlot
    IdleCDOEpochVariantKeyring.keyringPolicyId.slot 18

abbrev yes := context ctx (fun _ _ => true)
abbrev no := context ctx (fun _ _ => false)

theorem key_nonzero : key ≠ zeroAddress := by decide +kernel

theorem withKeyring_nonzero (s : ContractState) :
    (withKeyring s).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  simpa only [withKeyring, ParetoCreditVault.Audit.Common.Exec.readAddrSlot_writeSlot,
    ContractState.readAddrSlot_writeAddrSlot_same] using key_nonzero


theorem deposit_yes :
    okB ((IdleCDOEpochVariantKeyring.depositAA yes 1000000).run (withKeyring cdoBase)) = true := by
  decide +kernel

theorem deposit_no :
    okB ((IdleCDOEpochVariantKeyring.depositAA no 1000000).run (withKeyring cdoBase)) = false := by
  decide +kernel

theorem depositDuringEpoch_yes :
    okB ((IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa).run (withKeyring epochDD)) = true := by
  decide +kernel

theorem depositDuringEpoch_no :
    okB ((IdleCDOEpochVariantKeyring.depositDuringEpoch no 1000000 aa).run (withKeyring epochDD)) = false := by
  decide +kernel

theorem requestWithdraw_yes :
    okB ((IdleCDOEpochVariantKeyring.requestWithdraw yes 500000000 aa).run (withKeyring epochBase)) = true := by
  decide +kernel

theorem requestWithdraw_no :
    okB ((IdleCDOEpochVariantKeyring.requestWithdraw no 500000000 aa).run (withKeyring epochBase)) = false := by
  decide +kernel

/-- EVM-style top-level rollback for every failing generated execution. -/
theorem failure_snapshot {α : Type} (body : Contract α) (s : ContractState)
    (h : okB (body.run s) = false) : ∃ msg, body.run s = .revert msg s := by
  unfold Contract.run at h ⊢
  cases he : body s with
  | success v t => simp [he, okB] at h
  | «revert» msg t => exact ⟨msg, rfl⟩

/-- Nonzero-keyring successful generated depositAA, policy 18. -/
theorem deposit_allowed_witness :
    ∃ v t, (IdleCDOEpochVariantKeyring.depositAA yes 1000000).run (withKeyring cdoBase) = .success v t ∧
      (withKeyring cdoBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  obtain ⟨v, t, h⟩ := ok_of_okB deposit_yes
  exact ⟨v, t, h, withKeyring_nonzero cdoBase⟩

/-- Nonzero-keyring denied generated depositAA restores the full input state. -/
theorem deposit_denied_witness :
    ∃ msg, (IdleCDOEpochVariantKeyring.depositAA no 1000000).run (withKeyring cdoBase) =
      .revert msg (withKeyring cdoBase) ∧
      (withKeyring cdoBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  obtain ⟨msg, h⟩ := failure_snapshot _ _ deposit_no
  exact ⟨msg, h, withKeyring_nonzero cdoBase⟩

/-- Nonzero-keyring successful generated depositDuringEpoch, policy 18. -/
theorem depositDuringEpoch_allowed_witness :
    ∃ v t, (IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa).run (withKeyring epochDD) = .success v t ∧
      (withKeyring epochDD).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  obtain ⟨v, t, h⟩ := ok_of_okB depositDuringEpoch_yes
  exact ⟨v, t, h, withKeyring_nonzero epochDD⟩

/-- Nonzero-keyring denied generated depositDuringEpoch restores the full input state. -/
theorem depositDuringEpoch_denied_witness :
    ∃ msg, (IdleCDOEpochVariantKeyring.depositDuringEpoch no 1000000 aa).run (withKeyring epochDD) =
      .revert msg (withKeyring epochDD) ∧
      (withKeyring epochDD).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  obtain ⟨msg, h⟩ := failure_snapshot _ _ depositDuringEpoch_no
  exact ⟨msg, h, withKeyring_nonzero epochDD⟩

/-- Nonzero-keyring successful generated requestWithdraw, policy 18. -/
theorem requestWithdraw_allowed_witness :
    ∃ v t, (IdleCDOEpochVariantKeyring.requestWithdraw yes 500000000 aa).run (withKeyring epochBase) = .success v t ∧
      (withKeyring epochBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  obtain ⟨v, t, h⟩ := ok_of_okB requestWithdraw_yes
  exact ⟨v, t, h, withKeyring_nonzero epochBase⟩

/-- Nonzero-keyring denied generated requestWithdraw restores the full input state. -/
theorem requestWithdraw_denied_witness :
    ∃ msg, (IdleCDOEpochVariantKeyring.requestWithdraw no 500000000 aa).run (withKeyring epochBase) =
      .revert msg (withKeyring epochBase) ∧
      (withKeyring epochBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  obtain ⟨msg, h⟩ := failure_snapshot _ _ requestWithdraw_no
  exact ⟨msg, h, withKeyring_nonzero epochBase⟩

end ParetoCreditVault.Audit.Verity.Source.Keyring.Witness
