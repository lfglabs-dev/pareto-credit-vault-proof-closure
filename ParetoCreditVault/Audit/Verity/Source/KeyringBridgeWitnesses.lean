import ParetoCreditVault.Audit.Verity.Source.KeyringWitnesses
import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeFrame

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace ParetoCreditVault.Audit.Verity.Source.KeyringBridge.Witness
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Steps Steps.Witness Keyring.Witness

theorem baseAA_success : ∃ v t,
    IdleCDOCreditVault.depositAA yes 1000000 (withKeyring cdoBase) = .success v t ∧
    (withKeyring cdoBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  have hok : okB ((IdleCDOCreditVault.depositAA yes 1000000).run (withKeyring cdoBase)) = true := by
    decide +kernel
  obtain ⟨v, t, h⟩ := ok_of_okB hok
  exact ⟨v, t, run_success_iff.mp h, withKeyring_nonzero cdoBase⟩

theorem baseBB_success : ∃ v t,
    IdleCDOCreditVault.depositBB yes 1000000 (withKeyring cdoBase) = .success v t ∧
    (withKeyring cdoBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  have hok : okB ((IdleCDOCreditVault.depositBB yes 1000000).run (withKeyring cdoBase)) = true := by
    decide +kernel
  obtain ⟨v, t, h⟩ := ok_of_okB hok
  exact ⟨v, t, run_success_iff.mp h, withKeyring_nonzero cdoBase⟩

theorem epochAA_success : ∃ v t,
    IdleCDOEpochVariantKeyring.depositAA yes 1000000 (withKeyring cdoBase) = .success v t ∧
    (withKeyring cdoBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  have hok : okB ((IdleCDOEpochVariantKeyring.depositAA yes 1000000).run (withKeyring cdoBase)) = true := by
    decide +kernel
  obtain ⟨v, t, h⟩ := ok_of_okB hok
  exact ⟨v, t, run_success_iff.mp h, withKeyring_nonzero cdoBase⟩

theorem epochBB_success : ∃ v t,
    IdleCDOEpochVariantKeyring.depositBB yes 1000000 (withKeyring cdoBase) = .success v t ∧
    (withKeyring cdoBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  have hok : okB ((IdleCDOEpochVariantKeyring.depositBB yes 1000000).run (withKeyring cdoBase)) = true := by
    decide +kernel
  obtain ⟨v, t, h⟩ := ok_of_okB hok
  exact ⟨v, t, run_success_iff.mp h, withKeyring_nonzero cdoBase⟩

theorem duringAA_success : ∃ v t,
    IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa (withKeyring epochDD) = .success v t ∧
    (withKeyring epochDD).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  have hok : okB ((IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa).run (withKeyring epochDD)) = true := by
    decide +kernel
  obtain ⟨v, t, h⟩ := ok_of_okB hok
  exact ⟨v, t, run_success_iff.mp h, withKeyring_nonzero epochDD⟩

/-- Secondary single-tranche AA mid-epoch state (`4b5b4a5b90` restricts `depositDuringEpoch`
to AA in single-tranche fixed-rate mode). -/
def bbDuringState : ContractState :=
  epochDD.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot 100

theorem duringBB_success : ∃ v t,
    IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa (withKeyring bbDuringState) = .success v t ∧
    (withKeyring bbDuringState).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  have hok : okB ((IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa).run (withKeyring bbDuringState)) = true := by
    decide +kernel
  obtain ⟨v, t, h⟩ := ok_of_okB hok
  exact ⟨v, t, run_success_iff.mp h, withKeyring_nonzero bbDuringState⟩

theorem requestAA_success : ∃ v t,
    IdleCDOEpochVariantKeyring.requestWithdraw yes 500000000 aa (withKeyring epochBase) = .success v t ∧
    (withKeyring epochBase).readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
  have hok : okB ((IdleCDOEpochVariantKeyring.requestWithdraw yes 500000000 aa).run (withKeyring epochBase)) = true := by
    decide +kernel
  obtain ⟨v, t, h⟩ := ok_of_okB hok
  exact ⟨v, t, run_success_iff.mp h, withKeyring_nonzero epochBase⟩

end ParetoCreditVault.Audit.Verity.Source.KeyringBridge.Witness
