import ParetoCreditVault.Audit.Verity.Source.InvariantEpochDefaultStopped

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy Interest1Start
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem startEpoch_requires_defaulted_zero {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {v : Unit}
    (h : IdleCDOEpochVariant.startEpoch ctx s = .success v t) :
    s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
  simp only [IdleCDOEpochVariant.startEpoch] at h
  peel u a hA
  have hprefix := (checkOnlyOwnerOrManager_eq _ _ _ trivial hA).1.1
  peel duration b hB
  obtain ⟨hDuration,hStateB⟩ := getStorage_inv hB
  rw [hStateB,hDuration] at h
  peel defaulted c hC
  obtain ⟨hDefault,hStateC⟩ := getStorage_inv hC
  rw [hStateC,hDefault] at h
  by_contra hz
  have hne : a.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 := by
    change a.storageWords (.slot _) ≠ 0
    rw [hprefix]
    exact hz
  have hb : (a.readSlot IdleCDOEpochVariant.defaulted.slot != 0) = true := by simp [hne]
  simp only [hb,↓reduceIte] at h
  peel u d hD
  exact absurd hD revertCustomError_not_success

theorem start_default_guard_nonvacuous : ∃ s t,
    DeploymentWiring s ∧ IdleCDOEpochVariant.startEpoch Steps.Witness.ctx s = .success () t ∧
    s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 :=
  ⟨EpochEndWitness.before,EpochEndWitness.started,EpochEndWitness.before_wiring,EpochEndWitness.start_success,
    startEpoch_requires_defaulted_zero EpochEndWitness.start_success⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
