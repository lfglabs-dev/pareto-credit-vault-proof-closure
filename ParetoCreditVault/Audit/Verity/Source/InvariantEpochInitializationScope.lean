import ParetoCreditVault.Audit.Verity.Source.InvariantEpochTrancheScope

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem cdo_initialized_excludes_initialize
    (ctx : Contracts.ExecutableCallContext) (limit : Uint256) (token fund owner unused strategy : Address)
    (split : Uint256) {s t : ContractState} {v : Unit} (hi : s.readSlot 0 ≠ 0) :
    IdleCDOEpochVariant.«initialize» ctx limit token fund owner unused strategy split s ≠ .success v t := by
  intro h
  unfold IdleCDOEpochVariant.«initialize» at h
  obtain ⟨version,s1,hget,hrest⟩ := bindM_success.mp h
  obtain ⟨hver,hstate⟩ := getStorage_inv hget
  rw [hstate] at hrest
  obtain ⟨u,s2,hreq,hrest⟩ := bindM_success.mp hrest
  have hg := (require_inv hreq).1
  rw [hver] at hg
  have hz : s.readSlot 0 = 0 := by simpa only [beq_iff_eq,IdleCDOEpochVariant._initialized] using hg
  exact hi hz

theorem strategy_initialized_excludes_initialize
    (ctx : Contracts.ExecutableCallContext) (token owner manager borrower : Address)
    (name : String) (apr : Uint256) {s t : ContractState} {v : Unit} (hi : s.readSlot 0 ≠ 0) :
    IdleCreditVault.«initialize» ctx token owner manager borrower name apr s ≠ .success v t := by
  intro h
  unfold IdleCreditVault.«initialize» at h
  obtain ⟨version,s1,hget,hrest⟩ := bindM_success.mp h
  obtain ⟨hver,hstate⟩ := getStorage_inv hget
  rw [hstate] at hrest
  obtain ⟨u,s2,hreq,hrest⟩ := bindM_success.mp hrest
  have hg := (require_inv hreq).1
  rw [hver] at hg
  have hz : s.readSlot 0 = 0 := by simpa only [beq_iff_eq,IdleCreditVault._initialized] using hg
  exact hi hz

namespace EpochInitializationScopeWitness
open Initialization.Witness

theorem deployment_versions : Deployment.Witness.after.readSlot 0 = 1 ∧
    (strategyEntryState Deployment.Witness.after owner).readSlot 0 = 1 := by decide +kernel

theorem deployment_initialize_exclusions :
    Deployment.Witness.program Deployment.Witness.fresh = .success () Deployment.Witness.driverAfter ∧
    DeploymentWiring Deployment.Witness.after ∧
    Deployment.Witness.after.readSlot 0 ≠ 0 ∧
    (strategyEntryState Deployment.Witness.after owner).readSlot 0 ≠ 0 ∧
    (∀ t, IdleCDOEpochVariant.«initialize» ctx 0 underlying Deployment.Witness.fund owner
      zeroAddress strategy 100000 Deployment.Witness.after ≠ .success () t) ∧
    (∀ t, IdleCreditVault.«initialize» ctx underlying owner manager borrower "Borrower" 0
      (strategyEntryState Deployment.Witness.after owner) ≠ .success () t) := by
  have hc : Deployment.Witness.after.readSlot 0 ≠ 0 := by rw [deployment_versions.1]; decide
  have hs : (strategyEntryState Deployment.Witness.after owner).readSlot 0 ≠ 0 := by rw [deployment_versions.2]; decide
  refine ⟨?_,Deployment.Witness.after_wiring,hc,hs,?_,?_⟩
  · cases hp : Deployment.Witness.program Deployment.Witness.fresh with
    | success u q =>
      cases u
      simpa [Deployment.Witness.driverAfter,Deployment.resultState,hp] using hp
    | «revert» msg q =>
      have hok := Deployment.Witness.succeeds_true
      simp [Deployment.Witness.succeeds,hp] at hok
  · intro t
    exact cdo_initialized_excludes_initialize ctx _ _ _ _ _ _ _ hc
  · intro t
    exact strategy_initialized_excludes_initialize ctx _ _ _ _ _ _ hs

end EpochInitializationScopeWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
