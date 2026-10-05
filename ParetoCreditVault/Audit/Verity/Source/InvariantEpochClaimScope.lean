import ParetoCreditVault.Audit.Verity.Source.InvariantEpochAccountingScope

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem cdo_normal_claim_addressVersions (ctx : Contracts.ExecutableCallContext) :
    Hoare addressVersionsFrm (IdleCDOEpochVariant.claimWithdrawRequest ctx) := by
  repeat' (first
    | address_versions_callee_leaf
    | address_versions_cdo_helper
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem cdo_instant_claim_addressVersions (ctx : Contracts.ExecutableCallContext) :
    Hoare addressVersionsFrm (IdleCDOEpochVariant.claimInstantWithdrawRequest ctx) := by
  repeat' (first
    | address_versions_callee_leaf
    | address_versions_cdo_helper
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem cdo_normal_claim_preserves_epoch_scope (ctx : Contracts.ExecutableCallContext)
    {s t : ContractState} {v : Unit} (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hr := (cdo_normal_claim_addressVersions ctx _ _ _ trivial h).1
  have hp := (cdo_claimWithdrawRequest_frame _ _ ctx _ _ _ (deployment_cdoFrm hw (fun _ => True)) h).1.keep_eq _ (Or.inr rfl)
  have hs := addressVersions_preserves_scope hw hr hp
  exact ⟨hs.1,cdo_claimWithdrawRequest_preserves_RunningEndDate ctx hw hi h,hs.2⟩

theorem cdo_instant_claim_preserves_epoch_scope (ctx : Contracts.ExecutableCallContext)
    {s t : ContractState} {v : Unit} (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hr := (cdo_instant_claim_addressVersions ctx _ _ _ trivial h).1
  have hp := (cdo_claimInstantWithdrawRequest_frame _ _ ctx _ _ _ (deployment_cdoFrm hw (fun _ => True)) h).1.keep_eq _ (Or.inr rfl)
  have hs := addressVersions_preserves_scope hw hr hp
  exact ⟨hs.1,cdo_claimInstantWithdrawRequest_preserves_RunningEndDate ctx hw hi h,hs.2⟩

namespace EpochClaimScopeWitness
open Steps.Witness

theorem normal_nonvacuous : ∃ s t, DeploymentWiring s ∧ RunningEndDate s ∧ addressVersionsFrm.I s ∧
    (cdoFrm (strategyOf s) (tokenOf s) (fun _ => True)).I s ∧
    Hoare addressVersionsFrm (IdleCDOEpochVariant.claimWithdrawRequest ctx) ∧
    Hoare (cdoFrm (strategyOf s) (tokenOf s) (fun _ => True)) (IdleCDOEpochVariant.claimWithdrawRequest ctx) ∧
    IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t ∧
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have ⟨hw,hi,h,hpost⟩ := EpochClaimWitness.normal_nonvacuous
  exact ⟨EpochClaimWitness.before false,EpochClaimWitness.normalAfter,hw,hi,trivial,
    deployment_cdoFrm hw (fun _ => True),cdo_normal_claim_addressVersions ctx,
    cdo_claimWithdrawRequest_frame _ _ ctx,h,cdo_normal_claim_preserves_epoch_scope ctx hw hi h⟩

theorem instant_nonvacuous : ∃ s t, DeploymentWiring s ∧ RunningEndDate s ∧ addressVersionsFrm.I s ∧
    (cdoFrm (strategyOf s) (tokenOf s) (fun _ => True)).I s ∧
    Hoare addressVersionsFrm (IdleCDOEpochVariant.claimInstantWithdrawRequest ctx) ∧
    Hoare (cdoFrm (strategyOf s) (tokenOf s) (fun _ => True)) (IdleCDOEpochVariant.claimInstantWithdrawRequest ctx) ∧
    IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () t ∧
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have ⟨hw,hi,h,hpost⟩ := EpochClaimWitness.instant_nonvacuous
  exact ⟨EpochClaimWitness.before true,EpochClaimWitness.instantAfter,hw,hi,trivial,
    deployment_cdoFrm hw (fun _ => True),cdo_instant_claim_addressVersions ctx,
    cdo_claimInstantWithdrawRequest_frame _ _ ctx,h,cdo_instant_claim_preserves_epoch_scope ctx hw hi h⟩

end EpochClaimScopeWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
