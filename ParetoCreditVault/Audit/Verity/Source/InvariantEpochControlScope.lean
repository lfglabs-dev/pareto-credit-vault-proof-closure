import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStrategyVersions

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem controlFrame_preserves_epoch_scope {s t : ContractState} (hf : ControlFrame s t)
    (hw : DeploymentWiring s) (hi : RunningEndDate s) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s := by
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hf.addr.keys (.addr 212) trivial)
  refine ⟨deployment_of_keep hw hf.addr (hf.scalar _ (by decide +kernel)),
    RunningEndDate.transport hi (hf.scalar _ (by decide +kernel)) (hf.scalar _ (by decide +kernel)),
    hf.scalar _ (by decide +kernel),?_⟩
  unfold strategyInitializedWord
  rw [hs]
  exact hf.slots _ _

inductive EpochControlEntry where | pause | unpause | emergency | restore

def EpochControlEntry.body : EpochControlEntry → Contract Unit
  | .pause => IdleCDOEpochVariant.pause
  | .unpause => IdleCDOEpochVariant.unpause
  | .emergency => IdleCDOEpochVariant.emergencyShutdown
  | .restore => IdleCDOEpochVariant.restoreOperations

theorem epoch_control_body_frame (e : EpochControlEntry) : Hoare controlFrm e.body := by
  cases e
  · exact epoch_pause_controlFrame
  · exact epoch_unpause_controlFrame
  · exact epoch_emergencyShutdown_controlFrame
  · exact epoch_restoreOperations_controlFrame

theorem epoch_control_preserves_scope (e : EpochControlEntry) {s t : ContractState} {v : Unit}
    (hw : DeploymentWiring s) (hi : RunningEndDate s) (h : e.body s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s :=
  controlFrame_preserves_epoch_scope (epoch_control_body_frame e _ _ _ trivial h).1 hw hi

namespace EpochControlScopeWitness

def before : EpochControlEntry → ContractState
  | .pause | .emergency => Deployment.Witness.after
  | .unpause | .restore => ControlWitness.paused

theorem before_wiring (e : EpochControlEntry) : DeploymentWiring (before e) := by
  cases e
  · exact Deployment.Witness.after_wiring
  · have hf := (epoch_pause_controlFrame _ _ _ trivial ControlWitness.pause_success).1
    exact deployment_of_keep Deployment.Witness.after_wiring hf.addr (hf.scalar _ (by decide +kernel))
  · exact Deployment.Witness.after_wiring
  · have hf := (epoch_pause_controlFrame _ _ _ trivial ControlWitness.pause_success).1
    exact deployment_of_keep Deployment.Witness.after_wiring hf.addr (hf.scalar _ (by decide +kernel))

theorem before_clause (e : EpochControlEntry) : RunningEndDate (before e) := by
  apply RunningEndDate.of_stopped
  cases e <;> decide +kernel

theorem entries_nonvacuous (e : EpochControlEntry) : ∃ (s t : ContractState) (v : Unit),
    DeploymentWiring s ∧ RunningEndDate s ∧ controlFrm.I s ∧ Hoare controlFrm e.body ∧
    e.body s = .success v t ∧ DeploymentWiring t ∧ RunningEndDate t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hok : Steps.Witness.okB (e.body.run (before e)) = true := by cases e <;> decide +kernel
  obtain ⟨v,t,hr⟩ := Steps.Witness.ok_of_okB hok
  have h := run_success_iff.mp hr
  exact ⟨before e,t,v,before_wiring e,before_clause e,trivial,epoch_control_body_frame e,h,
    epoch_control_preserves_scope e (before_wiring e) (before_clause e) h⟩

end EpochControlScopeWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
