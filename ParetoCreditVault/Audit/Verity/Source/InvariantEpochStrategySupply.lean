import ParetoCreditVault.Audit.Verity.Source.InvariantEpochCdoAuxiliary

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem strategy_totalSupply_frame : Hoare rescueScopeFrm IdleCreditVault.totalSupply := by
  unfold IdleCreditVault.totalSupply
  hoare_step

theorem strategy_totalSupply_preserves_epoch_scope (caller : Address) {s q : ContractState} {v : Uint256}
    (hw : DeploymentWiring s) (hi : RunningEndDate s) (hd : DefaultStopped s)
    (h : IdleCreditVault.totalSupply (strategyEntryState s caller) = .success v q) :
    let t := s.exitHop q s.thisAddress (strategyOf s)
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hr := (strategy_totalSupply_frame _ _ _ trivial h).1
  have hs := rescueScope_exitHop (strategyOf s) caller hw.cdo.ne_strat hr
  have hp := addressVersions_preserves_scope hw hs.1 (hs.2.own pbSlot)
  exact ⟨hp.1,hi.transport (hs.2.own _) (hs.2.own _),hd.transport (hs.2.own _) (hs.2.own _),hp.2⟩


theorem strategy_totalSupply_nonvacuous : ∃ s q v,
    DeploymentWiring s ∧ RunningEndDate s ∧ DefaultStopped s ∧
    rescueScopeFrm.I (strategyEntryState s Steps.Witness.user) ∧ Hoare rescueScopeFrm IdleCreditVault.totalSupply ∧
    IdleCreditVault.totalSupply (strategyEntryState s Steps.Witness.user) = .success v q ∧
    rescueScopeFrm.R (strategyEntryState s Steps.Witness.user) q ∧
    let t := s.exitHop q s.thisAddress (strategyOf s)
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  let s := EpochEndWitness.before
  have hw := EpochEndWitness.before_wiring
  have hi : RunningEndDate s := RunningEndDate.of_stopped (by decide +kernel)
  have hd : DefaultStopped s := DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)
  have hok : Steps.Witness.okB (IdleCreditVault.totalSupply.run (strategyEntryState s Steps.Witness.user)) = true := by decide +kernel
  obtain ⟨v,q,hr⟩ := Steps.Witness.ok_of_okB hok
  have h := run_success_iff.mp hr
  exact ⟨s,q,v,hw,hi,hd,trivial,strategy_totalSupply_frame,h,
    (strategy_totalSupply_frame _ _ _ trivial h).1,strategy_totalSupply_preserves_epoch_scope _ hw hi hd h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
