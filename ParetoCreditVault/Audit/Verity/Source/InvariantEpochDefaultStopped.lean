import ParetoCreditVault.Audit.Verity.Source.InvariantEpochLifecycleScope

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Necessary auxiliary for the running/end-date source trace. It does not
replace the stronger DefaultPhase or closure candidate. -/
def DefaultStopped (s : ContractState) : Prop :=
  s.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 → EpochStopped s

theorem DefaultStopped.of_stopped {s : ContractState} (h : EpochStopped s) : DefaultStopped s := fun _ => h

theorem DefaultStopped.transport {s t : ContractState} (hi : DefaultStopped s)
    (hd : t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot)
    (hr : t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = s.readSlot IdleCDOEpochVariant.isEpochRunning.slot) :
    DefaultStopped t := by
  intro h
  change t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0
  rw [hr]
  exact hi (by simpa only [hd] using h)

theorem DefaultPhase.defaultStopped {s : ContractState} (hi : DefaultPhase s) : DefaultStopped s := hi.defaulted_stopped

theorem stopEpoch_establishes_DefaultStopped (ctx : Contracts.ExecutableCallContext)
    (apr interest : Uint256) {s t : ContractState} (hw : DeploymentWiring s)
    (h : IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success () t) : DefaultStopped t := by
  exact DefaultStopped.of_stopped (full_stopEpoch_stopped ctx apr interest 0 (deployment_stopInv hw)
    (by simpa only [IdleCDOEpochVariant.stopEpoch] using h))

theorem stopEpochWithDuration_stopped (ctx : Contracts.ExecutableCallContext)
    (apr interest duration loss : Uint256) {s t : ContractState} (hw : DeploymentWiring s)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) : EpochStopped t := by
  let hi := deployment_stopInv hw
  obtain ⟨u,hu,halt | hupdate⟩ := stopEpoch_duration_success ctx apr interest duration loss s t h
  all_goals have hstopped := full_stopEpoch_stopped ctx apr interest loss hi hu
  all_goals have hui := (stopS0_frame ctx apr interest loss s () u hi
    (by simpa only [← stopEpoch_segments] using hu)).2
  · obtain ⟨-,rfl⟩ := halt
    exact hstopped
  · obtain ⟨-,rd,hscaled⟩ := hupdate
    have hzero := stop_withCallsRd (strat := strategyOf s) (tok := tokenOf s) (aa := aaOf s) (keep := runningKeep)
      u u.calls rd hui
    have hfirst := stop_writeSlot (strat := strategyOf s) (tok := tokenOf s) (aa := aaOf s) (keep := runningKeep)
      IdleCDOEpochVariant.epochDuration.slot duration (by unfold runningKeep; decide) (by decide)
      {u with returndata := rd} hzero.2
    have hsecond := stop_writeSlot (strat := strategyOf s) (tok := tokenOf s) (aa := aaOf s) (keep := runningKeep)
      IdleCDOEpochVariant.bufferPeriod.slot (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot)
      (by unfold runningKeep; decide) (by decide)
      ({u with returndata := rd}.writeSlot IdleCDOEpochVariant.epochDuration.slot duration) hfirst.2
    have hr := (stop_of_cdo (aa := aaOf s)
      (stopEpoch_setScaledApr_frame ctx (strategyOf s) (tokenOf s) runningKeep apr) _ () t hsecond.2 hscaled).1
    change t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0
    rw [hr.keep_eq _ (Or.inl rfl)]
    simpa [EpochStopped, ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
      IdleCDOEpochVariant.bufferPeriod, IdleCDOEpochVariant.epochDuration,
      IdleCDOEpochVariant.isEpochRunning] using hstopped

theorem stopEpochWithDuration_establishes_DefaultStopped (ctx : Contracts.ExecutableCallContext)
    (apr interest duration loss : Uint256) {s t : ContractState} (hw : DeploymentWiring s)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) : DefaultStopped t :=
  DefaultStopped.of_stopped (stopEpochWithDuration_stopped ctx apr interest duration loss hw h)

theorem handleBorrowerDefault_establishes_DefaultStopped {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {s t : ContractState}
    (h : IdleCDOEpochVariant._handleBorrowerDefault ctx amount s = .success () t) : DefaultStopped t :=
  DefaultStopped.of_stopped (handleBorrowerDefault_stopped h)

theorem finalizeDefault_preserves_DefaultStopped {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {source : Address} {s t : ContractState} {v : Unit}
    (hw : DeploymentWiring s) (hi : DefaultStopped s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success v t) : DefaultStopped t := by
  have hr := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s v t (deployment_cdoFrm hw FinalizeCdoKeep) h).1
  exact hi.transport (hr.keep_eq _ (Or.inl (by unfold FinalizeCdoKeep; decide)))
    (hr.keep_eq _ (Or.inl (by unfold FinalizeCdoKeep; decide)))

theorem finalizeDefault_preserves_epoch_aux {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {source : Address} {s t : ContractState} {v : Unit}
    (hw : DeploymentWiring s) (hi : DefaultStopped s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hs := lifecycleScope_preserves_wiring_versions (cdo_finalize_lifecycleScope _ _ _ ctx amount source) hw h
  have hr := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s v t (deployment_cdoFrm hw FinalizeCdoKeep) h).1
  have hz : EpochStopped t := by
    change t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0
    rw [hr.keep_eq _ (Or.inl (by unfold FinalizeCdoKeep; decide))]
    exact hi (finalizeDefault_requires_default hw href h)
  exact ⟨hs.1,RunningEndDate.of_stopped hz,finalizeDefault_preserves_DefaultStopped hw hi h,hs.2⟩

namespace DefaultStoppedWitness
open Steps.Witness

theorem stops_nonvacuous : ∃ s t d,
    DeploymentWiring s ∧ DefaultStopped s ∧
    IdleCDOEpochVariant.stopEpoch ctx 0 0 s = .success () t ∧
    IdleCDOEpochVariant.stopEpochWithDuration ctx 0 0 1 0 s = .success () d ∧
    DefaultStopped t ∧ EpochStopped d ∧ DefaultStopped d := by
  have hi : DefaultStopped FullStopWitness.wiredBefore := by intro h; exact False.elim (h (by decide +kernel))
  exact ⟨FullStopWitness.wiredBefore,FullStopWitness.wiredAfter,FullStopWitness.wiredDurationAfter,
    FullStopWitness.wired_before,hi,FullStopWitness.wired_success,FullStopWitness.wired_duration_success,
    stopEpoch_establishes_DefaultStopped ctx 0 0 FullStopWitness.wired_before FullStopWitness.wired_success,
    stopEpochWithDuration_stopped ctx 0 0 1 0 FullStopWitness.wired_before FullStopWitness.wired_duration_success,
    stopEpochWithDuration_establishes_DefaultStopped ctx 0 0 1 0 FullStopWitness.wired_before FullStopWitness.wired_duration_success⟩

theorem handler_nonvacuous : ∃ s t,
    IdleCDOEpochVariant._handleBorrowerDefault ctx 10 s = .success () t ∧
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 ∧ DefaultStopped t := by
  obtain ⟨s,t,h,hr,hd,hz⟩ := EpochStopWitness.handler_nonvacuous
  exact ⟨s,t,h,hr,hd,handleBorrowerDefault_establishes_DefaultStopped h⟩

theorem finalize_nonvacuous : ∃ s t,
    DeploymentWiring s ∧ DefaultPhase s ∧ DefaultStopped s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    (lifecycleScopeFrm (strategyOf s) (tokenOf s) (aaOf s)).I s ∧
    Hoare (lifecycleScopeFrm (strategyOf s) (tokenOf s) (aaOf s)) (IdleCDOEpochVariant.finalizeDefault ctx 1000000 user) ∧
    (cdoFrm (strategyOf s) (tokenOf s) FinalizeCdoKeep).I s ∧
    Hoare (cdoFrm (strategyOf s) (tokenOf s) FinalizeCdoKeep) (IdleCDOEpochVariant.finalizeDefault ctx 1000000 user) ∧
    s.readSlot IdleCDOEpochVariant.defaulted.slot = 1 ∧ ¬ recoveryFinalized s ∧
    IdleCDOEpochVariant.finalizeDefault ctx 1000000 user s = .success () t ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = 1 ∧ recoveryFinalized t ∧
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hw := EpochStopWitness.finalizing_wiring
  have hi := EpochStopWitness.finalizing_DefaultPhase.defaultStopped
  have href : RefinesPareto ctx EpochStopWitness.finalizing.thisAddress
      (strategyOf EpochStopWitness.finalizing) (tokenOf EpochStopWitness.finalizing) := by
    exact pareto_refines _ _ _
  exact ⟨EpochStopWitness.finalizing,EpochStopWitness.finalized,hw,EpochStopWitness.finalizing_DefaultPhase,hi,href,deployment_lifecycleScope hw,
    cdo_finalize_lifecycleScope _ _ _ _ _ _,deployment_cdoFrm hw FinalizeCdoKeep,finalizeDefault_frame _ _ _ _ _,
    by decide +kernel,by unfold recoveryFinalized; decide +kernel,EpochStopWitness.finalize_success,
    by decide +kernel,by unfold recoveryFinalized; decide +kernel,
    finalizeDefault_preserves_epoch_aux hw hi href EpochStopWitness.finalize_success⟩


theorem transport_nonvacuous : ∃ s t, DefaultStopped s ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot ∧
    t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ∧
    DefaultStopped t := by
  have hi := EpochStopWitness.finalizing_DefaultPhase.defaultStopped
  have hr := (finalizeDefault_frame (strategyOf EpochStopWitness.finalizing) (tokenOf EpochStopWitness.finalizing)
    ctx 1000000 user _ () _ (deployment_cdoFrm EpochStopWitness.finalizing_wiring FinalizeCdoKeep)
    EpochStopWitness.finalize_success).1
  have hd := hr.keep_eq IdleCDOEpochVariant.defaulted.slot (Or.inl (by unfold FinalizeCdoKeep; decide))
  have hz := hr.keep_eq IdleCDOEpochVariant.isEpochRunning.slot (Or.inl (by unfold FinalizeCdoKeep; decide))
  exact ⟨EpochStopWitness.finalizing,EpochStopWitness.finalized,hi,hd,hz,hi.transport hd hz⟩

end DefaultStoppedWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
