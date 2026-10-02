import ParetoCreditVault.Audit.Verity.Source.InvariantFinalizePhase
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
theorem internal_stop_recovery_frame (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) (apr interest loss : Uint256) :
    Hoare (recoveryFrm strat tok aa) (IdleCDOEpochVariant._stopEpoch ctx apr interest loss) := by
  repeat' (first
    | recovery_scope_write_leaf
    | recovery_scope_token_leaf
    | recovery_scope_callee_leaf
    | address_versions_cdo_helper
    | exact recovery_view
    | exact recovery_calls
    | exact recovery_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | recovery_scope_structural
    | apply_assumption
    | hoare_step)


theorem duration_recovery_frame (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) (apr interest duration loss : Uint256) :
    Hoare (recoveryFrm strat tok aa) (IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss) := by
  repeat' (first
    | recovery_scope_write_leaf
    | recovery_scope_token_leaf
    | recovery_scope_callee_leaf
    | address_versions_cdo_helper
    | exact recovery_view
    | exact recovery_calls
    | exact recovery_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | recovery_scope_structural
    | apply_assumption
    | hoare_step)


theorem recovery_get (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (recoveryFrm strat tok aa) (IdleCDOEpochVariant.getFundsFromBorrower ctx amount) := by
  repeat' (first
    | recovery_scope_write_leaf
    | recovery_scope_token_leaf
    | recovery_scope_callee_leaf
    | address_versions_cdo_helper
    | exact recovery_view
    | exact recovery_calls
    | exact recovery_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | recovery_scope_structural
    | apply_assumption
    | hoare_step)



theorem full_stopEpoch_unfinalized (ctx : Contracts.ExecutableCallContext)
    (apr interest loss : Uint256) {s t : ContractState} (hw : DeploymentWiring s) (hi : DefaultPhase s)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t) :
    ¬ recoveryFinalized t := by
  have hrun := (stopEpoch_entry_success ctx apr interest loss s t hw.programmable_zero h).1
  have hd : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
    by_contra hn
    exact hrun (hi.defaulted_stopped hn)
  have hn : ¬ recoveryFinalized s := fun hf => hi.finalized_defaulted hf hd
  have hr := (internal_stop_recovery_frame (strategyOf s) (tokenOf s) (aaOf s) ctx apr interest loss
    s () t (deployment_stopInv hw) h).1
  have hs : strategyOf t = strategyOf s := by
    unfold strategyOf
    exact congrArg wordToAddress (hr.1.1.addr.keys (.addr strategySlot) trivial)
  simpa only [recoveryFinalized,hs,hr.2] using hn

namespace StopRecoveryWitness
open Steps.Witness Steps.StopWitness Steps.StopFundedWitness

theorem hop_nonvacuous : ∃ s t v,
    (recoveryFrm stratAddr tokAddr aaAddr).I s ∧
    Hoare addressVersionsFrm (Tokens.ERC20.transferFrom borrowerAddr cdoAddr 1) ∧
    Hoare wordScopeFrm (Tokens.ERC20.transferFrom borrowerAddr cdoAddr 1) ∧
    Hoare recoveryWordsFrm (Tokens.ERC20.transferFrom borrowerAddr cdoAddr 1) ∧
    Contract.hopCall tokAddr (Tokens.ERC20.transferFrom borrowerAddr cdoAddr 1) s = .success v t ∧
    (recoveryFrm stratAddr tokAddr aaAddr).I t := by
  obtain ⟨s,t,v,hi,ha,hw,_,_,h,_⟩ := LossStopScopeWitness.hop_nonvacuous true true
  have hd := token_transferFrom_recoveryWords borrowerAddr cdoAddr 1
  exact ⟨s,t,v,hi.scope,ha,hw,hd,h,(recovery_hop tokAddr ha hw hd _ _ _ hi.scope h).2⟩

theorem self_nonvacuous : ∃ s t,
    (recoveryFrm stratAddr tokAddr aaAddr).I s ∧
    Hoare (recoveryFrm stratAddr tokAddr aaAddr) (IdleCDOEpochVariant.getFundsFromBorrower Steps.StopFundedWitness.ctx 1) ∧
    Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower Steps.StopFundedWitness.ctx 1) s = .success () t ∧
    (recoveryFrm stratAddr tokAddr aaAddr).I t := by
  obtain ⟨s,t,hi,_,h,_⟩ := LossStopScopeWitness.self_nonvacuous true true
  have hb := recovery_get stratAddr tokAddr aaAddr Steps.StopFundedWitness.ctx 1
  exact ⟨s,t,hi.scope,hb,h,(recovery_selfCall hb _ _ _ hi.scope h).2⟩

theorem public_nonvacuous : ∃ s t u,
    DeploymentWiring s ∧ DefaultPhase s ∧
    (recoveryFrm (strategyOf s) (tokenOf s) (aaOf s)).I s ∧
    Hoare (recoveryFrm (strategyOf s) (tokenOf s) (aaOf s)) (IdleCDOEpochVariant._stopEpoch Steps.StopFundedWitness.ctx 0 0 0) ∧
    Hoare (recoveryFrm (strategyOf s) (tokenOf s) (aaOf s)) (IdleCDOEpochVariant.stopEpochWithDuration Steps.StopFundedWitness.ctx 0 0 1 0) ∧
    IdleCDOEpochVariant._stopEpoch Steps.StopFundedWitness.ctx 0 0 0 s = .success () t ∧
    IdleCDOEpochVariant.stopEpochWithDuration Steps.StopFundedWitness.ctx 0 0 1 0 s = .success () u ∧
    ¬ recoveryFinalized t := by
  have hw := LossStopFullWitness.wiring
  have hf : ¬ recoveryFinalized LossStopFullWitness.before := by unfold recoveryFinalized; decide +kernel
  have hd : LossStopFullWitness.before.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
  have hi : DefaultPhase LossStopFullWitness.before :=
    ⟨fun h => False.elim (hf h),fun h => False.elim (hf h),
      fun h => False.elim (h hd),fun h _ => False.elim (h hd)⟩
  exact ⟨LossStopFullWitness.before,LossStopFullWitness.runFinishState,LossStopFullWitness.durationAfter,
    hw,hi,deployment_stopInv hw,internal_stop_recovery_frame _ _ _ _ _ _ _,duration_recovery_frame _ _ _ _ _ _ _ _,
    LossStopFullWitness.before_normal_run,LossStopFullWitness.duration_success,
    full_stopEpoch_unfinalized Steps.StopFundedWitness.ctx 0 0 0 hw hi LossStopFullWitness.before_normal_run⟩

end StopRecoveryWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
