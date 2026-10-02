import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStartDefaultStopped
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochCdoRescueScope

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem strategy_financial_preserves_DefaultStopped (e : StrategyEpochEntry) (caller : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s) (hi : DefaultStopped s)
    (h : e.body (strategyEntryState s caller) = .success v q) :
    DefaultStopped (s.exitHop q s.thisAddress (strategyOf s)) :=
  hi.transport (strategy_entry_epoch_words caller (strategy_epoch_body_frame e _) hw h _) (strategy_entry_epoch_words caller (strategy_epoch_body_frame e _) hw h _)

theorem strategy_scalar_preserves_DefaultStopped (e : StrategyScalarEntry) (caller : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s) (hi : DefaultStopped s)
    (h : e.body (strategyEntryState s caller) = .success v q) :
    DefaultStopped (s.exitHop q s.thisAddress (strategyOf s)) :=
  hi.transport (strategy_entry_epoch_words caller (strategy_scalar_body_frame e _) hw h _) (strategy_entry_epoch_words caller (strategy_scalar_body_frame e _) hw h _)

theorem strategy_request_preserves_DefaultStopped (e : StrategyRequestEntry) (caller : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s) (hi : DefaultStopped s)
    (h : e.body (strategyEntryState s caller) = .success v q) :
    DefaultStopped (s.exitHop q s.thisAddress (strategyOf s)) :=
  hi.transport (strategy_entry_epoch_words caller (strategy_request_body_frame e _) hw h _) (strategy_entry_epoch_words caller (strategy_request_body_frame e _) hw h _)

theorem tranche_preserves_DefaultStopped (e : TrancheEpochEntry) (caller tr : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s) (hi : DefaultStopped s)
    (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : e.body (trancheEntryState s tr caller) = .success v q) :
    DefaultStopped (s.exitHop q s.thisAddress tr) :=
  hi.transport (tranche_epoch_words e caller tr hw htr h _) (tranche_epoch_words e caller tr hw htr h _)

theorem control_preserves_DefaultStopped (e : EpochControlEntry) {s t : ContractState} {v : Unit}
    (hi : DefaultStopped s) (h : e.body s = .success v t) : DefaultStopped t := by
  have hr := (epoch_control_body_frame e _ _ _ trivial h).1
  exact hi.transport (hr.scalar _ (by decide)) (hr.scalar _ (by decide))

theorem cdoFrame_preserves_DefaultStopped {strat tok : Address} {keep : Nat → Prop}
    {α : Type} {body : Contract α} {s t : ContractState} {v : α}
    (hf : Hoare (cdoFrm strat tok keep) body)
    (hd : keep IdleCDOEpochVariant.defaulted.slot) (hr : keep IdleCDOEpochVariant.isEpochRunning.slot)
    (hw : CdoInv strat tok s) (hi : DefaultStopped s) (h : body s = .success v t) : DefaultStopped t := by
  have hp := (hf _ _ _ hw h).1
  exact hi.transport (hp.keep_eq _ (Or.inl hd)) (hp.keep_eq _ (Or.inl hr))

theorem normalClaim_preserves_DefaultStopped (ctx : Contracts.ExecutableCallContext) {s t : ContractState}
    {v : Unit} (hw : DeploymentWiring s) (hi : DefaultStopped s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : DefaultStopped t :=
  cdoFrame_preserves_DefaultStopped (cdo_claimWithdrawRequest_frame _ _ ctx) trivial trivial
    (deployment_cdoFrm hw (fun _ => True)) hi h

theorem instantClaim_preserves_DefaultStopped (ctx : Contracts.ExecutableCallContext) {s t : ContractState}
    {v : Unit} (hw : DeploymentWiring s) (hi : DefaultStopped s)
    (h : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) : DefaultStopped t :=
  cdoFrame_preserves_DefaultStopped (cdo_claimInstantWithdrawRequest_frame _ _ ctx) trivial trivial
    (deployment_cdoFrm hw (fun _ => True)) hi h

namespace DefaultStoppedEntriesWitness
open Steps.Witness

theorem strategy_financial_nonvacuous : ∀ e ∈ EpochStrategyWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (caller : Address),
    DeploymentWiring s ∧ DefaultStopped s ∧ (stratFrm s.thisAddress).I (strategyEntryState s caller) ∧
    Hoare (stratFrm s.thisAddress) e.body ∧ e.body (strategyEntryState s caller) = .success v q ∧
    DefaultStopped (s.exitHop q s.thisAddress (strategyOf s)) := by
  have hok : EpochStrategyWitness.entries.all (fun e => okB (e.body.run (strategyEntryState (EpochStrategyWitness.before) (cdo)))) = true := by decide +kernel
  intro e he
  obtain ⟨v,q,hr⟩ := ok_of_okB (List.all_eq_true.mp hok e he)
  have h := run_success_iff.mp hr
  have hw := EpochEndWitness.before_wiring
  have hi : DefaultStopped (EpochStrategyWitness.before) := by
    exact DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)
  exact ⟨EpochStrategyWitness.before,q,v,cdo,hw,hi,strategy_entry_scope _ hw,strategy_epoch_body_frame e _,h,
    strategy_financial_preserves_DefaultStopped e _ hw hi h⟩

theorem strategy_scalar_nonvacuous : ∀ e ∈ EpochStrategyScalarWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (caller : Address),
    DeploymentWiring s ∧ DefaultStopped s ∧ (stratFrm s.thisAddress).I (strategyEntryState s caller) ∧
    Hoare (stratFrm s.thisAddress) e.body ∧ e.body (strategyEntryState s caller) = .success v q ∧
    DefaultStopped (s.exitHop q s.thisAddress (strategyOf s)) := by
  have hok : EpochStrategyScalarWitness.entries.all (fun e => okB (e.body.run (strategyEntryState (EpochStrategyScalarWitness.before) (EpochStrategyScalarWitness.caller e)))) = true := by decide +kernel
  intro e he
  obtain ⟨v,q,hr⟩ := ok_of_okB (List.all_eq_true.mp hok e he)
  have h := run_success_iff.mp hr
  have hw := EpochStrategyScalarWitness.before_wiring
  have hi : DefaultStopped (EpochStrategyScalarWitness.before) := by
    exact DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)
  exact ⟨EpochStrategyScalarWitness.before,q,v,EpochStrategyScalarWitness.caller e,hw,hi,strategy_entry_scope _ hw,strategy_scalar_body_frame e _,h,
    strategy_scalar_preserves_DefaultStopped e _ hw hi h⟩

theorem strategy_request_nonvacuous : ∀ e ∈ EpochStrategyRequestWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (caller : Address),
    DeploymentWiring s ∧ DefaultStopped s ∧ (stratFrm s.thisAddress).I (strategyEntryState s caller) ∧
    Hoare (stratFrm s.thisAddress) e.body ∧ e.body (strategyEntryState s caller) = .success v q ∧
    DefaultStopped (s.exitHop q s.thisAddress (strategyOf s)) := by
  have hok : EpochStrategyRequestWitness.entries.all (fun e => okB (e.body.run (strategyEntryState (EpochStrategyRequestWitness.before e) (cdo)))) = true := by decide +kernel
  intro e he
  obtain ⟨v,q,hr⟩ := ok_of_okB (List.all_eq_true.mp hok e he)
  have h := run_success_iff.mp hr
  have hw := EpochStrategyRequestWitness.before_wiring e
  have hi : DefaultStopped (EpochStrategyRequestWitness.before e) := by
    cases e <;> dsimp only [EpochStrategyRequestWitness.before]
    · exact fun h => False.elim (h (by decide +kernel))
    · exact fun h => False.elim (h (by decide +kernel))
    · exact DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)
    · exact DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)
    · exact EpochStopWitness.finalizing_DefaultPhase.defaultStopped
  exact ⟨EpochStrategyRequestWitness.before e,q,v,cdo,hw,hi,strategy_entry_scope _ hw,strategy_request_body_frame e _,h,
    strategy_request_preserves_DefaultStopped e _ hw hi h⟩

theorem tranche_nonvacuous (isBB : Bool) : ∀ e ∈ EpochTrancheWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (caller tr : Address),
    DeploymentWiring s ∧ DefaultStopped s ∧ (tr = aaOf s ∨ tr = bbOf s) ∧
    Hoare plainFrm e.body ∧ e.body (trancheEntryState s tr caller) = .success v q ∧
    DefaultStopped (s.exitHop q s.thisAddress tr) := by
  have hok : EpochTrancheWitness.entries.all (fun e => okB (e.body.run
    (trancheEntryState EpochTrancheWitness.before (EpochTrancheWitness.tranche isBB) (EpochTrancheWitness.caller e)))) = true := by cases isBB <;> decide +kernel
  intro e he
  obtain ⟨v,q,hr⟩ := ok_of_okB (List.all_eq_true.mp hok e he)
  have h := run_success_iff.mp hr
  have hw := EpochTrancheWitness.before_wiring
  have hi : DefaultStopped EpochTrancheWitness.before := DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)
  have ht := EpochTrancheWitness.tranche_choice isBB
  exact ⟨EpochTrancheWitness.before,q,v,EpochTrancheWitness.caller e,EpochTrancheWitness.tranche isBB,
    hw,hi,ht,tranche_epoch_body_frame e,h,tranche_preserves_DefaultStopped e _ _ hw hi ht h⟩

theorem control_nonvacuous (e : EpochControlEntry) : ∃ s t v,
    DefaultStopped s ∧ controlFrm.I s ∧ Hoare controlFrm e.body ∧ e.body s = .success v t ∧ DefaultStopped t := by
  let s := EpochControlScopeWitness.before e
  have hi : DefaultStopped s := by cases e <;> exact DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)
  have hok : okB (e.body.run s) = true := by cases e <;> decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  have h := run_success_iff.mp hr
  exact ⟨s,t,v,hi,trivial,epoch_control_body_frame e,h,control_preserves_DefaultStopped e hi h⟩

theorem claims_nonvacuous : ∃ s n i,
    DeploymentWiring s ∧ DefaultStopped s ∧ (cdoFrm (strategyOf s) (tokenOf s) (fun _ => True)).I s ∧
    Hoare (cdoFrm (strategyOf s) (tokenOf s) (fun _ => True)) (IdleCDOEpochVariant.claimWithdrawRequest ctx) ∧
    Hoare (cdoFrm (strategyOf s) (tokenOf s) (fun _ => True)) (IdleCDOEpochVariant.claimInstantWithdrawRequest ctx) ∧
    IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () n ∧
    IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () i ∧ DefaultStopped n ∧ DefaultStopped i := by
  let s := EpochClaimWitness.before false
  have hw := EpochClaimWitness.before_wiring false
  have hi : DefaultStopped s := DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)
  have hn := EpochClaimWitness.normal_success
  have hok : okB ((IdleCDOEpochVariant.claimInstantWithdrawRequest ctx).run s) = true := by decide +kernel
  obtain ⟨v,i,hr⟩ := ok_of_okB hok
  cases v
  have h := run_success_iff.mp hr
  exact ⟨s,EpochClaimWitness.normalAfter,i,hw,hi,deployment_cdoFrm hw (fun _ => True),
    cdo_claimWithdrawRequest_frame _ _ _,cdo_claimInstantWithdrawRequest_frame _ _ _,hn,h,
    normalClaim_preserves_DefaultStopped ctx hw hi hn,instantClaim_preserves_DefaultStopped ctx hw hi h⟩

end DefaultStoppedEntriesWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
