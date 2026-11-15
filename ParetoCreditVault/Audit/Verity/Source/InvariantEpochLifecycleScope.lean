import ParetoCreditVault.Audit.Verity.Source.InvariantEpochScopeWords
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochClaimScope

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def lifecycleScopeFrm (strat tok aa : Address) : Frm where
  R := fun s t => AddressVersions s t ∧ WordScope s t
  I := StopInv strat tok aa
  refl := fun s => ⟨addressVersionsFrm.refl s,wordScopeFrm.refl s⟩
  trans := fun h1 h2 => ⟨addressVersionsFrm.trans h1.1 h2.1,wordScopeFrm.trans h1.2 h2.2⟩

theorem lifecycleScope_step {strat tok aa : Address} {s t : ContractState}
    (hi : (lifecycleScopeFrm strat tok aa).I s)
    (hr : (lifecycleScopeFrm strat tok aa).R s t) :
    (lifecycleScopeFrm strat tok aa).R s t ∧ (lifecycleScopeFrm strat tok aa).I t := by
  have hc : CdoRel strat (fun n => n = 0) s t :=
    ⟨hr.2.own,fun n => congrArg wordToAddress (hr.1.addr.keys (.addr n) trivial),hr.1.addr.this_eq,
      congrArg wordToAddress (hr.1.addr.keys (.scoped strat.toNat (.addr IdleCreditVault.token.slot)) (natne hi.base.this_ne_strat.symm)),
      congrArg wordToAddress (hr.1.addr.keys (.scoped strat.toNat (.addr IdleCreditVault.underlyingToken.slot)) (natne hi.base.this_ne_strat.symm))⟩
  exact ⟨hr,stopInv_of_rel hi hc⟩

theorem lifecycleScope_lift {strat tok aa : Address} {α : Type} {body : Contract α}
    (ha : Hoare addressVersionsFrm body) (hw : Hoare wordScopeFrm body) :
    Hoare (lifecycleScopeFrm strat tok aa) body := by
  intro s v t hi h
  exact lifecycleScope_step hi ⟨(ha _ _ _ trivial h).1,(hw _ _ _ trivial h).1⟩

theorem lifecycleScope_write {strat tok aa : Address} (n : Nat) (v : Uint256) (hn : ¬ ScopeWord n) :
    ∀ s, (lifecycleScopeFrm strat tok aa).I s →
    (lifecycleScopeFrm strat tok aa).R s (s.writeSlot n v) ∧ (lifecycleScopeFrm strat tok aa).I (s.writeSlot n v) := by
  intro s hi
  exact lifecycleScope_step hi ⟨(addressVersions_write n v (fun h => hn (Or.inl h)) s trivial).1,
    (wordScope_write n v hn s trivial).1⟩

theorem lifecycleScope_view {strat tok aa : Address} : ∀ s t, (lifecycleScopeFrm strat tok aa).I s →
    (lifecycleScopeFrm strat tok aa).R s (viewRet s t) ∧ (lifecycleScopeFrm strat tok aa).I (viewRet s t) :=
  fun s t hi => lifecycleScope_step hi ⟨(addressVersions_view s t trivial).1,(wordScope_view s t trivial).1⟩

theorem lifecycleScope_calls {strat tok aa : Address} : ∀ s c rd, (lifecycleScopeFrm strat tok aa).I s →
    (lifecycleScopeFrm strat tok aa).R s (withCallsRd s c rd) ∧ (lifecycleScopeFrm strat tok aa).I (withCallsRd s c rd) :=
  fun s c rd hi => lifecycleScope_step hi ⟨(addressVersions_calls s c rd trivial).1,(wordScope_calls s c rd trivial).1⟩

theorem lifecycleScope_event {strat tok aa : Address} : ∀ s e, (lifecycleScopeFrm strat tok aa).I s →
    (lifecycleScopeFrm strat tok aa).R s (withEvent s e) ∧ (lifecycleScopeFrm strat tok aa).I (withEvent s e) :=
  fun s e hi => lifecycleScope_step hi ⟨(addressVersions_event s e trivial).1,(wordScope_event s e trivial).1⟩

theorem lifecycleScope_hop {strat tok aa : Address} {α : Type} {body : Contract α} (a : Address)
    (ha : Hoare addressVersionsFrm body) (hw : Hoare wordScopeFrm body) :
    Hoare (lifecycleScopeFrm strat tok aa) (Contract.hopCall a body) :=
  lifecycleScope_lift (addressVersions_hop a ha) (wordScope_hop a hw)

theorem lifecycleScope_prepareResolved {strat tok aa : Address} (a : Address)
    (ctx : Contracts.ExecutableCallContext) (i : Uint256) :
    Hoare (lifecycleScopeFrm strat tok aa)
      (Contract.hopCall a (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i false)) := by
  have ha : Hoare addressVersionsFrm (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i false) := by
    intro s v t hi h
    exact strategy_financial_addressVersions (.prepare ctx i) s v t hi
      (by simp only [StrategyEpochEntry.body, IdleCreditVault.prepareStopEpochWithApr0, Verity.bind, Bind.bind, Pure.pure, Verity.pure, h, Prod.mk.eta]; rfl)
  have hw : Hoare wordScopeFrm (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i false) := by
    intro s v t hi h
    exact strategy_financial_wordScope (.prepare ctx i) s v t hi
      (by simp only [StrategyEpochEntry.body, IdleCreditVault.prepareStopEpochWithApr0, Verity.bind, Bind.bind, Pure.pure, Verity.pure, h, Prod.mk.eta]; rfl)
  exact lifecycleScope_hop a ha hw

theorem lifecycleScope_bind_pb0 {strat tok aa : Address} {β : Type} {k : Uint256 → Contract β}
    (hk : Hoare (lifecycleScopeFrm strat tok aa) (k 0)) :
    Hoare (lifecycleScopeFrm strat tok aa) (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>= k) := by
  intro s v t hi h
  obtain ⟨a,s1,h1,h2⟩ := bindM_success.mp h
  obtain ⟨rfl,e⟩ := getStorage_inv h1
  subst s1
  rw [show s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 from hi.base.pb0] at h2
  exact hk _ _ _ hi h2

theorem lifecycleScope_selfCall {strat tok aa : Address} {α : Type} {body : Contract α}
    (hb : Hoare (lifecycleScopeFrm strat tok aa) body) :
    Hoare (lifecycleScopeFrm strat tok aa) (Contract.selfCall body) := by
  intro s v t hi h
  obtain ⟨q,hq,rfl⟩ := selfCall_success.mp h
  have hr := (hb {s with sender := s.thisAddress, msgValue := 0, returndata := []} v q ⟨⟨hi.base.strat_eq,hi.base.tok_eq,hi.base.this_ne_strat,hi.base.this_ne_tok,hi.base.tok_ne_strat,hi.base.wired,hi.base.pb0⟩,hi.aa_eq,hi.this_ne_aa,hi.aa_ne_strat⟩ hq).1
  exact lifecycleScope_step hi ⟨⟨⟨rfl,rfl,hr.1.addr.keys⟩,hr.1.own,hr.1.foreign⟩,
    ⟨rfl,hr.2.own,hr.2.foreign⟩⟩

elab "lifecycle_scope_callee_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let body := c.getAppArgs.back!.consumeMData
  let head := body.getAppFn
  if head.isConstOf ``IdleCreditVault.sendInterestAndDeposits then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_financial_addressVersions (.send _ _)) (strategy_financial_wordScope (.send _ _))))
  else if head.isConstOf ``IdleCreditVault.collectInstantWithdrawFunds then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_financial_addressVersions (.instant _ _)) (strategy_financial_wordScope (.instant _ _))))
  else if head.isConstOf ``IdleCreditVault.collectWithdrawFunds then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_financial_addressVersions (.collect _ _)) (strategy_financial_wordScope (.collect _ _))))
  else if head.isConstOf ``IdleCreditVault.reserveDefaultRecovery then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_financial_addressVersions (.reserve _)) (strategy_financial_wordScope (.reserve _))))
  else if head.isConstOf ``IdleCreditVault.mintStrategyTokens then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_financial_addressVersions (.mint _)) (strategy_financial_wordScope (.mint _))))
  else if head.isConstOf ``IdleCreditVault.burnStrategyTokens then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_financial_addressVersions (.burn _)) (strategy_financial_wordScope (.burn _))))
  else if head.isConstOf ``IdleCreditVault.deposit then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_financial_addressVersions (.deposit _ _)) (strategy_financial_wordScope (.deposit _ _))))
  else if head.isConstOf ``IdleCreditVault.setAprsWithBuffer then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_financial_addressVersions (.apr _ _ _ _)) (strategy_financial_wordScope (.apr _ _ _ _))))
  else if head.isConstOf ``IdleCreditVault.prepareStopEpochWithApr0 then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_financial_addressVersions (.prepare _ _)) (strategy_financial_wordScope (.prepare _ _))))
  else if head.isConstOf ``IdleCreditVault.prepareStopEpochWithApr0Resolved then
    evalTactic (← `(tactic| exact lifecycleScope_prepareResolved _ _ _))
  else if head.isConstOf ``IdleCreditVault.requestWithdraw then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_request_addressVersions (.normal _ _ _ _)) (strategy_request_wordScope (.normal _ _ _ _))))
  else if head.isConstOf ``IdleCreditVault.requestInstantWithdraw then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_request_addressVersions (.instant _ _ _)) (strategy_request_wordScope (.instant _ _ _))))
  else if head.isConstOf ``IdleCreditVault.claimWithdrawRequest then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_request_addressVersions (.claim _ _)) (strategy_request_wordScope (.claim _ _))))
  else if head.isConstOf ``IdleCreditVault.claimInstantWithdrawRequest then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_request_addressVersions (.instantClaim _ _)) (strategy_request_wordScope (.instantClaim _ _))))
  else if head.isConstOf ``IdleCreditVault.finalizeDefaultRecovery then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_request_addressVersions (.finalize _ _ _)) (strategy_request_wordScope (.finalize _ _ _))))
  else if head.isConstOf ``IdleCreditVault._setApr then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (strategy_setApr_addressVersions _ _) (strategy_setApr_wordScope _ _)))
  else if head.isConstOf ``Tokens.IdleCDOTranche.mint then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (tranche_addressVersions (.mint _ _)) (tranche_wordScope (.mint _ _))))
  else if head.isConstOf ``Tokens.IdleCDOTranche.burn then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (tranche_addressVersions (.burn _ _)) (tranche_wordScope (.burn _ _))))
  else throwError "not checked callee"

elab "lifecycle_scope_write_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``setStorage do throwError "not write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (lifecycleScope_write _ _ (by unfold ScopeWord; decide))))

elab "lifecycle_scope_token_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let h := c.getAppArgs.back!.consumeMData.getAppFn
  if h.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (token_transfer_addressVersions _ _) (token_transfer_wordScope _ _)))
  else if h.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact lifecycleScope_hop _ (token_transferFrom_addressVersions _ _ _) (token_transferFrom_wordScope _ _ _)))
  else throwError "not token"

elab "lifecycle_scope_structural" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  let h := c.getAppFn
  if h.isConstOf ``Bind.bind || h.isConstOf ``Verity.bind then
    let bound := c.getAppArgs[c.getAppArgs.size - 2]!.consumeMData
    if bound.getAppFn.isConstOf ``getStorage then
      if ← isDefEq bound.getAppArgs.back! (← elabTerm (← `(IdleCDOEpochVariant.isProgrammableBorrower)) none) then
        evalTactic (← `(tactic| refine lifecycleScope_bind_pb0 ?_; simp -zeta only [bne_self_eq_false, Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, ↓reduceIte]))
      else evalTactic (← `(tactic| funds_structural))
    else evalTactic (← `(tactic| funds_structural))
  else if h.isConstOf ``Contract.tryWith then
    evalTactic (← `(tactic| refine Hoare.tryWith' ?_ (fun _ => ?_) (fun _ => ?_)))
  else if h.isConstOf ``Contract.selfCall then
    evalTactic (← `(tactic| refine lifecycleScope_selfCall ?_))
  else evalTactic (← `(tactic| funds_structural))

theorem cdo_start_lifecycleScope (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (lifecycleScopeFrm strat tok aa) (IdleCDOEpochVariant.startEpoch ctx) := by
  repeat' (first
    | lifecycle_scope_write_leaf
    | lifecycle_scope_token_leaf
    | lifecycle_scope_callee_leaf
    | address_versions_cdo_helper
    | exact lifecycleScope_view
    | exact lifecycleScope_calls
    | exact lifecycleScope_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | lifecycle_scope_structural
    | apply_assumption
    | hoare_step)

theorem cdo_stop_lifecycleScope (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) (interest loss : Uint256) :
    Hoare (lifecycleScopeFrm strat tok aa) (IdleCDOEpochVariant.stopEpoch ctx interest loss) := by
  repeat' (first
    | lifecycle_scope_write_leaf
    | lifecycle_scope_token_leaf
    | lifecycle_scope_callee_leaf
    | address_versions_cdo_helper
    | exact lifecycleScope_view
    | exact lifecycleScope_calls
    | exact lifecycleScope_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | lifecycle_scope_structural
    | apply_assumption
    | hoare_step)

theorem cdo_duration_lifecycleScope (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) (apr interest duration loss : Uint256) :
    Hoare (lifecycleScopeFrm strat tok aa) (IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss) := by
  repeat' (first
    | lifecycle_scope_write_leaf
    | lifecycle_scope_token_leaf
    | lifecycle_scope_callee_leaf
    | address_versions_cdo_helper
    | exact lifecycleScope_view
    | exact lifecycleScope_calls
    | exact lifecycleScope_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | lifecycle_scope_structural
    | apply_assumption
    | hoare_step)

theorem cdo_handler_lifecycleScope (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (lifecycleScopeFrm strat tok aa) (IdleCDOEpochVariant._handleBorrowerDefault ctx amount) := by
  repeat' (first
    | lifecycle_scope_write_leaf
    | lifecycle_scope_token_leaf
    | lifecycle_scope_callee_leaf
    | address_versions_cdo_helper
    | exact lifecycleScope_view
    | exact lifecycleScope_calls
    | exact lifecycleScope_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | lifecycle_scope_structural
    | apply_assumption
    | hoare_step)

theorem cdo_instant_lifecycleScope (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (lifecycleScopeFrm strat tok aa) (IdleCDOEpochVariant.getInstantWithdrawFunds ctx) := by
  repeat' (first
    | lifecycle_scope_write_leaf
    | lifecycle_scope_token_leaf
    | lifecycle_scope_callee_leaf
    | address_versions_cdo_helper
    | exact lifecycleScope_view
    | exact lifecycleScope_calls
    | exact lifecycleScope_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | lifecycle_scope_structural
    | apply_assumption
    | hoare_step)

theorem cdo_finalize_lifecycleScope (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) (recovered : Uint256) (source : Address) :
    Hoare (lifecycleScopeFrm strat tok aa) (IdleCDOEpochVariant.finalizeDefault ctx recovered source) := by
  repeat' (first
    | lifecycle_scope_write_leaf
    | lifecycle_scope_token_leaf
    | lifecycle_scope_callee_leaf
    | address_versions_cdo_helper
    | exact lifecycleScope_view
    | exact lifecycleScope_calls
    | exact lifecycleScope_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | lifecycle_scope_structural
    | apply_assumption
    | hoare_step)

theorem cdo_writeOff_lifecycleScope (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address) :
    Hoare (lifecycleScopeFrm strat tok aa) (IdleCDOEpochVariant.writeOffDeposit ctx amount tr) := by
  repeat' (first
    | lifecycle_scope_write_leaf
    | lifecycle_scope_token_leaf
    | lifecycle_scope_callee_leaf
    | address_versions_cdo_helper
    | exact lifecycleScope_view
    | exact lifecycleScope_calls
    | exact lifecycleScope_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | lifecycle_scope_structural
    | apply_assumption
    | hoare_step)


theorem deployment_lifecycleScope {s : ContractState} (hw : DeploymentWiring s) :
    (lifecycleScopeFrm (strategyOf s) (tokenOf s) (aaOf s)).I s := deployment_stopInv hw

theorem lifecycleScope_preserves_wiring_versions {α : Type} {body : Contract α} {s t : ContractState} {v : α}
    (hf : Hoare (lifecycleScopeFrm (strategyOf s) (tokenOf s) (aaOf s)) body)
    (hw : DeploymentWiring s) (h : body s = .success v t) :
    DeploymentWiring t ∧ t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hr := (hf _ _ _ (deployment_lifecycleScope hw) h).1
  exact addressVersions_preserves_scope hw hr.1 (hr.2.own pbSlot (Or.inr rfl))

inductive LifecycleScopeEntry where
  | start
  | stop
  | duration
  | handler
  | instant
  | finalize
  | writeOff
  deriving DecidableEq

open Steps.Witness

def LifecycleScopeEntry.body : LifecycleScopeEntry → Contract Unit
  | .start => IdleCDOEpochVariant.startEpoch ctx
  | .stop => IdleCDOEpochVariant.stopEpoch ctx 0 0
  | .duration => IdleCDOEpochVariant.stopEpochWithDuration ctx 0 0 1 0
  | .handler => IdleCDOEpochVariant._handleBorrowerDefault ctx 10
  | .instant => IdleCDOEpochVariant.getInstantWithdrawFunds ctx
  | .finalize => IdleCDOEpochVariant.finalizeDefault ctx 1000000 user
  | .writeOff => IdleCDOEpochVariant.writeOffDeposit ctx 1 aa

theorem lifecycle_entry_frame (e : LifecycleScopeEntry) (strat tok aa : Address) :
    Hoare (lifecycleScopeFrm strat tok aa) e.body := by
  cases e
  · exact cdo_start_lifecycleScope _ _ _ _
  · exact cdo_stop_lifecycleScope _ _ _ _ _ _
  · exact cdo_duration_lifecycleScope _ _ _ _ _ _ _ _
  · exact cdo_handler_lifecycleScope _ _ _ _ _
  · exact cdo_instant_lifecycleScope _ _ _ _
  · exact cdo_finalize_lifecycleScope _ _ _ _ _ _
  · exact cdo_writeOff_lifecycleScope _ _ _ _ _ _

theorem lifecycle_entry_preserves_wiring_versions (e : LifecycleScopeEntry) {s t : ContractState}
    (hw : DeploymentWiring s) (h : e.body s = .success () t) :
    DeploymentWiring t ∧ t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s :=
  lifecycleScope_preserves_wiring_versions (lifecycle_entry_frame e _ _ _) hw h

namespace LifecycleScopeWitness

def before : LifecycleScopeEntry → ContractState
  | .start => EpochEndWitness.before
  | .stop | .duration => FullStopWitness.wiredBefore
  | .handler => EpochEndWitness.started
  | .instant => EpochInstantFundsWitness.normalBefore
  | .finalize => EpochStopWitness.finalizing
  | .writeOff => EpochStopWitness.writingOff

def after (e : LifecycleScopeEntry) : ContractState := Interest1Stop.Episode.runPost e.body (before e)

theorem entries_nonvacuous : ∀ e : LifecycleScopeEntry, ∃ s t,
    DeploymentWiring s ∧ (lifecycleScopeFrm (strategyOf s) (tokenOf s) (aaOf s)).I s ∧
    Hoare (lifecycleScopeFrm (strategyOf s) (tokenOf s) (aaOf s)) e.body ∧
    e.body s = .success () t ∧ DeploymentWiring t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  intro e
  have hw : DeploymentWiring (before e) := by
    cases e
    · exact EpochEndWitness.before_wiring
    · exact FullStopWitness.wired_before
    · exact FullStopWitness.wired_before
    · exact (lifecycleScope_preserves_wiring_versions (cdo_start_lifecycleScope _ _ _ _) EpochEndWitness.before_wiring EpochEndWitness.start_success).1
    · exact EpochInstantFundsWitness.normal_wiring
    · exact EpochStopWitness.finalizing_wiring
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · constructor <;> decide +kernel
      all_goals decide +kernel
  have hs : e.body (before e) = .success () (after e) := by
    have hok : okB ((e.body).run (before e)) = true := by cases e <;> decide +kernel
    obtain ⟨v,hv⟩ := Interest1Stop.Episode.runPost_success e.body (before e) hok
    cases v
    exact hv
  exact ⟨before e,after e,hw,deployment_lifecycleScope hw,lifecycle_entry_frame e _ _ _,hs,
    lifecycle_entry_preserves_wiring_versions e hw hs⟩

end LifecycleScopeWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
