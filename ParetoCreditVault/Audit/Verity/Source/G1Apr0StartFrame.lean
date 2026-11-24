import ParetoCreditVault.Audit.Verity.Source.G1Apr0StartReceiptFrames
import ParetoCreditVault.Audit.Verity.Source.InvariantRecoveryFrames

namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Invariant Cdo Strategy Steps StepsCdo
open Apr0Full
open Lean Meta Elab Tactic
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def apr0StartFrm (strat tok aa : Address) : Frm where
  R := fun s t => (lifecycleScopeFrm strat tok aa).R s t ∧ Apr0StartRateWords s t ∧ Apr0StartReceiptWords s t
  I := StopInv strat tok aa
  refl := fun s => ⟨(lifecycleScopeFrm strat tok aa).refl s, apr0StartRateWordsFrm.refl s, apr0StartReceiptWordsFrm.refl s⟩
  trans := fun h1 h2 => ⟨(lifecycleScopeFrm strat tok aa).trans h1.1 h2.1,
    apr0StartRateWordsFrm.trans h1.2.1 h2.2.1, apr0StartReceiptWordsFrm.trans h1.2.2 h2.2.2⟩

theorem apr0_start_step {strat tok aa : Address} {s t : ContractState}
    (hi : (apr0StartFrm strat tok aa).I s) (hr : (apr0StartFrm strat tok aa).R s t) :
    (apr0StartFrm strat tok aa).R s t ∧ (apr0StartFrm strat tok aa).I t :=
  ⟨hr, (lifecycleScope_step hi hr.1).2⟩

theorem apr0_start_write {strat tok aa : Address} (n : Nat) (v : Uint256)
    (hn : ¬ ScopeWord n) (he : n ≠ 216) :
    ∀ s, (apr0StartFrm strat tok aa).I s → (apr0StartFrm strat tok aa).R s (s.writeSlot n v) ∧
      (apr0StartFrm strat tok aa).I (s.writeSlot n v) := fun s hi =>
  apr0_start_step hi ⟨(lifecycleScope_write n v hn s hi).1,
    (apr0StartRateWords_write n v he s trivial).1, (apr0StartReceiptWords_write n v he s trivial).1⟩

theorem apr0_start_view {strat tok aa : Address} : ∀ s t, (apr0StartFrm strat tok aa).I s →
    (apr0StartFrm strat tok aa).R s (viewRet s t) ∧ (apr0StartFrm strat tok aa).I (viewRet s t) :=
  fun s t hi => apr0_start_step hi ⟨(lifecycleScope_view s t hi).1, (apr0StartRateWords_view s t trivial).1, (apr0StartReceiptWords_view s t trivial).1⟩

theorem apr0_start_calls {strat tok aa : Address} : ∀ s c rd, (apr0StartFrm strat tok aa).I s →
    (apr0StartFrm strat tok aa).R s (withCallsRd s c rd) ∧ (apr0StartFrm strat tok aa).I (withCallsRd s c rd) :=
  fun s c rd hi => apr0_start_step hi ⟨(lifecycleScope_calls s c rd hi).1, (apr0StartRateWords_calls s c rd trivial).1, (apr0StartReceiptWords_calls s c rd trivial).1⟩

theorem apr0_start_event {strat tok aa : Address} : ∀ s e, (apr0StartFrm strat tok aa).I s →
    (apr0StartFrm strat tok aa).R s (withEvent s e) ∧ (apr0StartFrm strat tok aa).I (withEvent s e) :=
  fun s e hi => apr0_start_step hi ⟨(lifecycleScope_event s e hi).1, (apr0StartRateWords_event s e trivial).1, (apr0StartReceiptWords_event s e trivial).1⟩

theorem apr0_start_hop {strat tok aa : Address} {α : Type} {body : Contract α} (a : Address)
    (ha : Hoare addressVersionsFrm body) (hw : Hoare wordScopeFrm body)
    (hr : Hoare apr0StartRateWordsFrm body) (hp : Hoare apr0StartReceiptWordsFrm body) :
    Hoare (apr0StartFrm strat tok aa) (Contract.hopCall a body) := by
  intro s v t hi h
  exact apr0_start_step hi ⟨(lifecycleScope_hop a ha hw _ _ _ hi h).1,
    (apr0StartRateWords_hop a hr _ _ _ trivial h).1, (apr0StartReceiptWords_hop a hp _ _ _ trivial h).1⟩

theorem apr0_start_bind_pb0 {strat tok aa : Address} {β : Type} {k : Uint256 → Contract β}
    (hk : Hoare (apr0StartFrm strat tok aa) (k 0)) :
    Hoare (apr0StartFrm strat tok aa) (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>= k) := by
  intro s v t hi h
  obtain ⟨a,s1,h1,h2⟩ := bindM_success.mp h
  obtain ⟨hv,he⟩ := getStorage_inv h1
  rw [he,hv,hi.base.pb0] at h2
  exact hk _ _ _ hi h2

theorem apr0_start_selfCall {strat tok aa : Address} {α : Type} {body : Contract α}
    (hb : Hoare (apr0StartFrm strat tok aa) body) : Hoare (apr0StartFrm strat tok aa) (Contract.selfCall body) := by
  intro s v t hi h
  obtain ⟨q,hq,rfl⟩ := selfCall_success.mp h
  have hr := (hb {s with sender := s.thisAddress, msgValue := 0, returndata := []} v q
    ⟨⟨hi.base.strat_eq,hi.base.tok_eq,hi.base.this_ne_strat,hi.base.this_ne_tok,
      hi.base.tok_ne_strat,hi.base.wired,hi.base.pb0⟩,hi.aa_eq,hi.this_ne_aa,hi.aa_ne_strat⟩ hq).1
  exact apr0_start_step hi ⟨⟨⟨⟨rfl,rfl,hr.1.1.addr.keys⟩,hr.1.1.own,hr.1.1.foreign⟩,
    ⟨rfl,hr.1.2.own,hr.1.2.foreign⟩⟩,
    ⟨rfl,hr.2.1.ownCounter,hr.2.1.foreignCounter,hr.2.1.ownPrice,hr.2.1.foreignPrice⟩,
    ⟨rfl,hr.2.2.ownCounter,hr.2.2.foreignCounter,hr.2.2.ownReceipt,hr.2.2.foreignReceipt⟩⟩

elab "apr0_start_scope_callee_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let body := c.getAppArgs.back!.consumeMData
  let head := body.getAppFn
  if head.isConstOf ``IdleCreditVault.sendInterestAndDeposits then
    evalTactic (← `(tactic| exact apr0_start_hop _ (strategy_financial_addressVersions (.send _ _)) (strategy_financial_wordScope (.send _ _)) (generated_start_strategy_rate_frame (.send _ _)) (generated_start_strategy_receipt_frame (.send _ _))))
  else if head.isConstOf ``IdleCreditVault.collectInstantWithdrawFunds then
    evalTactic (← `(tactic| exact apr0_start_hop _ (strategy_financial_addressVersions (.instant _ _)) (strategy_financial_wordScope (.instant _ _)) (generated_start_strategy_rate_frame (.instant _ _)) (generated_start_strategy_receipt_frame (.instant _ _))))
  else if head.isConstOf ``IdleCreditVault.reserveDefaultRecovery then
    evalTactic (← `(tactic| exact apr0_start_hop _ (strategy_financial_addressVersions (.reserve _)) (strategy_financial_wordScope (.reserve _)) (generated_start_strategy_rate_frame (.reserve _)) (generated_start_strategy_receipt_frame (.reserve _))))
  else throwError "not checked callee"

elab "apr0_start_scope_write_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``setStorage do throwError "not write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (apr0_start_write _ _ (by unfold ScopeWord; decide) (by decide))))

elab "apr0_start_scope_token_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let h := c.getAppArgs.back!.consumeMData.getAppFn
  if h.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact apr0_start_hop _ (token_transfer_addressVersions _ _) (token_transfer_wordScope _ _) (token_transfer_apr0StartRateWords _ _) (token_transfer_apr0StartReceiptWords _ _)))
  else if h.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact apr0_start_hop _ (token_transferFrom_addressVersions _ _ _) (token_transferFrom_wordScope _ _ _) (token_transferFrom_apr0StartRateWords _ _ _) (token_transferFrom_apr0StartReceiptWords _ _ _)))
  else throwError "not token"

elab "apr0_start_scope_structural" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  let h := c.getAppFn
  if h.isConstOf ``Bind.bind || h.isConstOf ``Verity.bind then
    let bound := c.getAppArgs[c.getAppArgs.size - 2]!.consumeMData
    if bound.getAppFn.isConstOf ``getStorage then
      if ← isDefEq bound.getAppArgs.back! (← elabTerm (← `(IdleCDOEpochVariant.isProgrammableBorrower)) none) then
        evalTactic (← `(tactic| refine apr0_start_bind_pb0 ?_; simp -zeta only [bne_self_eq_false, Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, ↓reduceIte]))
      else evalTactic (← `(tactic| funds_structural))
    else evalTactic (← `(tactic| funds_structural))
  else if h.isConstOf ``Contract.tryWith then
    evalTactic (← `(tactic| refine Hoare.tryWith' ?_ (fun _ => ?_) (fun _ => ?_)))
  else if h.isConstOf ``Contract.selfCall then
    evalTactic (← `(tactic| refine apr0_start_selfCall ?_))
  else evalTactic (← `(tactic| funds_structural))

local macro "apr0_start_frame_step" : tactic =>
  `(tactic| first
    | apr0_start_scope_write_leaf
    | apr0_start_scope_token_leaf
    | apr0_start_scope_callee_leaf
    | address_versions_cdo_helper
    | exact apr0_start_view
    | exact apr0_start_calls
    | exact apr0_start_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | apr0_start_scope_structural
    | apply_assumption
    | hoare_step)


private theorem startAccounting_apr0_frame (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (apr0StartFrm strat tok aa) (IdleCDOEpochVariant._updateAccounting ctx) := by
  repeat' apr0_start_frame_step

theorem public_startEpoch_apr0_frame (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (apr0StartFrm strat tok aa) (IdleCDOEpochVariant.startEpoch ctx) := by
  repeat' (first | exact startAccounting_apr0_frame strat tok aa ctx | apr0_start_frame_step)

theorem public_startEpoch_apr0_frames {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} (hi : InvInterface.InvFacts s)
    (h : IdleCDOEpochVariant.startEpoch ctx s = .success () t) :
    (∀ e, (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
    (∀ (u : Address) (offset : Nat), (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset) ∧
    epoch (strategyView t) = epoch (strategyView s) := by
  have hr := (public_startEpoch_apr0_frame (strategyOf s) (tokenOf s) (aaOf s) ctx
    s () t (deployment_stopInv hi.deployment) h).1
  have hs : strategyOf t = strategyOf s := by
    unfold strategyOf
    exact congrArg wordToAddress (hr.1.1.addr.keys (.addr strategySlot) trivial)
  have hn := natne hi.deployment.cdo.ne_strat.symm
  refine ⟨?_, ?_, ?_⟩
  · intro e
    simp only [strategyView, ContractState.enterHop_readMapUint, hs]
    exact hr.2.1.foreignPrice _ hn e
  · intro u offset
    simp only [strategyView, ContractState.enterHop_readMapChain, hs]
    exact hr.2.2.foreignReceipt _ hn u offset
  · simp only [epoch, strategyView, ContractState.enterHop_readSlot, hs]
    exact hr.2.1.foreignCounter _ hn

theorem public_startEpoch_preserves_Apr0RateFresh {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} (hi : InvInterface.InvFacts s) (hf : Apr0RateFresh s)
    (h : IdleCDOEpochVariant.startEpoch ctx s = .success () t) : Apr0RateFresh t := by
  have hr := public_startEpoch_apr0_frames hi h
  intro _ e he
  rw [hr.2.2] at he
  rw [hr.1 e]
  exact hf (startEpoch_requires_defaulted_zero h) e he

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
