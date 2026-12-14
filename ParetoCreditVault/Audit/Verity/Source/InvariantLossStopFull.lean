import ParetoCreditVault.Audit.Verity.Source.InvariantLossStopTransitions
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

/-- Source success carries one phase invariant into the next continuation. -/
theorem StopPost.crossBind {F G : Frm} {Q : ContractState → Prop} {α β : Type}
    {m : Contract α} {k : α → Contract β}
    (hm : ∀ s v t, F.I s → m s = .success v t → G.I t)
    (hk : ∀ a, StopPost G Q (k a)) : StopPost F Q (m >>= k) := by
  intro s v t hi h
  obtain ⟨a,u,hm',hk'⟩ := bindM_success.mp h
  exact hk a u v t (hm s a u hi hm') hk'

theorem StopPost.jp1Between {F G : Frm} {Q : ContractState → Prop}
    {A β γ : Type} {j : A → Contract β} {c : Contract γ}
    (hj : ∀ a, StopPost G Q (j a))
    (hc : (∀ a, StopPost G Q (j a)) → StopPost F Q c) : StopPost F Q c := hc hj

theorem lossStop_deposit_bind {ctx : Contracts.ExecutableCallContext} {cdo strat tok aa : Address}
    (href : RefinesPareto ctx cdo strat tok) (amount : Uint256) {β : Type} {Q : ContractState → Prop}
    {a : Address} {k : Uint256 → Contract β}
    (ha : ∃ s, (lossStopFrm cdo strat tok aa false true).I s ∧ a = s.readAddrSlot strategySlot)
    (hk : ∀ v, StopPost (lossStopFrm cdo strat tok aa true false) Q (k v)) :
    StopPost (lossStopFrm cdo strat tok aa false true) Q (IdleCDOEpochVariant._strategyDeposit ctx a amount >>= k) := by
  rw [lossStop_strategy_address ha]
  exact StopPost.crossBind (fun _ _ _ hi h => lossStop_deposit href amount hi h) hk

theorem lossStop_depositInStrategy_bind {ctx : Contracts.ExecutableCallContext} {cdo strat tok aa : Address}
    (href : RefinesPareto ctx cdo strat tok) (amount : Uint256) {β : Type} {Q : ContractState → Prop}
    {k : Unit → Contract β}
    (hk : ∀ v, StopPost (lossStopFrm cdo strat tok aa true false) Q (k v)) :
    StopPost (lossStopFrm cdo strat tok aa false true) Q (IdleCDOEpochVariant._depositInStrategy ctx amount >>= k) := by
  intro s v t hi h
  obtain ⟨u, s1, hdep, hk'⟩ := bindM_success.mp h
  cases u
  unfold IdleCDOEpochVariant._depositInStrategy at hdep
  obtain ⟨a, s2, ha, hstrat⟩ := bindM_success.mp hdep
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv ha
  rw [hi.scope.base.strat_eq] at hstrat
  obtain ⟨d, s3, hsd, hpure⟩ := bindM_success.mp hstrat
  obtain ⟨-, hs3⟩ := pure_success.mp hpure
  rw [hs3] at hsd
  exact hk () s1 v t (lossStop_deposit href amount hi hsd) hk'

theorem lossStop_collect_bind {cdo strat tok aa : Address} (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) {β : Type} {Q : ContractState → Prop} {a : Address} {k : Unit → Contract β}
    (ha : ∃ s, (lossStopFrm cdo strat tok aa true true).I s ∧ a = s.readAddrSlot strategySlot)
    (hk : ∀ v, StopPost (lossStopFrm cdo strat tok aa false true) Q (k v)) :
    StopPost (lossStopFrm cdo strat tok aa true true) Q (IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx a amount >>= k) := by
  rw [lossStop_strategy_address ha]
  exact StopPost.crossBind (fun _ _ _ hi h => by cases ‹Unit›; exact lossStop_collect ctx amount hi h) hk

theorem lossStop_price_post {cdo strat tok aa : Address} {running : Bool} {α : Type} {body : Contract α}
    (hf : Hoare (lossStopFrm cdo strat tok aa true running) body) :
    StopPost (lossStopFrm cdo strat tok aa true running) (ParkedLoss true strat) body :=
  fun _ _ _ hi h => (hf _ _ _ hi h).2.price

set_option hygiene false in
macro "loss_after_deposit_jp" : tactic => `(tactic| (post_extract_top; refine StopPost.jp1Between (G := lossStopFrm cdo strat tok aa true false) (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _; dsimp -zeta only [jp]))))

elab "loss_post_phase_jp" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``StopPost do throwError "not post"
  let c := target.getAppArgs.back!.consumeMData
  unless c.isLet do throwError "not let"
  let value := c.letValue!.consumeMData
  unless value.isLambda do throwError "not function"
  let b := value.bindingBody!.consumeMData
  unless b.getAppFn.isConstOf ``Bind.bind || b.getAppFn.isConstOf ``Verity.bind do throwError "not bind"
  let bound := b.getAppArgs[b.getAppArgs.size - 2]!.consumeMData
  unless bound.getAppFn.isConstOf ``IdleCDOEpochVariant._getUnscaledApr do throwError "not deposit tail"
  evalTactic (← `(tactic| loss_after_deposit_jp))

elab "loss_post_helper" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``StopPost do throwError "not post"
  let head := target.getAppArgs.back!.consumeMData.getAppFn
  if head.isConstOf ``IdleCDOEpochVariant._handleBorrowerDefault then
    evalTactic (← `(tactic| exact lossStop_handler_post _ _))
  else if head.isConst && head.constName!.toString.startsWith "ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant." then
    evalTactic (← `(tactic| unfold $(mkIdent head.constName!)))
  else throwError "not CDO"

theorem lossStop_post_pb0 {cdo strat tok aa : Address} {strict running : Bool} {β : Type} {Q : ContractState → Prop}
    {k : Uint256 → Contract β} (hk : StopPost (lossStopFrm cdo strat tok aa strict running) Q (k 0)) :
    StopPost (lossStopFrm cdo strat tok aa strict running) Q
      (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>= k) := by
  intro s v t hi h
  obtain ⟨a,u,hg,hk'⟩ := bindM_success.mp h
  obtain ⟨rfl,rfl⟩ := getStorage_inv hg
  rw [hi.scope.base.pb0] at hk'
  exact hk _ _ _ hi hk'

set_option hygiene false in
elab "loss_post_structural" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``StopPost do throwError "not post"
  let c := target.getAppArgs.back!.consumeMData
  let h := c.getAppFn
  if h.isConstOf ``Bind.bind || h.isConstOf ``Verity.bind then
    let bound := c.getAppArgs[c.getAppArgs.size - 2]!.consumeMData
    if bound.getAppFn.isConstOf ``getStorage then
      if ← isDefEq bound.getAppArgs.back! (← elabTerm (← `(IdleCDOEpochVariant.isProgrammableBorrower)) none) then
        evalTactic (← `(tactic| refine lossStop_post_pb0 ?_; simp -zeta only [bne_self_eq_false,Bool.false_eq_true,Bool.and_false,Bool.false_and,Bool.and_true,Bool.true_and,↓reduceIte]))
      else evalTactic (← `(tactic| post_structural))
    else if bound.getAppFn.isConstOf ``IdleCDOEpochVariant._strategyDeposit then
      evalTactic (← `(tactic| refine lossStop_deposit_bind href _ (by assumption) (fun _ => ?_)))
    else if bound.getAppFn.isConstOf ``IdleCDOEpochVariant._depositInStrategy then
      evalTactic (← `(tactic| refine lossStop_depositInStrategy_bind href _ (fun _ => ?_)))
    else if bound.getAppFn.isConstOf ``IdleCDOEpochVariant._strategyCollectWithdrawFunds then
      evalTactic (← `(tactic| refine lossStop_collect_bind _ _ (by assumption) (fun _ => ?_)))
    else evalTactic (← `(tactic| post_structural))
  else if h.isConstOf ``ite then
    evalTactic (← `(tactic| post_structural))
  else if h.isConstOf ``Contract.tryWith then
    evalTactic (← `(tactic| refine StopPost.attempt ?_ (fun _ => ?_) (fun _ => ?_)))
  else throwError "not structural"

elab "loss_price_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``StopPost do throwError "not post"
  let h := target.getAppArgs.back!.consumeMData.getAppFn
  unless h.isConstOf ``Pure.pure || h.isConstOf ``Verity.pure || h.isConstOf ``setStorage || h.isConstOf ``Contracts.emit do throwError "not pure"
  evalTactic (← `(tactic| refine lossStop_price_post ?_; loss_stop_frame))

/-- All cash/minted and closing/loss tails pass through a successful generated
strategy deposit before their final root-flag writes. -/
theorem stopS7_loss_post {cdo strat tok aa : Address}
    (ctx : Contracts.ExecutableCallContext) (href : RefinesPareto ctx cdo strat tok)
    (apr : Uint256) (closing : Bool) (a : Address)
    (pending expected borrowed gross : Uint256) (minting : Bool) (loss fees : Uint256)
    (ha : ∃ s, (lossStopFrm cdo strat tok aa false true).I s ∧ a = s.readAddrSlot strategySlot) :
    StopPost (lossStopFrm cdo strat tok aa false true) (ParkedLoss true strat)
      (stopS7 ctx apr closing a pending expected borrowed gross minting loss fees) := by
  simp -zeta only [stopS7]
  repeat' (first
    | loss_post_phase_jp
    | apply_assumption
    | post_zeta_scalar
    | post_guarded_jp
    | loss_post_helper
    | loss_post_structural
    | loss_price_leaf
    | (loss_stop_frame; done))

theorem stopS6_loss_post {cdo strat tok aa : Address}
    (ctx : Contracts.ExecutableCallContext) (href : RefinesPareto ctx cdo strat tok)
    (apr : Uint256) (closing : Bool) (a : Address)
    (pending expected borrowed gross : Uint256) (minting : Bool) (loss : Uint256)
    (ha : ∃ s, (lossStopFrm cdo strat tok aa false true).I s ∧ a = s.readAddrSlot strategySlot) :
    StopPost (lossStopFrm cdo strat tok aa false true) (ParkedLoss true strat)
      (stopS6 ctx apr closing a pending expected borrowed gross minting loss) := by
  simp -zeta only [stopS6]
  repeat' (first
    | (apply stopS7_loss_post ctx href; exact ha)
    | apply_assumption
    | post_zeta_scalar
    | post_guarded_jp
    | loss_post_helper
    | loss_post_structural
    | (loss_stop_frame; done))

theorem lossStop_address_relaxed {cdo strat tok aa : Address} {a : Address}
    (ha : ∃ s, (lossStopFrm cdo strat tok aa true true).I s ∧ a = s.readAddrSlot strategySlot) :
    ∃ s, (lossStopFrm cdo strat tok aa false true).I s ∧ a = s.readAddrSlot strategySlot := by
  obtain ⟨s,hi,ha⟩ := ha
  exact ⟨s,⟨hi.scope,hi.root,hi.strategyCdo,hi.underlying,hi.price.relaxed,hi.running⟩,ha⟩

theorem stopS5_loss_post {cdo strat tok aa : Address}
    (ctx : Contracts.ExecutableCallContext) (href : RefinesPareto ctx cdo strat tok)
    (apr : Uint256) (closing : Bool) (a : Address)
    (pending expected borrowed gross : Uint256) (minting : Bool) (withdraws loss : Uint256)
    (ha : ∃ s, (lossStopFrm cdo strat tok aa true true).I s ∧ a = s.readAddrSlot strategySlot) :
    StopPost (lossStopFrm cdo strat tok aa true true) (ParkedLoss true strat)
      (stopS5 ctx apr closing a pending expected borrowed gross minting withdraws loss 0) := by
  simp -zeta only [stopS5]
  simp -zeta only [bne_self_eq_false,Bool.and_false,Bool.false_eq_true,↓reduceIte]
  repeat' (first
    | (apply stopS6_loss_post ctx href; exact lossStop_address_relaxed ha)
    | apply_assumption
    | post_zeta_scalar
    | post_guarded_jp
    | loss_post_helper
    | loss_post_structural
    | (loss_stop_frame; done))

theorem stopS4_loss_post {cdo strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (href : RefinesPareto x cdo strat tok)
    (_newApr : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_pendingWithdrawFees : Verity.Uint256)
    (_expectedInterest : Verity.Uint256)
    (_totBorrowed : Verity.Uint256)
    (_grossInterest : Verity.Uint256)
    (_mintInterest : Bool)
    (_amountToPullFromBorrower : Verity.Uint256)
    (_pendingWithdraws : Verity.Uint256)
    (_lossAmount : Verity.Uint256)
    (toPull : Verity.Uint256)
    (ha : ∃ s, (lossStopFrm cdo strat tok aa true true).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : StopPost (lossStopFrm cdo strat tok aa true true) (ParkedLoss true strat) (stopS4 x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _amountToPullFromBorrower _pendingWithdraws _lossAmount 0 toPull) := by
  simp -zeta only [stopS4]
  repeat' (first
    | (apply stopS5_loss_post _ href; exact ha)
    | apply_assumption
    | post_zeta_scalar
    | post_guarded_jp
    | loss_post_helper
    | loss_post_structural
    | loss_price_leaf
    | (loss_stop_frame; done))

theorem stopS3_loss_post {cdo strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (href : RefinesPareto x cdo strat tok)
    (_newApr : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_pendingWithdrawFees : Verity.Uint256)
    (_expectedInterest : Verity.Uint256)
    (_totBorrowed : Verity.Uint256)
    (_grossInterest : Verity.Uint256)
    (_mintInterest : Bool)
    (_amountToPullFromBorrower : Verity.Uint256)
    (_pendingWithdraws : Verity.Uint256)
    (_lossAmount : Verity.Uint256)
    (ha : ∃ s, (lossStopFrm cdo strat tok aa true true).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : StopPost (lossStopFrm cdo strat tok aa true true) (ParkedLoss true strat) (stopS3 x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _amountToPullFromBorrower _pendingWithdraws _lossAmount) := by
  simp -zeta only [stopS3]
  repeat' (first
    | (apply stopS4_loss_post _ href; first | exact ha | assumption)
    | apply_assumption
    | post_zeta_scalar
    | post_guarded_jp
    | loss_post_helper
    | loss_post_structural
    | loss_price_leaf
    | (loss_stop_frame; done))

theorem stopS2_loss_post {cdo strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (href : RefinesPareto x cdo strat tok)
    (_newApr : Verity.Uint256)
    (_lossAmount0 : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_interest : Verity.Uint256)
    (_pendingWithdrawFees : Verity.Uint256)
    (_expectedInterest : Verity.Uint256)
    (_totBorrowed : Verity.Uint256)
    (_grossInterest : Verity.Uint256)
    (_mintInterest : Bool)
    (_amountToPullFromBorrower : Verity.Uint256)
    (_pendingWithdraws : Verity.Uint256)
    (y : PUnit.{1})
    (ha : ∃ s, (lossStopFrm cdo strat tok aa true true).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : StopPost (lossStopFrm cdo strat tok aa true true) (ParkedLoss true strat) (stopS2 x _newApr _lossAmount0 _isRequestingAllFunds _strategy _interest _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _amountToPullFromBorrower _pendingWithdraws y) := by
  simp -zeta only [stopS2]
  repeat' (first
    | (apply stopS3_loss_post _ href; first | exact ha | assumption)
    | apply_assumption
    | post_zeta_scalar
    | post_guarded_jp
    | loss_post_helper
    | loss_post_structural
    | loss_price_leaf
    | (loss_stop_frame; done))

theorem stopS1_loss_post {cdo strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (href : RefinesPareto x cdo strat tok)
    (_newApr : Verity.Uint256)
    (_interest0 : Verity.Uint256)
    (_lossAmount0 : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_pendingWithdrawFees : Verity.Uint256)
    (ha : ∃ s, (lossStopFrm cdo strat tok aa true true).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : StopPost (lossStopFrm cdo strat tok aa true true) (ParkedLoss true strat) (stopS1 x _newApr _interest0 _lossAmount0 _isRequestingAllFunds _strategy _pendingWithdrawFees) := by
  simp -zeta only [stopS1]
  repeat' (first
    | (apply stopS2_loss_post _ href; first | exact ha | assumption)
    | apply_assumption
    | post_zeta_scalar
    | post_guarded_jp
    | loss_post_helper
    | loss_post_structural
    | loss_price_leaf
    | (loss_stop_frame; done))

theorem stopS0_loss_post {cdo strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (href : RefinesPareto x cdo strat tok)
    (_newApr : Verity.Uint256)
    (_interest0 : Verity.Uint256)
    (_lossAmount0 : Verity.Uint256)
    : StopPost (lossStopFrm cdo strat tok aa true true) (ParkedLoss true strat) (stopS0 x _newApr _interest0 _lossAmount0) := by
  simp -zeta only [stopS0]
  repeat' (first
    | (apply stopS1_loss_post _ href; first | exact ha | assumption)
    | apply_assumption
    | post_zeta_scalar
    | post_guarded_jp
    | loss_post_helper
    | loss_post_structural
    | loss_price_leaf
    | (loss_stop_frame; done))


theorem full_stopEpoch_preserves_LossPriceEpochs
    (ctx : Contracts.ExecutableCallContext) (apr interest loss : Uint256)
    {s t : ContractState} (hw : DeploymentWiring s) (hi : LossPriceEpochs s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t) :
    LossPriceEpochs t := by
  have hI : (lossStopFrm s.thisAddress (strategyOf s) (tokenOf s) (aaOf s) true true).I s :=
    ⟨deployment_stopInv hw, rfl, hw.cdo.strat_cdo, hw.cdo.strat_tok,
      hi, fun _ => (stopEpoch_entry_success ctx apr interest loss s t hw.programmable_zero h).1⟩
  have hp := stopS0_loss_post ctx href apr interest loss s () t hI
    (by simpa only [← stopEpoch_segments] using h)
  have hr := (stopEpoch_frame ctx (strategyOf s) (tokenOf s) (aaOf s) apr interest loss
    s () t (deployment_stopInv hw) h).1
  have hs : strategyOf t = strategyOf s := by unfold strategyOf; rw [hr.addr_eq]
  simpa only [LossPriceEpochs, ParkedLoss, hs, Bool.true_eq, if_true] using hp

theorem stopEpoch_preserves_LossPriceEpochs
    (ctx : Contracts.ExecutableCallContext) (apr interest : Uint256)
    {s t : ContractState} (hw : DeploymentWiring s) (hi : LossPriceEpochs s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success () t) :
    LossPriceEpochs t :=
  full_stopEpoch_preserves_LossPriceEpochs ctx apr interest 0 hw hi href
    (by simpa only [IdleCDOEpochVariant.stopEpoch] using h)

theorem lossStop_internal_lifecycleScope (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) (apr interest loss : Uint256) :
    Hoare (lifecycleScopeFrm strat tok aa) (IdleCDOEpochVariant._stopEpoch ctx apr interest loss) := by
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


theorem lossStop_setScaledApr {cdo strat tok aa : Address} (ctx : Contracts.ExecutableCallContext)
    (apr : Uint256) : Hoare (lossStopFrm cdo strat tok aa true false)
      (IdleCDOEpochVariant._setScaledApr ctx apr) := by
  loss_stop_frame

theorem stopEpochWithDuration_preserves_LossPriceEpochs
    (ctx : Contracts.ExecutableCallContext) (apr interest duration loss : Uint256)
    {s t : ContractState} (hw : DeploymentWiring s) (hi : LossPriceEpochs s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) :
    LossPriceEpochs t := by
  obtain ⟨u, hu, halt | hupdate⟩ := stopEpoch_duration_success ctx apr interest duration loss s t h
  all_goals have hp := full_stopEpoch_preserves_LossPriceEpochs ctx apr interest loss hw hi href hu
  · obtain ⟨-, rfl⟩ := halt
    exact hp
  · obtain ⟨-, rd, hscaled⟩ := hupdate
    have hsI : (lossStopFrm s.thisAddress (strategyOf s) (tokenOf s) (aaOf s) true false).I s :=
      ⟨deployment_stopInv hw, rfl, hw.cdo.strat_cdo, hw.cdo.strat_tok, hi, by simp⟩
    have hr := (lossStop_internal_lifecycleScope (strategyOf s) (tokenOf s) (aaOf s)
      ctx apr interest loss s () u (deployment_stopInv hw) hu).1
    have hs : strategyOf u = strategyOf s := by
      unfold strategyOf
      exact congrArg wordToAddress (hr.1.addr.keys (.addr strategySlot) trivial)
    have huI := (lossStop_step hsI hr (by simpa only [LossPriceEpochs, ParkedLoss, hs, Bool.true_eq, if_true] using hp)
      (by simp)).2
    have hrd := (lossStop_calls (cdo := s.thisAddress) (strat := strategyOf s)
      (tok := tokenOf s) (aa := aaOf s) (strict := true) (running := false) u u.calls rd huI).2
    have hfirst := (lossStop_write (cdo := s.thisAddress) (strat := strategyOf s)
      (tok := tokenOf s) (aa := aaOf s) (strict := true) (running := false)
      IdleCDOEpochVariant.epochDuration.slot duration (by unfold ScopeWord pbSlot; decide) (Or.inl rfl) _ hrd).2
    have hsecond := (lossStop_write (cdo := s.thisAddress) (strat := strategyOf s)
      (tok := tokenOf s) (aa := aaOf s) (strict := true) (running := false)
      IdleCDOEpochVariant.bufferPeriod.slot (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot)
      (by unfold ScopeWord pbSlot; decide) (Or.inl rfl) _ hfirst).2
    have hfinal := (lossStop_setScaledApr ctx apr _ () t hsecond hscaled).2
    have hwhole := (cdo_duration_lifecycleScope (strategyOf s) (tokenOf s) (aaOf s)
      ctx apr interest duration loss s () t (deployment_stopInv hw) h).1
    have hst : strategyOf t = strategyOf s := by
      unfold strategyOf
      exact congrArg wordToAddress (hwhole.1.addr.keys (.addr strategySlot) trivial)
    simpa only [LossPriceEpochs, ParkedLoss, hst, Bool.true_eq, if_true] using hfinal.price


namespace LossStopFullWitness
open Steps.StopWitness Steps.StopFundedWitness

def before := Links.writeScopedAddr
  (Links.writeScopedAddr (stopState.writeSlot IdleCDOEpochVariant.epochDuration.slot 1) aaAddr Tokens.IdleCDOTranche.minter.slot cdoAddr)
  bbAddr Tokens.IdleCDOTranche.minter.slot cdoAddr

theorem wiring : DeploymentWiring before := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem price : LossPriceEpochs before := by
  intro e hn
  have hs : strategyOf before = stratAddr := by decide +kernel
  rw [hs] at hn
  have hsn : stratAddr.toNat = 3 := by decide +kernel
  have htn : tokAddr.toNat = 4 := by decide +kernel
  have han : aaAddr.toNat = 5 := by decide +kernel
  have hbn : bbAddr.toNat = 6 := by decide +kernel
  have hcn : cdoAddr.toNat = 7 := by decide +kernel
  have hz : before.storageWords (.scoped stratAddr.toNat (.mapUint 230 e)) = 0 := by
    simp [before,stopState,Links.writeKey,Links.writeScopedAddr,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.writeContractSlot,
      ContractState.withStorageWords,defaultState,hsn,htn,han,hbn,hcn]
  exact False.elim (hn hz)
def runEntryState := runStagePost stopNormalEntry before
def runPreparationState := runStagePost (stopNormalPreparation ctx stratAddr) runEntryState
def runAccrualState := runStagePost (stopNormalAccrual ctx stratAddr 0 0) runPreparationState
def runPullState := runStagePost (stopNormalPull ctx 0 0) runAccrualState
def runSettlementState := runStagePost (stopCashSettlement ctx stratAddr 0 0 0) runPullState
def runNetState := runStagePost (stopCashNet 0 0 0) runSettlementState
def runFinishState := runStagePost (stopCashFinish ctx 0 stratAddr 0 0 0 0) runNetState

theorem runEntry_check : runStageCheck stopNormalEntry stratAddr before = true := by decide
theorem runPreparation_check : runStageCheck (stopNormalPreparation ctx stratAddr)
    (⟨0, 0, 0, 0, false⟩ : StopPreparationPacket) runEntryState = true := by decide
theorem runAccrual_check : runStageCheck (stopNormalAccrual ctx stratAddr 0 0)
    (0, 0) runPreparationState = true := by decide
theorem runPull_check : runStageCheck (stopNormalPull ctx 0 0) () runAccrualState = true := by decide
theorem runSettlement_check : runStageCheck (stopCashSettlement ctx stratAddr 0 0 0)
    0 runPullState = true := by decide
theorem runNet_check : runStageCheck (stopCashNet 0 0 0) (0, 0) runSettlementState = true := by decide
theorem runFinish_check : runStageCheck (stopCashFinish ctx 0 stratAddr 0 0 0 0)
    () runNetState = true := by decide

theorem runAccrual_pb0 : runAccrualState.readSlot Cdo.IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide

/-- The generated normal cash stop succeeds end-to-end at this wired deployment.
Every stage runs at the actual post-state of its predecessor. -/
theorem before_normal_run : IdleCDOEpochVariant._stopEpoch ctx 0 0 0 before =
    .success () runFinishState := by
  rw [stopEpoch_segments, stopS0_normal_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, runEntryState, runStage_success runEntry_check, ?_⟩
  rw [stopS1_normal_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 0, 0, 0, false⟩, runPreparationState, runStage_success runPreparation_check, ?_⟩
  dsimp only
  rw [stopS2_cash_factor]
  apply bindM_success.mpr
  refine ⟨(0, 0), runAccrualState, runStage_success runAccrual_check, ?_⟩
  dsimp only
  apply stopS3_pb0_of_pull runAccrual_pb0 (runStage_success runPull_check)
  rw [stopS5_cash_settlement_factor]
  apply bindM_success.mpr
  refine ⟨0, runSettlementState, runStage_success runSettlement_check, ?_⟩
  rw [stopS7_cash_factor]
  apply bindM_success.mpr
  exact ⟨(0, 0), runNetState, runStage_success runNet_check, runStage_success runFinish_check⟩


theorem public_nonvacuous : DeploymentWiring before ∧ LossPriceEpochs before ∧
    RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) ∧
    IdleCDOEpochVariant.stopEpoch ctx 0 0 before = .success () runFinishState ∧
    LossPriceEpochs runFinishState := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) := pareto_refines _ _ _
  have h : IdleCDOEpochVariant.stopEpoch ctx 0 0 before = .success () runFinishState := by
    simpa only [IdleCDOEpochVariant.stopEpoch] using before_normal_run
  exact ⟨wiring,price,href,h,stopEpoch_preserves_LossPriceEpochs ctx 0 0 wiring price href h⟩

def durationTail : Contract Unit := do
  let d ← getStorage IdleCDOEpochVariant.defaulted
  if (0 : Uint256) != 1 && d == 0 then
    let b ← getStorage IdleCDOEpochVariant.bufferPeriod
    IdleCDOEpochVariant.setEpochParams 1 b
    IdleCDOEpochVariant._setScaledApr ctx 0
  else
    Verity.pure ()
  IdleCDOEpochVariant._afterStopEpochWithDuration

def durationAfter := runStagePost durationTail runFinishState

theorem duration_success : IdleCDOEpochVariant.stopEpochWithDuration ctx 0 0 1 0 before =
    .success () durationAfter := by
  unfold IdleCDOEpochVariant.stopEpochWithDuration
  apply bindM_success.mpr
  refine ⟨(),runFinishState,before_normal_run,?_⟩
  exact runStage_success (by decide +kernel : runStageCheck durationTail () runFinishState = true)

theorem duration_nonvacuous : DeploymentWiring before ∧ LossPriceEpochs before ∧
    RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) ∧
    IdleCDOEpochVariant.stopEpochWithDuration ctx 0 0 1 0 before = .success () durationAfter ∧
    LossPriceEpochs durationAfter := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) := pareto_refines _ _ _
  exact ⟨wiring,price,href,duration_success,
    stopEpochWithDuration_preserves_LossPriceEpochs ctx 0 0 1 0 wiring price href duration_success⟩

end LossStopFullWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
