import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStopBoundary
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCompose

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- A successful generated computation establishes a postcondition. The
invariant is used only at entry; prefix frames transport it to continuations. -/
def StopPost (F : Frm) (Q : ContractState → Prop) {α : Type} (c : Contract α) : Prop :=
  ∀ s v t, F.I s → c s = .success v t → Q t

namespace StopPost
variable {F : Frm} {Q : ContractState → Prop}
theorem bind {α β : Type} {m : Contract α} {k : α → Contract β}
    (hm : Hoare F m) (hk : ∀ v, StopPost F Q (k v)) : StopPost F Q (m >>= k) := by
  intro s v t hi h
  obtain ⟨a, u, hm', hk'⟩ := bindM_success.mp h
  exact hk a u v t (hm s a u hi hm').2 hk'
theorem branch {α : Type} {c : Prop} [Decidable c] {a b : Contract α}
    (ha : StopPost F Q a) (hb : StopPost F Q b) : StopPost F Q (if c then a else b) := by
  split <;> assumption
theorem jp1 {A β γ : Type} {j : A → Contract β} {c : Contract γ}
    (hj : ∀ a, StopPost F Q (j a))
    (hc : (∀ a, StopPost F Q (j a)) → StopPost F Q c) : StopPost F Q c := hc hj
theorem jp2 {A B β γ : Type} {j : A → B → Contract β} {c : Contract γ}
    (hj : ∀ a b, StopPost F Q (j a b))
    (hc : (∀ a b, StopPost F Q (j a b)) → StopPost F Q c) : StopPost F Q c := hc hj
theorem jp3 {A B C β γ : Type} {j : A → B → C → Contract β} {c : Contract γ}
    (hj : ∀ a b d, StopPost F Q (j a b d))
    (hc : (∀ a b d, StopPost F Q (j a b d)) → StopPost F Q c) : StopPost F Q c := hc hj
theorem jp4 {A B C D β γ : Type} {j : A → B → C → D → Contract β} {c : Contract γ}
    (hj : ∀ a b d e, StopPost F Q (j a b d e))
    (hc : (∀ a b d e, StopPost F Q (j a b d e)) → StopPost F Q c) : StopPost F Q c := hc hj
theorem jp5 {A B C D E β γ : Type} {j : A → B → C → D → E → Contract β} {c : Contract γ}
    (hj : ∀ a b d e f, StopPost F Q (j a b d e f))
    (hc : (∀ a b d e f, StopPost F Q (j a b d e f)) → StopPost F Q c) : StopPost F Q c := hc hj
theorem bindAddr {β : Type} (f : StorageSlot Address) {k : Address → Contract β}
    (hk : ∀ a, (∃ s, F.I s ∧ a = s.readAddrSlot f.slot) → StopPost F Q (k a)) :
    StopPost F Q (getStorageAddr f >>= k) := by
  intro s v t hi h
  obtain ⟨a, u, h1, h2⟩ := bindM_success.mp h
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h1
  exact hk _ ⟨_, hi, rfl⟩ _ v t hi h2

theorem attempt {α : Type} {att : Contract α} {ok : α → Contract Unit}
    {fail : String → Contract Unit} (ha : Hoare F att)
    (ho : ∀ v, StopPost F Q (ok v)) (hf : ∀ msg, StopPost F Q (fail msg)) :
    StopPost F Q (Contract.tryWith att ok fail) := by
  intro s v t hi h
  rcases tryWith_success.mp h with ⟨a, u, h1, h2⟩ | ⟨msg, u, h1, h2⟩
  · exact ho a u v t (ha s a u hi h1).2 h2
  · exact hf msg s v t hi h2

end StopPost

def EpochStopped (s : ContractState) : Prop :=
  s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0

def runningKeep (n : Nat) : Prop := n = IdleCDOEpochVariant.isEpochRunning.slot

/-- Once the generated writer clears running, a frame on the remaining
continuation proves the stopped postcondition. -/
theorem StopPost.clearRunning {strat tok aa : Address} {α : Type} {k : Unit → Contract α}
    (hk : Hoare (stopFrm strat tok aa runningKeep) (k ())) :
    StopPost (stopFrm strat tok aa stopKeep) EpochStopped
      (setStorage IdleCDOEpochVariant.isEpochRunning 0 >>= k) := by
  intro s v t hi h
  obtain ⟨a, u, hw, ht⟩ := bindM_success.mp h
  cases a
  have hu := setStorage_inv hw
  subst u
  have hi' := (stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
    IdleCDOEpochVariant.isEpochRunning.slot 0 (by unfold stopKeep; decide) (by decide) s hi).2
  have hr := (hk _ v t hi' ht).1
  unfold EpochStopped
  rw [hr.keep_eq _ (Or.inl rfl)]
  simp [ContractState.readSlot, ContractState.storage, ContractState.writeSlot]

/-- The loss burn is a strategy hop, so it preserves every CDO scalar. -/
theorem stop_burn_running_frame {strat tok aa : Address}
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (a : Address)
    (ha : ∃ s, (stopFrm strat tok aa runningKeep).I s ∧ a = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa runningKeep)
      (IdleCDOEpochVariant._strategyBurnStrategyTokens ctx a amount) := by
  simp -zeta only [IdleCDOEpochVariant._strategyBurnStrategyTokens]
  exact stop_hop_strategy ha (fun x => StepsStrategy.burnStrategyTokens_frame x amount)

theorem stop_force_running_frame {strat tok aa : Address} (ctx : Contracts.ExecutableCallContext) :
    Hoare (stopFrm strat tok aa runningKeep) (IdleCDOEpochVariant._forceUpdateAccounting ctx) := by
  apply stop_of_cdo
  apply cdoFrm_mono (keep := FinalizeCdoKeep)
  · intro n hn
    subst n
    unfold FinalizeCdoKeep
    decide
  · exact _forceUpdateAccounting_frame strat tok ctx

theorem stop_unpause_running_frame {strat tok aa : Address} :
    Hoare (stopFrm strat tok aa runningKeep) IdleCDOEpochVariant._unpause := by
  simp -zeta only [IdleCDOEpochVariant._unpause, IdleCDOEpochVariant._msgSender, Contracts.emit]
  repeat' (first
    | (apply stop_writeSlot <;> first | (unfold runningKeep; decide) | decide)
    | exact stop_withEvent
    | apply_assumption
    | hoare_jp
    | hoare_step)

theorem stop_post_pb0 {strat tok aa : Address} {β : Type} {k : Uint256 → Contract β}
    (hk : StopPost (stopFrm strat tok aa stopKeep) EpochStopped (k 0)) :
    StopPost (stopFrm strat tok aa stopKeep) EpochStopped
      (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>= k) := by
  intro s v t hi h
  obtain ⟨a, u, h1, h2⟩ := bindM_success.mp h
  obtain ⟨rfl, e⟩ := getStorage_inv h1
  subst u
  rw [show s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 from hi.base.pb0] at h2
  exact hk s v t hi h2

theorem stop_default_stopped {strat tok aa : Address}
    (ctx : Contracts.ExecutableCallContext) (funds : Uint256) :
    StopPost (stopFrm strat tok aa stopKeep) EpochStopped
      (IdleCDOEpochVariant._handleBorrowerDefault ctx funds) := by
  intro s v t hi h
  cases v
  exact handleBorrowerDefault_stopped h

open Lean Meta Elab Tactic
elab "post_zeta_scalar" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``StopPost do throwError "not StopPost"
  let args := target.getAppArgs
  let c := args.back!.consumeMData
  unless c.isLet do throwError "no scalar let"
  let vt ← whnf (← inferType c.letValue!)
  if vt.isForall then throwError "function let"
  let newC := c.letBody!.instantiate1 c.letValue!
  let newT := mkAppN target.getAppFn (args.set! (args.size - 1) newC)
  let goal ← getMainGoal
  let goal ← goal.replaceTargetDefEq newT
  replaceMainGoal [goal]
elab "post_extract_top" : tactic => withMainContext do
  let target ← getMainTarget
  let args := target.getAppArgs
  let c := args.back!.consumeMData
  unless c.isLet do throwError "no join"
  let goal ← getMainGoal
  let goal ← goal.define `jp c.letType! c.letValue!
  let (jp, goal) ← goal.intro1P
  let newC := c.letBody!.instantiate1 (mkFVar jp)
  let newT := mkAppN target.getAppFn (args.set! (args.size - 1) newC)
  let goal ← goal.withContext (goal.replaceTargetDefEq newT)
  replaceMainGoal [goal]
set_option hygiene false in
macro "post_jp_strict" : tactic => `(tactic| (post_extract_top; first
  | (refine StopPost.jp1 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _; dsimp -zeta only [jp])))
  | (refine StopPost.jp2 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _; dsimp -zeta only [jp])))
  | (refine StopPost.jp3 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _ _; dsimp -zeta only [jp])))
  | (refine StopPost.jp4 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _ _ _; dsimp -zeta only [jp])))
  | (refine StopPost.jp5 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _ _ _ _; dsimp -zeta only [jp])))))
elab "post_guarded_jp" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``StopPost do throwError "not StopPost"
  let c := target.getAppArgs.back!.consumeMData
  unless c.isLet do throwError "no join"
  let t ← inferType c.letValue!
  unless t.isForall do throwError "scalar let"
  evalTactic (← `(tactic| post_jp_strict))

private partial def postHead (e : Expr) : Expr :=
  match e with
  | .app f _ => postHead f
  | .mdata _ a => postHead a
  | _ => e
elab "post_structural" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``StopPost do throwError "not StopPost"
  let c := target.getAppArgs.back!.consumeMData
  let h := postHead c
  unless h.isConst do throwError "not application"
  if h.constName! == ``Bind.bind || h.constName! == ``Verity.bind then
    let bound := c.getAppArgs[c.getAppArgs.size - 2]!
    if (postHead bound).isConstOf ``Verity.getStorageAddr then
      evalTactic (← `(tactic| refine StopPost.bindAddr _ (fun a ha => ?_)))
    else
      let bt ← inferType bound
      if bt.getAppArgs.size > 0 && bt.getAppArgs.back!.getAppFn.isConstOf ``Prod then
        evalTactic (← `(tactic| refine StopPost.bind ?_ (fun ⟨p, q⟩ => ?_)))
      else
        evalTactic (← `(tactic| refine StopPost.bind ?_ (fun _ => ?_)))
  else if h.constName! == ``ite then
    evalTactic (← `(tactic| refine StopPost.branch ?_ ?_))
  else throwError "not structural"

theorem stopS7_stopped {strat tok aa : Address}
    (ctx : Contracts.ExecutableCallContext) (apr : Uint256) (closing : Bool)
    (pending expected borrowed gross : Uint256) (minting : Bool) (loss fees : Uint256) :
    StopPost (stopFrm strat tok aa stopKeep) EpochStopped
      (stopS7 ctx apr closing strat pending expected borrowed gross minting loss fees) := by
  intro s v t hi hs
  have ha : ∃ q, (stopFrm strat tok aa stopKeep).I q ∧ strat = q.readAddrSlot strategySlot :=
    ⟨s, hi, hi.base.strat_eq.symm⟩
  have hp : StopPost (stopFrm strat tok aa stopKeep) EpochStopped
      (stopS7 ctx apr closing strat pending expected borrowed gross minting loss fees) := by
    simp -zeta only [stopS7]
    repeat' (first
      | apply StopPost.clearRunning
      | post_zeta_scalar
      | post_guarded_jp
      | post_structural
      | stop_zeta_scalar
      | stop_guarded_jp
      | stop_structural
      | exact stop_depositInStrategy_frame _ _
      | exact stop_getUnscaledApr_frame _
      | exact stop_of_cdo (stopEpoch_setScaledApr_frame _ _ _ _ _)
      | exact stop_unpause_running_frame
      | exact stop_burn_running_frame _ _ _ ha
      | exact stop_force_running_frame _
      | (apply stop_writeSlot <;> first | (unfold runningKeep; decide) | decide)
      | stop_slot
      | apply_assumption
      | hoare_step)
  exact hp s v t hi hs
theorem stopS7_post_address {strat tok aa : Address}
    (ctx : Contracts.ExecutableCallContext) (apr : Uint256) (closing : Bool) (a : Address)
    (pending expected borrowed gross : Uint256) (minting : Bool) (loss fees : Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ a = s.readAddrSlot strategySlot) :
    StopPost (stopFrm strat tok aa stopKeep) EpochStopped
      (stopS7 ctx apr closing a pending expected borrowed gross minting loss fees) := by
  obtain ⟨q, hi, hq⟩ := ha
  have he : a = strat := hq.trans hi.base.strat_eq
  rw [he]
  exact stopS7_stopped ctx apr closing pending expected borrowed gross minting loss fees

theorem stopS6_stopped {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (_newApr : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_pendingWithdrawFees : Verity.Uint256)
    (_expectedInterest : Verity.Uint256)
    (_totBorrowed : Verity.Uint256)
    (_grossInterest : Verity.Uint256)
    (_mintInterest : Bool)
    (_lossAmount : Verity.Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ _strategy = s.readAddrSlot strategySlot) :
    StopPost (stopFrm strat tok aa stopKeep) EpochStopped (stopS6 x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _lossAmount) := by
  simp -zeta only [stopS6]
  repeat' (first
    | post_zeta_scalar
    | post_guarded_jp
    | post_structural
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS7_post_address; exact ha)
    | exact stop_updateAccounting_frame _
    | exact stop_of_cdo (stopEpoch_feeReceiverAmount_frame _ _ _ _)
    | exact stop_mintSharesAtCurrPrice_frame _ _ _ _ (by assumption)
    | exact stop_owner_frame
    | exact stop_getAARatio_frame _ _
    | exact stop_updateSplitRatio_frame _
    | exact stop_transferFeeUnderlyings_frame _ _
    | exact stop_performanceFee_frame _ _
    | stop_slot
    | apply_assumption
    | hoare_step)

theorem stopS5_stopped {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (_newApr : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_pendingWithdrawFees : Verity.Uint256)
    (_expectedInterest : Verity.Uint256)
    (_totBorrowed : Verity.Uint256)
    (_grossInterest : Verity.Uint256)
    (_mintInterest : Bool)
    (_pendingWithdraws : Verity.Uint256)
    (_lossAmount : Verity.Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : StopPost (stopFrm strat tok aa stopKeep) EpochStopped (stopS5 x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _pendingWithdraws _lossAmount 0) := by
  simp -zeta only [stopS5]
  simp -zeta only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  repeat' (first
    | post_zeta_scalar
    | post_guarded_jp
    | post_structural
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS6_stopped; exact ha)
    | exact stop_collect_frame _ _ _ ha
    | exact stop_transferFeeUnderlyings_frame _ _
    | exact stop_performanceFee_frame _ _
    | exact stop_transferUnderlyings_frame _ _ _
    | exact stop_mintStrategy_frame _ _ _ ha
    | stop_slot
    | apply_assumption
    | hoare_step)

theorem stopS4_stopped {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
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
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : StopPost (stopFrm strat tok aa stopKeep) EpochStopped (stopS4 x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _amountToPullFromBorrower _pendingWithdraws _lossAmount 0 toPull) := by
  simp -zeta only [stopS4]
  repeat' (first
    | post_zeta_scalar
    | post_guarded_jp
    | post_structural
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS5_stopped; exact ha)
    | exact stop_selfCall (stop_getFunds_frame _ _)
    | exact stop_default_stopped _ _
    | (refine StopPost.attempt ?_ (fun _ => ?_) (fun _ => ?_))
    | stop_slot
    | apply_assumption
    | hoare_step)

theorem stopS3_stopped {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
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
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : StopPost (stopFrm strat tok aa stopKeep) EpochStopped (stopS3 x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _amountToPullFromBorrower _pendingWithdraws _lossAmount) := by
  simp -zeta only [stopS3]
  apply stop_post_pb0
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  repeat' (first
    | post_zeta_scalar
    | post_guarded_jp
    | post_structural
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS4_stopped; exact ha)
    | stop_slot
    | apply_assumption
    | hoare_step)

theorem stopS2_stopped {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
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
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : StopPost (stopFrm strat tok aa stopKeep) EpochStopped (stopS2 x _newApr _lossAmount0 _isRequestingAllFunds _strategy _interest _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _amountToPullFromBorrower _pendingWithdraws y) := by
  simp -zeta only [stopS2]
  repeat' (first
    | post_zeta_scalar
    | post_guarded_jp
    | post_structural
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS3_stopped; exact ha)
    | exact stop_accrue_frame _
    | exact stop_preview_frame _ _ _
    | stop_slot
    | apply_assumption
    | hoare_step)

theorem stopS1_stopped {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (_newApr : Verity.Uint256)
    (_interest0 : Verity.Uint256)
    (_lossAmount0 : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_pendingWithdrawFees : Verity.Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : StopPost (stopFrm strat tok aa stopKeep) EpochStopped (stopS1 x _newApr _interest0 _lossAmount0 _isRequestingAllFunds _strategy _pendingWithdrawFees) := by
  simp -zeta only [stopS1]
  repeat' (first
    | post_zeta_scalar
    | post_guarded_jp
    | post_structural
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS2_stopped; exact ha)
    | exact stop_beforeStop_frame _
    | exact stop_skim_frame _
    | exact stop_isSingleTrancheFixedRate_frame _
    | exact stop_of_cdo (stopEpoch_resolveInterest_frame _ _ _ _)
    | exact stop_stratMaxApr_frame _
    | exact stop_of_cdo (stopEpoch_contractValue_frame _ _ _ _)
    | exact stop_stratApr0TotalPrincipal_frame _
    | exact stop_calcInterestWithApr_frame _ _
    | exact stop_prepareResolved_frame _ _ _ _ ha
    | exact stop_prepare_frame _ _ _ ha
    | exact stop_stratPending_frame _
    | exact stop_contractTokenBalance_frame _ _
    | exact stop_checkNotAllowed_frame _
    | stop_slot
    | apply_assumption
    | hoare_step)

theorem stopS0_stopped {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (_newApr : Verity.Uint256)
    (_interest0 : Verity.Uint256)
    (_lossAmount0 : Verity.Uint256)
    : StopPost (stopFrm strat tok aa stopKeep) EpochStopped (stopS0 x _newApr _interest0 _lossAmount0) := by
  simp -zeta only [stopS0]
  repeat' (first
    | post_zeta_scalar
    | post_guarded_jp
    | post_structural
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS1_stopped; assumption)
    | exact stop_authorize_frame
    | exact stop_mode_frame
    | exact stop_pendingInstant_frame
    | exact stop_isSingleTrancheFixedRate_frame _
    | exact stop_getUnscaledApr_frame _
    | exact stop_checkNotAllowed_frame _
    | stop_slot
    | apply_assumption
    | hoare_step)

theorem deployment_stopInv {s : ContractState} (hi : DeploymentWiring s) :
    StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
  ⟨deployment_cdoFrm hi stopKeep, hi.cdo.aa_eq, hi.cdo.ne_aa, hi.tranche_fresh.2.1⟩

/-- The complete generated internal stop establishes stopped in the existing
non-programmable stop wiring scope, on both success and catch continuations. -/
theorem full_stopEpoch_stopped {strat tok aa : Address}
    (ctx : Contracts.ExecutableCallContext) (apr interest loss : Uint256)
    {s t : ContractState} (hi : StopInv strat tok aa s)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t) :
    EpochStopped t := by
  rw [stopEpoch_segments] at h
  exact stopS0_stopped ctx apr interest loss s () t hi h

theorem stopEpoch_preserves_RunningEndDate {strat tok aa : Address}
    (ctx : Contracts.ExecutableCallContext) (apr interest : Uint256)
    {s t : ContractState} (hi : StopInv strat tok aa s)
    (h : IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success () t) :
    RunningEndDate t := by
  apply RunningEndDate.of_stopped
  exact full_stopEpoch_stopped ctx apr interest 0 hi (by simpa only [IdleCDOEpochVariant.stopEpoch] using h)

/-- The duration wrapper changes duration, buffer and APR after a successful
stop; its continuation keeps the cleared running flag. -/
theorem stopEpochWithDuration_preserves_RunningEndDate {strat tok aa : Address}
    (ctx : Contracts.ExecutableCallContext) (apr interest duration loss : Uint256)
    {s t : ContractState} (hi : StopInv strat tok aa s)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) :
    RunningEndDate t := by
  obtain ⟨u, hu, halt | hupdate⟩ := stopEpoch_duration_success ctx apr interest duration loss s t h
  all_goals have hstopped := full_stopEpoch_stopped ctx apr interest loss hi hu
  all_goals have hui := (stopS0_frame ctx apr interest loss s () u hi
    (by simpa only [← stopEpoch_segments] using hu)).2
  · obtain ⟨-, rfl⟩ := halt
    exact RunningEndDate.of_stopped hstopped
  · obtain ⟨-, rd, hscaled⟩ := hupdate
    have hzero := stop_withCallsRd (strat := strat) (tok := tok) (aa := aa) (keep := runningKeep)
      u u.calls rd hui
    have hfirst := stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := runningKeep)
      IdleCDOEpochVariant.epochDuration.slot duration (by unfold runningKeep; decide) (by decide)
      {u with returndata := rd} hzero.2
    have hsecond := stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := runningKeep)
      IdleCDOEpochVariant.bufferPeriod.slot (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot)
      (by unfold runningKeep; decide) (by decide)
      ({u with returndata := rd}.writeSlot IdleCDOEpochVariant.epochDuration.slot duration) hfirst.2
    have hr := (stop_of_cdo (aa := aa)
      (stopEpoch_setScaledApr_frame ctx strat tok runningKeep apr) _ () t hsecond.2 hscaled).1
    apply RunningEndDate.of_stopped
    rw [hr.keep_eq _ (Or.inl rfl)]
    simpa [EpochStopped, ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
      IdleCDOEpochVariant.bufferPeriod, IdleCDOEpochVariant.epochDuration,
      IdleCDOEpochVariant.isEpochRunning] using hstopped

theorem wired_stopEpoch_RunningEndDate (ctx : Contracts.ExecutableCallContext)
    (apr interest : Uint256) {s t : ContractState} (hi : DeploymentWiring s)
    (h : IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success () t) :
    RunningEndDate t := stopEpoch_preserves_RunningEndDate ctx apr interest (deployment_stopInv hi) h

theorem wired_duration_RunningEndDate (ctx : Contracts.ExecutableCallContext)
    (apr interest duration loss : Uint256) {s t : ContractState} (hi : DeploymentWiring s)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) :
    RunningEndDate t := stopEpochWithDuration_preserves_RunningEndDate ctx apr interest duration loss
      (deployment_stopInv hi) h

namespace FullStopWitness
open Steps.Witness
def tailBefore : ContractState := Interest1Stop.Episode.stopping
def tailAfter : ContractState := Interest1Stop.Episode.runPost
  (stopS7 ctx 0 false strat 0 0 0 0 false 0 0) tailBefore

theorem tail_inv : StopInv strat tok aa tailBefore := Interest1Stop.Episode.stop_inv

theorem tail_success : stopS7 ctx 0 false strat 0 0 0 0 false 0 0 tailBefore =
    .success () tailAfter := by
  have hok : okB ((stopS7 ctx 0 false strat 0 0 0 0 false 0 0).run tailBefore) = true := by
    decide +kernel
  obtain ⟨v, hv⟩ := Interest1Stop.Episode.runPost_success (stopS7 ctx 0 false strat 0 0 0 0 false 0 0) tailBefore hok
  cases v
  exact hv

theorem tail_nonvacuous : StopInv strat tok aa tailBefore ∧
    stopS7 ctx 0 false strat 0 0 0 0 false 0 0 tailBefore = .success () tailAfter ∧
    EpochStopped tailAfter :=
  ⟨tail_inv, tail_success, stopS7_stopped ctx 0 false 0 0 0 0 false 0 0
    tailBefore () tailAfter tail_inv tail_success⟩
theorem stop_nonvacuous : StopInv strat tok aa Interest1Stop.Episode.stopping ∧
    IdleCDOEpochVariant.stopEpoch ctx 0 0 Interest1Stop.Episode.stopping =
      .success () Interest1Stop.Episode.settled ∧
    RunningEndDate Interest1Stop.Episode.settled :=
  ⟨Interest1Stop.Episode.stop_inv, Interest1Stop.Episode.public_stop_success,
    stopEpoch_preserves_RunningEndDate ctx 0 0 Interest1Stop.Episode.stop_inv
      Interest1Stop.Episode.public_stop_success⟩

def durationAfter : ContractState := Interest1Stop.Episode.runPost
  (IdleCDOEpochVariant.stopEpochWithDuration ctx 0 0 1 0) Interest1Stop.Episode.stopping

theorem duration_success :
    IdleCDOEpochVariant.stopEpochWithDuration ctx 0 0 1 0 Interest1Stop.Episode.stopping =
      .success () durationAfter := by
  have hok : okB ((IdleCDOEpochVariant.stopEpochWithDuration ctx 0 0 1 0).run
    Interest1Stop.Episode.stopping) = true := by decide +kernel
  obtain ⟨v, hv⟩ := Interest1Stop.Episode.runPost_success _ _ hok
  cases v
  exact hv

theorem duration_nonvacuous : StopInv strat tok aa Interest1Stop.Episode.stopping ∧
    IdleCDOEpochVariant.stopEpochWithDuration ctx 0 0 1 0 Interest1Stop.Episode.stopping =
      .success () durationAfter ∧ RunningEndDate durationAfter :=
  ⟨Interest1Stop.Episode.stop_inv, duration_success,
    stopEpochWithDuration_preserves_RunningEndDate ctx 0 0 1 0 Interest1Stop.Episode.stop_inv
      duration_success⟩

def wiredBefore : ContractState := Interest1Stop.tickState EpochEndWitness.started 31537000 user

theorem wired_before : DeploymentWiring wiredBefore := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> decide +kernel
  all_goals decide +kernel

def wiredAfter : ContractState := Interest1Stop.Episode.runPost
  (IdleCDOEpochVariant.stopEpoch ctx 0 0) wiredBefore

theorem wired_success : IdleCDOEpochVariant.stopEpoch ctx 0 0 wiredBefore = .success () wiredAfter := by
  have hok : okB ((IdleCDOEpochVariant.stopEpoch ctx 0 0).run wiredBefore) = true := by decide +kernel
  obtain ⟨v, hv⟩ := Interest1Stop.Episode.runPost_success _ _ hok
  cases v
  exact hv

theorem wired_nonvacuous : DeploymentWiring wiredBefore ∧
    IdleCDOEpochVariant.stopEpoch ctx 0 0 wiredBefore = .success () wiredAfter ∧
    RunningEndDate wiredAfter :=
  ⟨wired_before, wired_success, wired_stopEpoch_RunningEndDate ctx 0 0 wired_before wired_success⟩

def wiredDurationAfter : ContractState := Interest1Stop.Episode.runPost
  (IdleCDOEpochVariant.stopEpochWithDuration ctx 0 0 1 0) wiredBefore

theorem wired_duration_success :
    IdleCDOEpochVariant.stopEpochWithDuration ctx 0 0 1 0 wiredBefore = .success () wiredDurationAfter := by
  have hok : okB ((IdleCDOEpochVariant.stopEpochWithDuration ctx 0 0 1 0).run wiredBefore) = true := by decide +kernel
  obtain ⟨v, hv⟩ := Interest1Stop.Episode.runPost_success _ _ hok
  cases v
  exact hv

theorem wired_duration_nonvacuous : DeploymentWiring wiredBefore ∧
    IdleCDOEpochVariant.stopEpochWithDuration ctx 0 0 1 0 wiredBefore = .success () wiredDurationAfter ∧
    RunningEndDate wiredDurationAfter :=
  ⟨wired_before, wired_duration_success,
    wired_duration_RunningEndDate ctx 0 0 1 0 wired_before wired_duration_success⟩

end FullStopWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
