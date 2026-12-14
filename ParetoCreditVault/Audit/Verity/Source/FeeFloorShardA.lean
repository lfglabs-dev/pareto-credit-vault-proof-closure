import ParetoCreditVault.Audit.Verity.Source.Pending
import ParetoCreditVault.Audit.Verity.Source.Interest1Start
import ParetoCreditVault.Audit.Verity.Source.Steps.Claims
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCompose

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ParetoCreditVault.Audit.Verity.Source.FeeFloorShardA

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.StepsStrategy
open ParetoCreditVault.Audit.Verity.Source.StepsCdo
open ParetoCreditVault.Audit.Verity.Source.Interest1Start
open ParetoCreditVault.Audit.Verity.Source.Interest1Stop

theorem epoch_owner_check_state {s t : ContractState} {v : Unit}
    (h : IdleCDOEpochVariant._checkOnlyOwner s = .success v t) : t = s := by
  simp only [IdleCDOEpochVariant._checkOnlyOwner, IdleCDOEpochVariant.owner,
    IdleCDOEpochVariant._checkNotAuthorized] at h
  vrun
  all_goals simp_all

theorem handleBorrowerDefault_stopped {ctx : Contracts.ExecutableCallContext}
    {funds : Uint256} {s t : ContractState}
    (h : IdleCDOEpochVariant._handleBorrowerDefault ctx funds s = .success () t) :
    t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 := by
  simp only [IdleCDOEpochVariant._handleBorrowerDefault] at h
  vrun
  all_goals simp [ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
    withEvent, withCallsRd, mapState]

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
    | stop_slot
    | apply_assumption
    | hoare_step)

private theorem stop_performance_charge_frame {strat tok aa : Address} (interest management : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._performanceFee interest management) := by
  apply stop_of_cdo
  simp -zeta only [IdleCDOEpochVariant._performanceFee]
  repeat' (first | hoare_jp | hoare_step)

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
    | exact stop_performance_charge_frame _ _
    | exact stop_collect_frame _ _ _ ha
    | exact stop_transferFeeUnderlyings_frame _ _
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

theorem full_stopEpoch_stopped {strat tok aa : Address}
    (ctx : Contracts.ExecutableCallContext) (apr interest loss : Uint256)
    {s t : ContractState} (hi : StopInv strat tok aa s)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t) :
    EpochStopped t := by
  rw [stopEpoch_segments] at h
  exact stopS0_stopped ctx apr interest loss s () t hi h

theorem feeFloorInv_of_stopped {s : ContractState}
    (h : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0) : FeeFloorInv s :=
  fun hrun => False.elim (hrun h)

def StartKeep (n : Nat) : Prop :=
  n = IdleCDOEpochVariant.expectedEpochInterest.slot ∨
  n = IdleCDOEpochVariant.pendingWithdrawFees.slot

def StartPost (strat tok : Address) {α : Type} (c : Contract α) : Prop :=
  ∀ s v t, (cdoFrm strat tok StartKeep).I s → c s = .success v t →
    (t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 ∨
      (t.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot =
        s.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot ∧
       t.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot =
        s.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot)) ∧
    t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot =
      s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot ∧
    t.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot =
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot

theorem StartPost.of_hoare {strat tok : Address} {α : Type} {c : Contract α}
    (hc : Hoare (cdoFrm strat tok (fun n =>
      n = IdleCDOEpochVariant.allowAAWithdrawRequest.slot ∨
      n = IdleCDOEpochVariant.allowBBWithdrawRequest.slot ∨
      n = IdleCDOEpochVariant.expectedEpochInterest.slot ∨
      n = IdleCDOEpochVariant.pendingWithdrawFees.slot)) c) :
    StartPost strat tok c := by
  intro s v t hI h
  obtain ⟨hR, -⟩ := hc s v t hI h
  exact ⟨Or.inr ⟨hR.keep_eq _ (Or.inl (Or.inl rfl)),
    hR.keep_eq _ (Or.inl (Or.inr (Or.inl rfl)))⟩,
    hR.keep_eq _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))),
    hR.keep_eq _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))⟩

theorem StartPost.bind {strat tok : Address} {α β : Type} {m : Contract α} {k : α → Contract β}
    (hm : Hoare (cdoFrm strat tok (fun n =>
      n = IdleCDOEpochVariant.allowAAWithdrawRequest.slot ∨
      n = IdleCDOEpochVariant.allowBBWithdrawRequest.slot ∨
      n = IdleCDOEpochVariant.expectedEpochInterest.slot ∨
      n = IdleCDOEpochVariant.pendingWithdrawFees.slot)) m)
    (hk : ∀ a, StartPost strat tok (k a)) :
    StartPost strat tok (m >>= k) := by
  intro s v t hI h
  obtain ⟨a, u, h1, h2⟩ := bindM_success.mp h
  obtain ⟨hR1, hIu⟩ := hm s a u hI h1
  obtain ⟨hab, hex, hpf⟩ := hk a u v t hIu h2
  refine ⟨?_, hex.trans (hR1.keep_eq _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))),
    hpf.trans (hR1.keep_eq _ (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))⟩
  rcases hab with hstop | ⟨haa, hbb⟩
  · exact Or.inl hstop
  · exact Or.inr ⟨haa.trans (hR1.keep_eq _ (Or.inl (Or.inl rfl))),
      hbb.trans (hR1.keep_eq _ (Or.inl (Or.inr (Or.inl rfl))))⟩

theorem StartPost.ite {strat tok : Address} {α : Type} {c : Prop} [Decidable c]
    {a b : Contract α} (ha : StartPost strat tok a) (hb : StartPost strat tok b) :
    StartPost strat tok (if c then a else b) := by
  split <;> assumption

theorem StartPost.tryWith {strat tok : Address} {α : Type} {att : Contract α}
    {ok : α → Contract Unit} {fail : String → Contract Unit}
    (ha : Hoare (cdoFrm strat tok (fun n =>
      n = IdleCDOEpochVariant.allowAAWithdrawRequest.slot ∨
      n = IdleCDOEpochVariant.allowBBWithdrawRequest.slot ∨
      n = IdleCDOEpochVariant.expectedEpochInterest.slot ∨
      n = IdleCDOEpochVariant.pendingWithdrawFees.slot)) att)
    (hok : ∀ a, StartPost strat tok (ok a))
    (hf : ∀ msg, StartPost strat tok (fail msg)) :
    StartPost strat tok (Contract.tryWith att ok fail) := by
  intro s v t hI h
  rcases tryWith_success.mp h with ⟨a, u, h1, h2⟩ | ⟨msg, u, h1, h2⟩
  · obtain ⟨hR1, hIu⟩ := ha s a u hI h1
    obtain ⟨hab, hex, hpf⟩ := hok a u v t hIu h2
    refine ⟨?_, hex.trans (hR1.keep_eq _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))),
      hpf.trans (hR1.keep_eq _ (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))⟩
    rcases hab with hstop | ⟨haa, hbb⟩
    · exact Or.inl hstop
    · exact Or.inr ⟨haa.trans (hR1.keep_eq _ (Or.inl (Or.inl rfl))),
        hbb.trans (hR1.keep_eq _ (Or.inl (Or.inr (Or.inl rfl))))⟩
  · exact hf msg s v t hI h2

theorem StartPost.handleBorrowerDefault {strat tok : Address}
    (ctx : Contracts.ExecutableCallContext) (funds : Uint256) :
    StartPost strat tok (IdleCDOEpochVariant._handleBorrowerDefault ctx funds) := by
  intro s v t hI h
  cases v
  have hstop := handleBorrowerDefault_stopped h
  have hhoare : Hoare (cdoFrm strat tok StartKeep)
      (IdleCDOEpochVariant._handleBorrowerDefault ctx funds) := by
    simp only [IdleCDOEpochVariant._handleBorrowerDefault, IdleCDOEpochVariant.paused,
      IdleCDOEpochVariant._pause, IdleCDOEpochVariant._msgSender]
    repeat' (first
      | (refine bind_pb0 ?_; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
      | exact cdo_writeSlot _ _ (by unfold StartKeep; decide) (by decide)
      | exact cdo_withEvent
      | hoare_step)
  obtain ⟨hR, -⟩ := hhoare s () t hI h
  exact ⟨Or.inl hstop, hR.keep_eq _ (Or.inl (Or.inl rfl)), hR.keep_eq _ (Or.inl (Or.inr rfl))⟩

theorem StartPost.startEpochProgrammableBorrower {strat tok : Address}
    (ctx : Contracts.ExecutableCallContext) (pw : Uint256) :
    StartPost strat tok (IdleCDOEpochVariant._startEpochProgrammableBorrower ctx pw) := by
  apply StartPost.of_hoare
  simp only [IdleCDOEpochVariant._startEpochProgrammableBorrower]
  refine bind_pb0 ?_
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  hoare_step

theorem StartPost.apply' {strat tok : Address} {α : Type} {c : Contract α}
    {s t : ContractState} {v : α}
    (hp : StartPost strat tok c) (hI : CdoInv strat tok s) (h : c s = .success v t) :
    (t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 ∨
      (t.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot =
        s.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot ∧
       t.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot =
        s.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot)) ∧
    t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot =
      s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot ∧
    t.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot =
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot :=
  hp s v t hI h

end ParetoCreditVault.Audit.Verity.Source.FeeFloorShardA

namespace ParetoCreditVault.Audit.Verity.Source

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.StepsStrategy
open ParetoCreditVault.Audit.Verity.Source.StepsCdo
open ParetoCreditVault.Audit.Verity.Source.Interest1Start
open ParetoCreditVault.Audit.Verity.Source.Interest1Stop
open ParetoCreditVault.Audit.Verity.Source.FeeFloorShardA

theorem feeFloorPreserve_proved : Pending.FeeFloorPreserve := by
  intro α ctx s t value entry hhoare hff h
  obtain ⟨hR, -⟩ := hhoare s value t trivial h
  have hrun : t.readSlot IdleCDOEpochVariant.isEpochRunning.slot =
      s.readSlot IdleCDOEpochVariant.isEpochRunning.slot :=
    hR _ (Or.inl rfl)
  have haa : t.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot =
      s.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot :=
    hR _ (Or.inr (Or.inl rfl))
  have hbb : t.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot =
      s.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot :=
    hR _ (Or.inr (Or.inr (Or.inl rfl)))
  have hpf : t.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot =
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot :=
    hR _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hex : t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot =
      s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot :=
    hR _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨?_, hex⟩
  intro hrun_t
  rw [hrun] at hrun_t
  obtain ⟨haa_s, hbb_s, hle_s⟩ := hff hrun_t
  rw [haa, hbb, hpf, hex]
  exact ⟨haa_s, hbb_s, hle_s⟩

theorem feeFloorRestore_proved : Pending.FeeFloorRestore := by
  intro s t hff h
  simp only [IdleCDOEpochVariant.restoreOperations] at h
  peel g q hg
  have he := epoch_owner_check_state hg
  subst q
  simp only [IdleCDOEpochVariant.paused, IdleCDOEpochVariant._unpause,
    IdleCDOEpochVariant._msgSender, if_true] at h
  vrun
  all_goals
    simp_all [FeeFloorInv, expectedEpochInterestSlot,
      ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
      withEvent, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.skipDefaultCheck,
      IdleCDOEpochVariant.allowAAWithdrawRequest, IdleCDOEpochVariant.allowBBWithdrawRequest,
      IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.pendingWithdrawFees,
      IdleCDOEpochVariant.expectedEpochInterest]
  all_goals
    have hj := stopUnpause_success hs
    simp_all [FeeFloorInv, expectedEpochInterestSlot,
      ContractState.readSlot, ContractState.storage, hj.sw,
      ContractState.writeSlot, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.skipDefaultCheck,
      IdleCDOEpochVariant.allowAAWithdrawRequest, IdleCDOEpochVariant.allowBBWithdrawRequest,
      IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.pendingWithdrawFees,
      IdleCDOEpochVariant.expectedEpochInterest]

theorem feeFloorDefault_proved : Pending.FeeFloorDefault := by
  intro ctx amount s t h
  exact feeFloorInv_of_stopped (handleBorrowerDefault_stopped h)

theorem feeFloorStop_proved : Pending.FeeFloorStop := by
  intro ctx strat tok aa apr interest loss s t hi h
  exact feeFloorInv_of_stopped (full_stopEpoch_stopped ctx apr interest loss hi h)

set_option maxHeartbeats 8000000 in
theorem feeFloorStart_proved : Pending.FeeFloorStart := by
  intro ctx s s' hne_s hne_t hts hpb hw h
  simp only [IdleCDOEpochVariant.startEpoch] at h
  peel u1 s1 h1
  obtain ⟨⟨e1w, e1t⟩, -⟩ := Hoare.apply' checkOnlyOwnerOrManager_eq trivial h1
  peel ed s2 h2
  obtain ⟨rfl, e⟩ := getStorage_inv h2; subst s2
  peel df s3 h3
  obtain ⟨rfl, e⟩ := getStorage_inv h3; subst s3
  split at h
  · peel u s4 h4
    exact absurd h4 revertCustomError_not_success
  peel now s4 h4
  obtain ⟨rfl, e⟩ := blockTimestamp_inv h4; subst s4
  peel ee s5 h5
  obtain ⟨rfl, e⟩ := getStorage_inv h5; subst s5
  peel bp s6 h6
  obtain ⟨rfl, e⟩ := getStorage_inv h6; subst s6
  peel be s7 h7
  obtain ⟨hbe, e⟩ := addU_success.mp h7; subst s7
  peel u2 s8 h8
  obtain ⟨hna, e⟩ := checkNotAllowed_inv h8; subst s8
  repeat peelu
  peel u3 s9 h9
  obtain ⟨⟨e9w, e9t⟩, -⟩ := Hoare.apply' checkProgrammableBorrowerMode_eq trivial h9
  have ea : ∀ n, s9.readAddrSlot n = s.readAddrSlot n := fun n => by
    show wordToAddress _ = wordToAddress _; rw [e9w, e1w]
  have et9 : s9.thisAddress = s.thisAddress := e9t.trans e1t
  peel u4 s10 h10
  let strat := s.readAddrSlot IdleCDOEpochVariant.strategy.slot
  let tok := s.readAddrSlot IdleCDOEpochVariant.token.slot
  have hi9 : CdoInv strat tok s9 := {
    strat_eq := ea _
    tok_eq := ea _
    this_ne_strat := by rw [et9]; exact hne_s
    this_ne_tok := by rw [et9]; exact hne_t
    tok_ne_strat := hts
    wired := by unfold StratWired; rw [e9w, e1w, et9]; exact hw
    pb0 := by change s9.storageWords _ = 0; rw [e9w, e1w]; exact hpb }
  have ⟨_, hi10⟩ := _skimDonatedAssets_frame strat tok stopAccountingKeep ctx _ _ _ hi9 h10
  peel accounting sa ha
  have hIa : CdoInv strat tok sa :=
    (stopEpoch_updateAccounting_frame ctx strat tok _ _ _ hi10 ha).2
  peel openingFees so0 ho0
  obtain ⟨hopening, ho0state⟩ := getStorage_inv ho0
  subst so0
  peel openingWrite so1 ho1
  have ho1state := setStorage_inv ho1
  subst so1
  peel u5 s11 h11
  have e11 := setStorage_inv h11; subst s11
  peel u6 s12 h12
  obtain ⟨e12w, e12t⟩ := pause_inv h12
  peel u7 s13 h13
  have e13 := setStorage_inv h13; subst s13
  peel u8 s14 h14
  have e14 := setStorage_inv h14; subst s14
  peel st s15 h15
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h15; subst s15
  peel cv s16 h16
  obtain ⟨⟨e16w, e16t⟩, -⟩ := Hoare.apply' (getContractValue_eq ctx) trivial h16
  have w16 : ∀ k, k ≠ .slot IdleCDOEpochVariant.isEpochRunning.slot → k ≠ .slot IdleCDOEpochVariant._paused.slot → k ≠ .slot IdleCDOEpochVariant.allowAAWithdrawRequest.slot → k ≠ .slot IdleCDOEpochVariant.allowBBWithdrawRequest.slot → k ≠ .slot IdleCDOEpochVariant.openingUnclaimedFees.slot →
      s16.storageWords k = sa.storageWords k := by
    intro k k1 k2 k3 k4 k5
    rw [e16w]
    simp only [ContractState.writeSlot]
    rw [if_neg (by simpa using k4), if_neg (by simpa using k3), e12w]
    simp only [ContractState.writeSlot]
    rw [if_neg (by simpa using k2), if_neg (by simpa using k1), if_neg (by simpa using k5)]
  have a16 : ∀ n, s16.readAddrSlot n = sa.readAddrSlot n := fun n => by
    show wordToAddress _ = wordToAddress _
    rw [w16 (.addr n) (by simp) (by simp) (by simp) (by simp) (by simp)]
  have t16 : s16.thisAddress = sa.thisAddress := by
    rw [e16t]; exact e12t
  have haa16 : s16.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot = 0 := by
    unfold ContractState.readSlot ContractState.storage
    rw [e16w]
    simp [ContractState.writeSlot, IdleCDOEpochVariant.allowAAWithdrawRequest,
      IdleCDOEpochVariant.allowBBWithdrawRequest]
  have hbb16 : s16.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0 := by
    unfold ContractState.readSlot ContractState.storage
    rw [e16w]
    simp [ContractState.writeSlot, IdleCDOEpochVariant.allowAAWithdrawRequest,
      IdleCDOEpochVariant.allowBBWithdrawRequest]
  clear h2 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14 h15
  peel ai s17 h17
  obtain ⟨e17, -, -⟩ := calcInterest_inv (by rw [a16, t16, hIa.strat_eq]; exact hIa.this_ne_strat) h17
  subst s17
  have r16 : ∀ n, n ≠ IdleCDOEpochVariant.isEpochRunning.slot → n ≠ IdleCDOEpochVariant._paused.slot →
      n ≠ IdleCDOEpochVariant.allowAAWithdrawRequest.slot → n ≠ IdleCDOEpochVariant.allowBBWithdrawRequest.slot →
      n ≠ IdleCDOEpochVariant.openingUnclaimedFees.slot →
      s16.readSlot n = sa.readSlot n := fun n n1 n2 n3 n4 n5 =>
    w16 (.slot n) (by simpa using n1) (by simpa using n2) (by simpa using n3) (by simpa using n4) (by simpa using n5)
  peel avail s18 h18
  obtain ⟨-, hs18⟩ := availableInterest_value h18
  subst s18
  peel pf s20 h20
  obtain ⟨rfl, e⟩ := getStorage_inv h20; subst s20
  peel ex s21 h21
  obtain ⟨hex, e⟩ := addU_success.mp h21; subst s21
  peel u9 s22 h22
  have e22 := setStorage_inv h22; subst s22
  peel u10 s23 h23
  have e23 := setStorage_inv h23; subst s23
  have a12 : ∀ n, s12.readAddrSlot n = sa.readAddrSlot n := fun n => by
    have := a16 n; rw [readAddrSlot_of_words e16w] at this; simpa [readAddrSlot_writeSlot] using this
  simp only [readAddrSlot_writeSlot, a12, hIa.strat_eq] at h
  have hpost := StartPost.apply'
    (strat := strat) (tok := tok)
    ?hc ?hI h
  case hI =>
    show CdoInv _ _ _
    have ws : ∀ k', s16.storageWords (.scoped strat.toNat k') =
        sa.storageWords (.scoped strat.toNat k') := fun k' =>
      w16 _ (by simp) (by simp) (by simp) (by simp) (by simp)
    exact {
      strat_eq := by simp only [readAddrSlot_writeSlot]; exact (a16 _).trans hIa.strat_eq
      tok_eq := by simp only [readAddrSlot_writeSlot]; exact (a16 _).trans hIa.tok_eq
      this_ne_strat := by show s16.thisAddress ≠ _; rw [t16]; exact hIa.this_ne_strat
      this_ne_tok := by show s16.thisAddress ≠ _; rw [t16]; exact hIa.this_ne_tok
      tok_ne_strat := hts
      wired := by
        unfold StratWired
        simp only [ContractState.writeSlot, StorageKey.scoped_ne_slot, beq_iff_eq, if_false]
        show (wordToAddress (s16.storageWords _)).toNat ≠ s16.thisAddress.toNat ∧
          (wordToAddress (s16.storageWords _)).toNat ≠ s16.thisAddress.toNat
        rw [ws, ws, t16]; exact hIa.wired
      pb0 := by
        rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide)]
        show s16.readSlot _ = 0
        rw [r16 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hIa.pb0 }
  case hc =>
    repeat' (first
      | exact StartPost.handleBorrowerDefault _ _
      | exact StartPost.startEpochProgrammableBorrower _ _
      | refine StartPost.tryWith ?_ (fun _ => ?_) (fun _ => ?_)
      | refine StartPost.ite ?_ ?_
      | refine StartPost.bind ?_ (fun _ => ?_))
    all_goals
      (try simp only [IdleCDOEpochVariant._strategyTotEpochDeposits, IdleCDOEpochVariant._strategySendInterestAndDeposits,
        IdleCDOEpochVariant._pendingInstant, IdleCDOEpochVariant._strategyPendingInstantWithdraws,
        IdleCDOEpochVariant._collectInstantWithdrawFunds,
        IdleCDOEpochVariant._contractTokenBalance, IdleCDOEpochVariant._strategyPendingWithdraws,
        IdleCDOEpochVariant._strategyCollectInstantWithdrawFunds, IdleCDOEpochVariant._transferUnderlyings,
        IdleCDOEpochVariant._safeTransfer, IdleCDOEpochVariant._strategyReserveDefaultRecovery,
        IdleCDOEpochVariant.sendFundsToBorrower, IdleCDOEpochVariant._borrower,
        IdleCDOEpochVariant._strategyBorrower, IdleCDOEpochVariant._checkNotAllowed,
        IdleCDOEpochVariant._startEpochProgrammableBorrower, if_true]);
      repeat' (first
        | exact cdo_hop_strategy (fun x => sendInterestAndDeposits_frame x _ _)
        | exact cdo_hop_strategy (fun x => collectInstantWithdrawFunds_frame x _ _)
        | (obtain ⟨s0, hi0, rfl⟩ := (by assumption : ∃ s, (cdoFrm strat tok _).I s ∧ _ = s.readAddrSlot IdleCDOEpochVariant.strategy.slot);
           rw [hi0.strat_eq]; exact cdo_hop_strategy (fun x => collectInstantWithdrawFunds_frame x _ _))
        | exact cdo_hop_strategy (fun x => reserveDefaultRecovery_frame x _)
        | exact cdo_hop_token (erc20_transfer_mapOnly _ _) ‹_›
        | (refine bind_pb0 ?_; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
        | refine cdo_selfCall ?_
        | exact cdo_writeSlot _ _ (by decide) (by decide)
        | exact cdo_withEvent
        | exact cdo_withCallsRd
        | exact cdo_viewRet
        | hoare_step)
  obtain ⟨hB, hex_end, hpf_end⟩ := hpost
  rcases hB with hstop | ⟨haa_end, hbb_end⟩
  · exact feeFloorInv_of_stopped hstop
  · intro _
    refine ⟨?_, ?_, ?_⟩
    · rw [haa_end, ContractState.readSlot_writeSlot_other _ (by decide),
          ContractState.readSlot_writeSlot_other _ (by decide)]
      exact haa16
    · rw [hbb_end, ContractState.readSlot_writeSlot_other _ (by decide),
          ContractState.readSlot_writeSlot_other _ (by decide)]
      exact hbb16
    · rw [hpf_end, hex_end,
          ContractState.readSlot_writeSlot_other _ (by decide),
          ContractState.readSlot_writeSlot_other _ (by decide),
          ContractState.readSlot_writeSlot_other _ (by decide),
          ContractState.readSlot_writeSlot_same]
      obtain ⟨hexv, -⟩ := safeAddU_some hex
      rw [hexv]
      exact Nat.le_add_right _ _

end ParetoCreditVault.Audit.Verity.Source
