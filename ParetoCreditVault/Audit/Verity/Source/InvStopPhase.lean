import ParetoCreditVault.Audit.Verity.Source.InvStopWords
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStopFull
import ParetoCreditVault.Audit.Verity.Source.InvariantLossStopFull
import ParetoCreditVault.Audit.Verity.Source.InvariantStopZeroEndCE

/-! I-a stop: DefaultPhase on every stopEpoch / stopEpochWithDuration branch.

The default catch arm writes `defaulted = 1` and keeps the end date; the
non-default tails never write `defaulted`. Before the try/catch nothing writes
either word. `stopS0_de_post` states that the successful generated stop
establishes `defaulted != 0 -> epochEndDate != 0` from an entry with
`defaulted = 0`, nonzero end date and `isProgrammableBorrower = 0`. -/

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def DEPre (s : ContractState) : Prop :=
  s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 ∧
  s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 ∧
  s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0

def DEPost (t : ContractState) : Prop :=
  t.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 →
    t.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0

def deFrm : Frm where
  R := StopWords OwnDE
  I := DEPre
  refl := (stopWordsFrm OwnDE).refl
  trans := (stopWordsFrm OwnDE).trans

theorem de_of {α : Type} {c : Contract α} (h : Hoare (stopWordsFrm OwnDE) c) : Hoare deFrm c := by
  intro s v t hi hc
  have hr := (h s v t trivial hc).1
  refine ⟨hr, ?_, ?_, ?_⟩
  · rw [hr.own _ (by unfold OwnDE; decide)]; exact hi.1
  · rw [hr.own _ (by unfold OwnDE; decide)]; exact hi.2.1
  · rw [hr.own _ (by unfold OwnDE; decide)]; exact hi.2.2

/-- Any continuation that keeps the default flag keeps the entry value 0. -/
theorem de_keep_post {α : Type} {c : Contract α} (h : Hoare (stopWordsFrm OwnD) c) :
    StopPost deFrm DEPost c := by
  intro s v t hi hc hd
  have hr := (h s v t trivial hc).1
  exact absurd (by rw [hr.own _ (by unfold OwnD; decide)]; exact hi.1) hd

theorem de_handler_post (ctx : Contracts.ExecutableCallContext) (funds : Uint256) :
    StopPost deFrm DEPost (IdleCDOEpochVariant._handleBorrowerDefault ctx funds) := by
  intro s v t hi h _
  cases v
  rw [handleBorrowerDefault_endDate_frame hi.2.2 h]
  exact hi.2.1

theorem de_post_pb0 {β : Type} {k : Uint256 → Contract β}
    (hk : StopPost deFrm DEPost (k 0)) :
    StopPost deFrm DEPost (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>= k) := by
  intro s v t hi h
  obtain ⟨a, u, hg, hk'⟩ := bindM_success.mp h
  obtain ⟨rfl, rfl⟩ := getStorage_inv hg
  rw [hi.2.2] at hk'
  exact hk _ _ _ hi hk'

elab "de_post_structural" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``StopPost do throwError "not post"
  let c := target.getAppArgs.back!.consumeMData
  let h := c.getAppFn
  if h.isConstOf ``Bind.bind || h.isConstOf ``Verity.bind then
    let bound := c.getAppArgs[c.getAppArgs.size - 2]!.consumeMData
    if bound.getAppFn.isConstOf ``getStorage then
      if ← isDefEq bound.getAppArgs.back! (← elabTerm (← `(IdleCDOEpochVariant.isProgrammableBorrower)) none) then
        evalTactic (← `(tactic| refine de_post_pb0 ?_; simp -zeta only [bne_self_eq_false,Bool.false_eq_true,Bool.and_false,Bool.false_and,Bool.and_true,Bool.true_and,↓reduceIte]))
      else evalTactic (← `(tactic| post_structural))
    else evalTactic (← `(tactic| post_structural))
  else if h.isConstOf ``ite then
    evalTactic (← `(tactic| post_structural))
  else if h.isConstOf ``Contract.tryWith then
    evalTactic (← `(tactic| refine StopPost.attempt ?_ (fun _ => ?_) (fun _ => ?_)))
  else throwError "not structural"

elab "de_post_handler" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``StopPost do throwError "not post"
  unless target.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``IdleCDOEpochVariant._handleBorrowerDefault do
    throwError "not handler"
  evalTactic (← `(tactic| exact de_handler_post _ _))

set_option maxHeartbeats 16000000 in
theorem stopS0_de_post (x : Contracts.ExecutableCallContext) (apr interest loss : Uint256) :
    StopPost deFrm DEPost (stopS0 x apr interest loss) := by
  simp -zeta only [stopS0, stopS1, stopS2, stopS3, stopS4]
  repeat' (first
    | de_post_handler
    | de_post_structural
    | post_zeta_scalar
    | post_guarded_jp
    | apply_assumption
    | (refine de_of ?_; stop_words_solve; done)
    | (refine de_keep_post ?_; stop_words_solve; done))

theorem stopEpoch_de_post (ctx : Contracts.ExecutableCallContext) (apr interest loss : Uint256)
    {s t : ContractState} (hi : DEPre s)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t) : DEPost t :=
  stopS0_de_post ctx apr interest loss s () t hi (by simpa only [← stopEpoch_segments] using h)

/-- The whole generated stop keeps every foreign stop word, in particular the
strategy finalization word. -/
theorem stopEpoch_stopWords (ctx : Contracts.ExecutableCallContext) (apr interest loss : Uint256) :
    Hoare (stopWordsFrm OwnPb) (IdleCDOEpochVariant._stopEpoch ctx apr interest loss) := by
  stop_words_solve

theorem setScaledApr_stopWords (ctx : Contracts.ExecutableCallContext) (apr : Uint256) :
    Hoare (stopWordsFrm OwnDE) (IdleCDOEpochVariant._setScaledApr ctx apr) := by
  stop_words_solve

end ParetoCreditVault.Audit.Verity.Source.Invariant
