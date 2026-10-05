import ParetoCreditVault.Audit.Verity.Source.InvariantEpochLifecycleScope

/-! I-a stop: a word frame for the phase observations touched by the stop paths.

`StopWord` lists the physical words that DefaultPhase reads across the stop
transaction: strategy finalization (slot 225 in the strategy world), CDO
`epochEndDate` (290), CDO `defaulted` (1296002) and the programmable-borrower
word. `StopWords O` keeps the caller's own words in `O` and every foreign
contract's `StopWord` words. Strategy and token callees satisfy it with
`O = StopWord`; CDO bodies satisfy it for the smaller own-sets below. -/

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def StopWord (n : Nat) : Prop := n = 225 ∨ n = 290 ∨ n = 1296002 ∨ n = pbSlot

/-- Own-set before the stop's try/catch: end date, default flag, pb word. -/
def OwnDE (n : Nat) : Prop := n = 290 ∨ n = 1296002 ∨ n = pbSlot
/-- Own-set of the successful stop tail: default flag and pb word. -/
def OwnD (n : Nat) : Prop := n = 1296002 ∨ n = pbSlot
/-- Own-set of the whole stop transaction. -/
def OwnPb (n : Nat) : Prop := n = pbSlot

theorem ownDE_sub : ∀ n, OwnDE n → StopWord n := fun _ h => Or.inr h
theorem ownD_sub : ∀ n, OwnD n → StopWord n := fun _ h => Or.inr (Or.inr h)
theorem ownPb_sub : ∀ n, OwnPb n → StopWord n := fun _ h => Or.inr (Or.inr (Or.inr h))
theorem stopWord_sub : ∀ n, StopWord n → StopWord n := fun _ h => h

structure StopWords (O : Nat → Prop) (s t : ContractState) : Prop where
  this_eq : t.thisAddress = s.thisAddress
  own : ∀ n, O n → t.readSlot n = s.readSlot n
  foreign : ∀ c n, c ≠ s.thisAddress.toNat → StopWord n →
    t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)

def stopWordsFrm (O : Nat → Prop) : Frm where
  R := StopWords O
  I := fun _ => True
  refl := fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h2.this_eq.trans h1.this_eq, fun n hn => (h2.own n hn).trans (h1.own n hn),
    fun c n hc hn => (h2.foreign c n (by rw [h1.this_eq]; exact hc) hn).trans (h1.foreign c n hc hn)⟩

theorem stopWords_mono {O O' : Nat → Prop} (hO : ∀ n, O' n → O n) {α : Type} {c : Contract α}
    (h : Hoare (stopWordsFrm O) c) : Hoare (stopWordsFrm O') c := by
  intro s v t _ hc
  have hr := (h s v t trivial hc).1
  exact ⟨⟨hr.this_eq, fun n hn => hr.own n (hO n hn), hr.foreign⟩, trivial⟩

theorem stopWords_write {O : Nat → Prop} (n : Nat) (v : Uint256) (hn : ¬ O n) :
    ∀ s, (stopWordsFrm O).I s → (stopWordsFrm O).R s (s.writeSlot n v) ∧ (stopWordsFrm O).I (s.writeSlot n v) := by
  intro s _
  refine ⟨⟨rfl, ?_, fun _ _ _ _ => rfl⟩, trivial⟩
  intro m hm
  have hne : m ≠ n := by intro he; subst m; exact hn hm
  exact ContractState.readSlot_writeSlot_other s hne v

theorem stopWords_view {O : Nat → Prop} : ∀ s t, (stopWordsFrm O).I s →
    (stopWordsFrm O).R s (viewRet s t) ∧ (stopWordsFrm O).I (viewRet s t) :=
  fun _ _ _ => ⟨⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, trivial⟩

theorem stopWords_calls {O : Nat → Prop} : ∀ s c rd, (stopWordsFrm O).I s →
    (stopWordsFrm O).R s (withCallsRd s c rd) ∧ (stopWordsFrm O).I (withCallsRd s c rd) :=
  fun _ _ _ _ => ⟨⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, trivial⟩

theorem stopWords_event {O : Nat → Prop} : ∀ s e, (stopWordsFrm O).I s →
    (stopWordsFrm O).R s (withEvent s e) ∧ (stopWordsFrm O).I (withEvent s e) :=
  fun _ _ _ => ⟨⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, trivial⟩

theorem stopWords_hop {O : Nat → Prop} (hO : ∀ n, O n → StopWord n) {α : Type} {body : Contract α}
    (a : Address) (hb : Hoare (stopWordsFrm StopWord) body) :
    Hoare (stopWordsFrm O) (Contract.hopCall a body) := by
  intro s v t _ h
  by_cases he : s.thisAddress = a
  · unfold Contract.hopCall at h
    rw [if_pos he] at h
    obtain ⟨q, hq, rfl⟩ := selfCall_success.mp h
    have hr := (hb _ _ _ trivial hq).1
    exact ⟨⟨rfl, fun n hn => hr.own n (hO n hn), hr.foreign⟩, trivial⟩
  · obtain ⟨q, hq, rfl⟩ := (hopCall_success he).mp h
    have hr := (hb _ _ _ trivial hq).1
    have hne : s.thisAddress.toNat ≠ a.toNat := natne he
    refine ⟨⟨rfl, ?_, ?_⟩, trivial⟩
    · intro n hn
      change (q.switchSlotWorld a.toNat s.thisAddress.toNat).readSlot n = _
      rw [ContractState.switchSlotWorld_readSlot, hr.foreign _ _ hne (hO n hn)]
      exact ContractState.switchSlotWorld_contractSlot_park s s.thisAddress.toNat a.toNat n
    · intro c n hc hn
      by_cases hca : c = a.toNat
      · subst c
        rw [ContractState.exitHop_contractSlot_callee]
        change q.readSlot n = _
        rw [hr.own n hn]
        exact ContractState.enterHop_readSlot _ _ _ _
      · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.contractSlot c n) = _
        rw [ContractState.switchSlotWorld_contractSlot_other _ _ _ _ _ hca, hr.foreign _ _ hca hn]
        exact ContractState.switchSlotWorld_contractSlot_other s s.thisAddress.toNat a.toNat c n hc

theorem stopWords_selfCall {O : Nat → Prop} {α : Type} {body : Contract α}
    (hb : Hoare (stopWordsFrm O) body) : Hoare (stopWordsFrm O) (Contract.selfCall body) := by
  intro s v t _ h
  obtain ⟨q, hq, rfl⟩ := selfCall_success.mp h
  have hr := (hb {s with sender := s.thisAddress, msgValue := 0, returndata := []} v q trivial hq).1
  exact ⟨⟨rfl, hr.own, hr.foreign⟩, trivial⟩

elab "stop_words_write" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``setStorage do throwError "not write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (stopWords_write _ _ (by
    first
      | (unfold OwnDE; decide)
      | (unfold OwnD; decide)
      | (unfold OwnPb; decide)
      | (unfold StopWord; decide)))))

elab "stop_words_hop" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  evalTactic (← `(tactic| refine stopWords_hop (by
    first
      | exact ownDE_sub
      | exact ownD_sub
      | exact ownPb_sub
      | exact stopWord_sub) _ ?_))

/-- Unfold one generated helper of the CDO, strategy or token models. -/
elab "stop_words_unfold" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let head := target.getAppArgs.back!.consumeMData.getAppFn
  unless head.isConst do throwError "not const"
  let n := head.constName!.toString
  if n.startsWith "ParetoCreditVault.Audit.Verity.Source.Cdo." ||
      n.startsWith "ParetoCreditVault.Audit.Verity.Source.Strategy." ||
      n.startsWith "ParetoCreditVault.Audit.Verity.Source.Tokens." ||
      n.startsWith "ParetoCreditVault.Audit.Verity.Source.Steps.stopS" ||
      n == "ParetoCreditVault.Audit.Verity.Source.Contracts.emit" then
    evalTactic (← `(tactic| unfold $(mkIdent head.constName!)))
  else throwError "not helper"

elab "stop_words_structural" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  let h := c.getAppFn
  if h.isConstOf ``Contract.tryWith then
    evalTactic (← `(tactic| refine Hoare.tryWith' ?_ (fun _ => ?_) (fun _ => ?_)))
  else if h.isConstOf ``Contract.selfCall then
    evalTactic (← `(tactic| refine stopWords_selfCall ?_))
  else evalTactic (← `(tactic| funds_structural))

macro "stop_words_solve" : tactic => `(tactic| (
  repeat' (first
    | stop_words_write
    | stop_words_hop
    | exact stopWords_view
    | exact stopWords_calls
    | exact stopWords_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | stop_words_structural
    | apply_assumption
    | hoare_step
    | stop_words_unfold)
  all_goals intros
  all_goals exact ⟨⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, trivial⟩))

/-- Probe: the generated strategy collection callee keeps every stop word. -/
theorem collect_stopWords (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (stopWordsFrm StopWord) (IdleCreditVault.collectWithdrawFunds ctx amount) := by
  stop_words_solve

end ParetoCreditVault.Audit.Verity.Source.Invariant
