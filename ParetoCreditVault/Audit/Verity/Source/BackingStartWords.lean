import ParetoCreditVault.Audit.Verity.Source.G1Apr0StartReceiptFrames

/-!
Gen-2 Backing B5 helper: a uniform word frame keeping, in every contract world,
scalar slot 2 (tranche `_totalSupply`) and every `map 101` entry (strategy
`_balances`). The three strategy calls made by `startEpoch`
(`sendInterestAndDeposits`, `collectInstantWithdrawFunds`,
`reserveDefaultRecovery`) and the underlying-token hops keep it.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingStartWords
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Invariant G1Apr0
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

structure BWords (s t : ContractState) : Prop where
  this_eq : t.thisAddress = s.thisAddress
  ownSupply : t.readSlot 2 = s.readSlot 2
  foreignSupply : ∀ c, c ≠ s.thisAddress.toNat →
    t.storageWords (.contractSlot c 2) = s.storageWords (.contractSlot c 2)
  ownBal : ∀ (a : Address), t.storageWords (.map 101 a) = s.storageWords (.map 101 a)
  foreignBal : ∀ c, c ≠ s.thisAddress.toNat → ∀ (a : Address),
    t.storageWords (.scoped c (.map 101 a)) = s.storageWords (.scoped c (.map 101 a))

def bwordsFrm : Frm where
  R := BWords
  I := fun _ => True
  refl := fun _ => ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h2.this_eq.trans h1.this_eq, h2.ownSupply.trans h1.ownSupply,
    fun c hc => (h2.foreignSupply c (by rw [h1.this_eq]; exact hc)).trans (h1.foreignSupply c hc),
    fun a => (h2.ownBal a).trans (h1.ownBal a),
    fun c hc a => (h2.foreignBal c (by rw [h1.this_eq]; exact hc) a).trans (h1.foreignBal c hc a)⟩

theorem bwords_of_storage {s t : ContractState} (hw : t.storageWords = s.storageWords)
    (ht : t.thisAddress = s.thisAddress) : BWords s t :=
  ⟨ht, by show t.storageWords _ = _; rw [hw]; rfl, fun _ _ => by rw [hw], fun _ => by rw [hw],
    fun _ _ _ => by rw [hw]⟩

theorem bwords_write (n : Nat) (v : Uint256) (hn : n ≠ 2) :
    ∀ s, bwordsFrm.I s → bwordsFrm.R s (s.writeSlot n v) ∧ bwordsFrm.I (s.writeSlot n v) := by
  intro s _
  exact ⟨⟨rfl, ContractState.readSlot_writeSlot_other s hn.symm v,
    fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, trivial⟩

theorem bwords_map (n : Nat) (a : Address) (v : Uint256) (hn : n ≠ 101) :
    ∀ s, bwordsFrm.I s → bwordsFrm.R s (mapState s n a v) ∧ bwordsFrm.I (mapState s n a v) := by
  intro s _
  refine ⟨⟨rfl, mapState_readSlot s n a v 2, fun _ _ => rfl, fun b => ?_, fun _ _ _ => rfl⟩, trivial⟩
  simp [mapState, ContractState.writeMap, Ne.symm hn]

theorem bwords_view : ∀ s t, bwordsFrm.I s → bwordsFrm.R s (viewRet s t) ∧ bwordsFrm.I (viewRet s t) :=
  fun _ _ _ => ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, trivial⟩
theorem bwords_calls : ∀ s c rd, bwordsFrm.I s → bwordsFrm.R s (withCallsRd s c rd) ∧ bwordsFrm.I (withCallsRd s c rd) :=
  fun _ _ _ _ => ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, trivial⟩
theorem bwords_event : ∀ s e, bwordsFrm.I s → bwordsFrm.R s (withEvent s e) ∧ bwordsFrm.I (withEvent s e) :=
  fun _ _ _ => ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, trivial⟩

theorem bwords_hop {α : Type} {body : Contract α} (a : Address)
    (hb : Hoare bwordsFrm body) : Hoare bwordsFrm (Contract.hopCall a body) := by
  intro s v t hi h
  by_cases he : s.thisAddress = a
  · unfold Contract.hopCall at h
    rw [if_pos he] at h
    obtain ⟨q, hq, rfl⟩ := selfCall_success.mp h
    have hr := (hb _ _ _ trivial hq).1
    exact ⟨⟨rfl, hr.ownSupply, hr.foreignSupply, hr.ownBal, hr.foreignBal⟩, trivial⟩
  · obtain ⟨q, hq, rfl⟩ := (hopCall_success he).mp h
    have hr := (hb _ _ _ trivial hq).1
    have hne : s.thisAddress.toNat ≠ a.toNat := natne he
    refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, trivial⟩
    · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).readSlot 2 = _
      rw [ContractState.switchSlotWorld_readSlot, hr.foreignSupply _ hne]
      exact ContractState.switchSlotWorld_contractSlot_park s s.thisAddress.toNat a.toNat 2
    · intro c hc
      by_cases hca : c = a.toNat
      · subst c
        rw [ContractState.exitHop_contractSlot_callee]
        change q.readSlot 2 = _
        rw [hr.ownSupply]
        exact ContractState.enterHop_readSlot _ _ _ _
      · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.contractSlot c 2) = _
        rw [ContractState.switchSlotWorld_contractSlot_other _ _ _ _ _ hca, hr.foreignSupply _ hca]
        exact ContractState.switchSlotWorld_contractSlot_other s s.thisAddress.toNat a.toNat c 2 hc
    · intro b

      rw [ContractState.exitHop_storageWords_plainNonSlot _ _ _ _ _ rfl, hr.foreignBal _ hne]
      exact ContractState.enterHop_scoped_caller _ _ _ _ rfl
    · intro c hc b
      by_cases hca : c = a.toNat
      · subst c
        rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]

        rw [hr.ownBal]
        exact ContractState.enterHop_storageWords_plainNonSlot _ _ _ _ rfl
      · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.scoped c (.map 101 b)) = _
        rw [ContractState.switchSlotWorld_scoped_other _ _ _ _ _ hca, hr.foreignBal _ hca]
        exact ContractState.switchSlotWorld_scoped_other s s.thisAddress.toNat a.toNat c (.map 101 b) hc

elab "bwords_write_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``setStorage do throwError "not write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (bwords_write _ _ (by decide))))

theorem token_transfer_bwords (dst : Address) (v : Uint256) : Hoare bwordsFrm (Tokens.ERC20.transfer dst v) := by
  simp -zeta only [Tokens.ERC20.transfer, Tokens.ERC20._transfer, Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer]
  repeat' (first | exact bwords_map _ _ _ (by decide) | exact bwords_event | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)

theorem token_transferFrom_bwords (src dst : Address) (v : Uint256) : Hoare bwordsFrm (Tokens.ERC20.transferFrom src dst v) := by
  simp -zeta only [Tokens.ERC20.transferFrom, Tokens.ERC20._spendAllowance, Tokens.ERC20._approve, Tokens.ERC20._transfer, Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer]
  repeat' (first | exact bwords_map _ _ _ (by decide) | exact bwords_event | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, trivial⟩

elab "bwords_token_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let h := c.getAppArgs.back!.consumeMData.getAppFn
  if h.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact bwords_hop _ (token_transfer_bwords _ _)))
  else if h.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact bwords_hop _ (token_transferFrom_bwords _ _ _)))
  else throwError "not token"

/-- The three strategy calls of `startEpoch` keep every slot-2 and `map 101` word. -/
theorem start_strategy_bwords (entry : Apr0StartReceiptEntry) :
    Hoare bwordsFrm entry.body := by
  cases entry <;> simp -zeta only [Apr0StartReceiptEntry.body]
  all_goals repeat' (first
    | bwords_write_leaf
    | bwords_token_leaf
    | address_versions_strategy_helper
    | exact bwords_map _ _ _ (by decide)
    | exact bwords_view
    | exact bwords_calls
    | exact bwords_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

#print axioms start_strategy_bwords

end ParetoCreditVault.Audit.Verity.Source.BackingStartWords
