import ParetoCreditVault.Audit.Verity.Source.G1Apr0StartRateFrames
import ParetoCreditVault.Audit.Verity.Source.InvariantLossStopWords
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Invariant
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

/-- Strategy epoch and every APR0 receipt word across token hops. -/
structure Apr0StartReceiptWords (s t : ContractState) : Prop where
  this_eq : t.thisAddress = s.thisAddress
  ownCounter : t.readSlot 216 = s.readSlot 216
  foreignCounter : ∀ c, c ≠ s.thisAddress.toNat → t.storageWords (.contractSlot c 216) = s.storageWords (.contractSlot c 216)
  ownReceipt : ∀ (e : Address) (offset : Nat), t.readMapChain 219 [e.toNat] offset = s.readMapChain 219 [e.toNat] offset
  foreignReceipt : ∀ c, c ≠ s.thisAddress.toNat → ∀ (e : Address) (offset : Nat),
    t.storageWords (.scoped c (.mapChain 219 [e.toNat] offset)) = s.storageWords (.scoped c (.mapChain 219 [e.toNat] offset))

def apr0StartReceiptWordsFrm : Frm where
  R := Apr0StartReceiptWords
  I := fun _ => True
  refl := fun _ => ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h2.this_eq.trans h1.this_eq,h2.ownCounter.trans h1.ownCounter,
    fun c hc => (h2.foreignCounter c (by rw [h1.this_eq]; exact hc)).trans (h1.foreignCounter c hc),
    fun e offset => (h2.ownReceipt e offset).trans (h1.ownReceipt e offset),
    fun c hc e offset => (h2.foreignReceipt c (by rw [h1.this_eq]; exact hc) e offset).trans (h1.foreignReceipt c hc e offset)⟩

theorem apr0StartReceiptWords_write (n : Nat) (v : Uint256) (hn : n ≠ 216) :
    ∀ s, apr0StartReceiptWordsFrm.I s → apr0StartReceiptWordsFrm.R s (s.writeSlot n v) ∧ apr0StartReceiptWordsFrm.I (s.writeSlot n v) := by
  intro s _
  exact ⟨⟨rfl,ContractState.readSlot_writeSlot_other s hn.symm v,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem apr0StartReceiptWords_map (n : Nat) (a : Address) (v : Uint256) :
    ∀ s, apr0StartReceiptWordsFrm.I s → apr0StartReceiptWordsFrm.R s (mapState s n a v) ∧ apr0StartReceiptWordsFrm.I (mapState s n a v) :=
  fun _ _ => ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem apr0StartReceiptWords_view : ∀ s t, apr0StartReceiptWordsFrm.I s → apr0StartReceiptWordsFrm.R s (viewRet s t) ∧ apr0StartReceiptWordsFrm.I (viewRet s t) :=
  fun _ _ _ => ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩
theorem apr0StartReceiptWords_calls : ∀ s c rd, apr0StartReceiptWordsFrm.I s → apr0StartReceiptWordsFrm.R s (withCallsRd s c rd) ∧ apr0StartReceiptWordsFrm.I (withCallsRd s c rd) :=
  fun _ _ _ _ => ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩
theorem apr0StartReceiptWords_event : ∀ s e, apr0StartReceiptWordsFrm.I s → apr0StartReceiptWordsFrm.R s (withEvent s e) ∧ apr0StartReceiptWordsFrm.I (withEvent s e) :=
  fun _ _ _ => ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem apr0StartReceiptWords_hop {α : Type} {body : Contract α} (a : Address)
    (hb : Hoare apr0StartReceiptWordsFrm body) : Hoare apr0StartReceiptWordsFrm (Contract.hopCall a body) := by
  intro s v t hi h
  by_cases he : s.thisAddress = a
  · unfold Contract.hopCall at h
    rw [if_pos he] at h
    obtain ⟨q,hq,rfl⟩ := selfCall_success.mp h
    have hr := (hb _ _ _ trivial hq).1
    exact ⟨⟨rfl,hr.ownCounter,hr.foreignCounter,hr.ownReceipt,hr.foreignReceipt⟩,trivial⟩
  · obtain ⟨q,hq,rfl⟩ := (hopCall_success he).mp h
    have hr := (hb _ _ _ trivial hq).1
    have hne : s.thisAddress.toNat ≠ a.toNat := natne he
    refine ⟨⟨rfl,?_,?_,?_,?_⟩,trivial⟩
    · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).readSlot 216 = _
      rw [ContractState.switchSlotWorld_readSlot,hr.foreignCounter _ hne]
      exact ContractState.switchSlotWorld_contractSlot_park s s.thisAddress.toNat a.toNat 216
    · intro c hc
      by_cases hca : c = a.toNat
      · subst c
        rw [ContractState.exitHop_contractSlot_callee]
        change q.readSlot 216 = _
        rw [hr.ownCounter]
        exact ContractState.enterHop_readSlot _ _ _ _
      · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.contractSlot c 216) = _
        rw [ContractState.switchSlotWorld_contractSlot_other _ _ _ _ _ hca,hr.foreignCounter _ hca]
        exact ContractState.switchSlotWorld_contractSlot_other s s.thisAddress.toNat a.toNat c 216 hc
    · intro e offset
      change (s.exitHop q s.thisAddress a).storageWords (.mapChain 219 [e.toNat] offset) = _
      rw [ContractState.exitHop_storageWords_plainNonSlot _ _ _ _ _ rfl,hr.foreignReceipt _ hne]
      exact ContractState.enterHop_scoped_caller _ _ _ _ rfl
    · intro c hc e offset
      by_cases hca : c = a.toNat
      · subst c
        rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
        change q.readMapChain 219 [e.toNat] offset = _
        rw [hr.ownReceipt]
        exact ContractState.enterHop_storageWords_plainNonSlot _ _ _ _ rfl
      · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.scoped c (.mapChain 219 [e.toNat] offset)) = _
        rw [ContractState.switchSlotWorld_scoped_other _ _ _ _ _ hca,hr.foreignReceipt _ hca]
        exact ContractState.switchSlotWorld_scoped_other s s.thisAddress.toNat a.toNat c (.mapChain 219 [e.toNat] offset) hc

elab "apr0_start_receipt_words_write_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``setStorage do throwError "not write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (apr0StartReceiptWords_write _ _ (by decide))))

theorem token_transfer_apr0StartReceiptWords (dst : Address) (v : Uint256) : Hoare apr0StartReceiptWordsFrm (Tokens.ERC20.transfer dst v) := by
  simp -zeta only [Tokens.ERC20.transfer,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | exact apr0StartReceiptWords_map _ _ _ | exact apr0StartReceiptWords_event | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)

theorem token_transferFrom_apr0StartReceiptWords (src dst : Address) (v : Uint256) : Hoare apr0StartReceiptWordsFrm (Tokens.ERC20.transferFrom src dst v) := by
  simp -zeta only [Tokens.ERC20.transferFrom,Tokens.ERC20._spendAllowance,Tokens.ERC20._approve,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | exact apr0StartReceiptWords_map _ _ _ | exact apr0StartReceiptWords_event | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

elab "apr0_start_receipt_words_token_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let h := c.getAppArgs.back!.consumeMData.getAppFn
  if h.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact apr0StartReceiptWords_hop _ (token_transfer_apr0StartReceiptWords _ _)))
  else if h.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact apr0StartReceiptWords_hop _ (token_transferFrom_apr0StartReceiptWords _ _ _)))
  else throwError "not token"

/-- The three actual strategy calls made by generated startEpoch. -/
inductive Apr0StartReceiptEntry where
  | send (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
  | instant (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
  | reserve (amount : Uint256)

def Apr0StartReceiptEntry.body : Apr0StartReceiptEntry → Contract Unit
  | .send ctx amount => IdleCreditVault.sendInterestAndDeposits ctx amount
  | .instant ctx amount => IdleCreditVault.collectInstantWithdrawFunds ctx amount
  | .reserve amount => IdleCreditVault.reserveDefaultRecovery amount

/-- Original strategy start-epoch calls preserve every receipt word and epoch,
including successful reserve-recovery and token-transfer branches. -/
theorem generated_start_strategy_receipt_frame (entry : Apr0StartReceiptEntry) :
    Hoare apr0StartReceiptWordsFrm entry.body := by
  cases entry <;> simp -zeta only [Apr0StartReceiptEntry.body]
  all_goals repeat' (first
    | apr0_start_receipt_words_write_leaf
    | apr0_start_receipt_words_token_leaf
    | address_versions_strategy_helper
    | exact apr0StartReceiptWords_map _ _ _
    | exact apr0StartReceiptWords_view
    | exact apr0StartReceiptWords_calls
    | exact apr0StartReceiptWords_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
