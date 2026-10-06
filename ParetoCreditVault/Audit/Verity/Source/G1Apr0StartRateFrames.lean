import ParetoCreditVault.Audit.Verity.Source.G1Apr0PublicViews
import ParetoCreditVault.Audit.Verity.Source.InvariantLossStopWords
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Invariant
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

/-- Strategy epoch and APR0 rates in every contract world, including token hops. -/
structure Apr0StartRateWords (s t : ContractState) : Prop where
  this_eq : t.thisAddress = s.thisAddress
  ownCounter : t.readSlot 216 = s.readSlot 216
  foreignCounter : ∀ c, c ≠ s.thisAddress.toNat → t.storageWords (.contractSlot c 216) = s.storageWords (.contractSlot c 216)
  ownPrice : ∀ e : Uint256, t.readMapUint 220 e = s.readMapUint 220 e
  foreignPrice : ∀ c, c ≠ s.thisAddress.toNat → ∀ e : Uint256,
    t.storageWords (.scoped c (.mapUint 220 e)) = s.storageWords (.scoped c (.mapUint 220 e))

def apr0StartRateWordsFrm : Frm where
  R := Apr0StartRateWords
  I := fun _ => True
  refl := fun _ => ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h2.this_eq.trans h1.this_eq,h2.ownCounter.trans h1.ownCounter,
    fun c hc => (h2.foreignCounter c (by rw [h1.this_eq]; exact hc)).trans (h1.foreignCounter c hc),
    fun e => (h2.ownPrice e).trans (h1.ownPrice e),
    fun c hc e => (h2.foreignPrice c (by rw [h1.this_eq]; exact hc) e).trans (h1.foreignPrice c hc e)⟩

theorem apr0StartRateWords_write (n : Nat) (v : Uint256) (hn : n ≠ 216) :
    ∀ s, apr0StartRateWordsFrm.I s → apr0StartRateWordsFrm.R s (s.writeSlot n v) ∧ apr0StartRateWordsFrm.I (s.writeSlot n v) := by
  intro s _
  exact ⟨⟨rfl,ContractState.readSlot_writeSlot_other s hn.symm v,
    fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩

theorem apr0StartRateWords_map (n : Nat) (a : Address) (v : Uint256) :
    ∀ s, apr0StartRateWordsFrm.I s → apr0StartRateWordsFrm.R s (mapState s n a v) ∧ apr0StartRateWordsFrm.I (mapState s n a v) :=
  fun _ _ => ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩

theorem apr0StartRateWords_mapUint (n : Nat) (e v : Uint256) (hn : n ≠ 220) :
    ∀ s, apr0StartRateWordsFrm.I s → apr0StartRateWordsFrm.R s (s.writeMapUint n e v) ∧ apr0StartRateWordsFrm.I (s.writeMapUint n e v) := by
  intro s _
  refine ⟨⟨rfl,rfl,fun _ _ => rfl,?_,fun _ _ _ => rfl⟩,trivial⟩
  intro x
  simp [ContractState.readMapUint,ContractState.storageMapUint,ContractState.writeMapUint,hn.symm]

theorem apr0StartRateWords_view : ∀ s t, apr0StartRateWordsFrm.I s → apr0StartRateWordsFrm.R s (viewRet s t) ∧ apr0StartRateWordsFrm.I (viewRet s t) :=
  fun _ _ _ => ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩
theorem apr0StartRateWords_calls : ∀ s c rd, apr0StartRateWordsFrm.I s → apr0StartRateWordsFrm.R s (withCallsRd s c rd) ∧ apr0StartRateWordsFrm.I (withCallsRd s c rd) :=
  fun _ _ _ _ => ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩
theorem apr0StartRateWords_event : ∀ s e, apr0StartRateWordsFrm.I s → apr0StartRateWordsFrm.R s (withEvent s e) ∧ apr0StartRateWordsFrm.I (withEvent s e) :=
  fun _ _ _ => ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩

theorem apr0StartRateWords_hop {α : Type} {body : Contract α} (a : Address)
    (hb : Hoare apr0StartRateWordsFrm body) : Hoare apr0StartRateWordsFrm (Contract.hopCall a body) := by
  intro s v t hi h
  by_cases he : s.thisAddress = a
  · unfold Contract.hopCall at h
    rw [if_pos he] at h
    obtain ⟨q,hq,rfl⟩ := selfCall_success.mp h
    have hr := (hb _ _ _ trivial hq).1
    exact ⟨⟨rfl,hr.ownCounter,hr.foreignCounter,hr.ownPrice,hr.foreignPrice⟩,trivial⟩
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
    · intro e
      change (s.exitHop q s.thisAddress a).storageWords (.mapUint 220 e) = _
      rw [ContractState.exitHop_storageWords_plainNonSlot _ _ _ _ _ rfl,hr.foreignPrice _ hne]
      exact ContractState.enterHop_scoped_caller _ _ _ _ rfl
    · intro c hc e
      by_cases hca : c = a.toNat
      · subst c
        rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
        change q.readMapUint 220 e = _
        rw [hr.ownPrice]
        exact ContractState.enterHop_storageWords_plainNonSlot _ _ _ _ rfl
      · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.scoped c (.mapUint 220 e)) = _
        rw [ContractState.switchSlotWorld_scoped_other _ _ _ _ _ hca,hr.foreignPrice _ hca]
        exact ContractState.switchSlotWorld_scoped_other s s.thisAddress.toNat a.toNat c (.mapUint 220 e) hc

elab "apr0_start_rate_words_write_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``setStorage do throwError "not write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (apr0StartRateWords_write _ _ (by decide))))

theorem token_transfer_apr0StartRateWords (dst : Address) (v : Uint256) : Hoare apr0StartRateWordsFrm (Tokens.ERC20.transfer dst v) := by
  simp -zeta only [Tokens.ERC20.transfer,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | exact apr0StartRateWords_map _ _ _ | exact apr0StartRateWords_event | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)

theorem token_transferFrom_apr0StartRateWords (src dst : Address) (v : Uint256) : Hoare apr0StartRateWordsFrm (Tokens.ERC20.transferFrom src dst v) := by
  simp -zeta only [Tokens.ERC20.transferFrom,Tokens.ERC20._spendAllowance,Tokens.ERC20._approve,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | exact apr0StartRateWords_map _ _ _ | exact apr0StartRateWords_event | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩

elab "apr0_start_rate_words_token_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let h := c.getAppArgs.back!.consumeMData.getAppFn
  if h.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact apr0StartRateWords_hop _ (token_transfer_apr0StartRateWords _ _)))
  else if h.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact apr0StartRateWords_hop _ (token_transferFrom_apr0StartRateWords _ _ _)))
  else throwError "not token"

/-- The three actual strategy calls made by generated startEpoch. -/
inductive Apr0StartStrategyEntry where
  | send (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
  | instant (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
  | reserve (amount : Uint256)

def Apr0StartStrategyEntry.body : Apr0StartStrategyEntry → Contract Unit
  | .send ctx amount => IdleCreditVault.sendInterestAndDeposits ctx amount
  | .instant ctx amount => IdleCreditVault.collectInstantWithdrawFunds ctx amount
  | .reserve amount => IdleCreditVault.reserveDefaultRecovery amount

/-- Original strategy start-epoch calls preserve every rate and the epoch,
including successful reserve-recovery and token-transfer branches. -/
theorem generated_start_strategy_rate_frame (entry : Apr0StartStrategyEntry) :
    Hoare apr0StartRateWordsFrm entry.body := by
  cases entry <;> simp -zeta only [Apr0StartStrategyEntry.body]
  all_goals repeat' (first
    | apr0_start_rate_words_write_leaf
    | apr0_start_rate_words_token_leaf
    | address_versions_strategy_helper
    | exact apr0StartRateWords_map _ _ _
    | exact apr0StartRateWords_view
    | exact apr0StartRateWords_calls
    | exact apr0StartRateWords_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
