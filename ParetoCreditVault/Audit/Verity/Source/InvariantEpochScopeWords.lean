import ParetoCreditVault.Audit.Verity.Source.InvariantEpochAccountingScope

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def ScopeWord (n : Nat) : Prop := n = 0 ∨ n = pbSlot

structure WordScope (s t : ContractState) : Prop where
  this_eq : t.thisAddress = s.thisAddress
  own : ∀ n, ScopeWord n → t.readSlot n = s.readSlot n
  foreign : ∀ c n, c ≠ s.thisAddress.toNat → ScopeWord n →
    t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)

def wordScopeFrm : Frm where
  R := WordScope
  I := fun _ => True
  refl := fun _ => ⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h2.this_eq.trans h1.this_eq,fun n hn => (h2.own n hn).trans (h1.own n hn),
    fun c n hc hn => (h2.foreign c n (by rw [h1.this_eq]; exact hc) hn).trans (h1.foreign c n hc hn)⟩

theorem wordScope_write (n : Nat) (v : Uint256) (hn : ¬ ScopeWord n) :
    ∀ s, wordScopeFrm.I s → wordScopeFrm.R s (s.writeSlot n v) ∧ wordScopeFrm.I (s.writeSlot n v) := by
  intro s _
  refine ⟨⟨rfl,?_,fun _ _ _ _ => rfl⟩,trivial⟩
  intro m hm
  have hne : m ≠ n := by intro he; subst m; exact hn hm
  exact ContractState.readSlot_writeSlot_other s hne v

theorem wordScope_view : ∀ s t, wordScopeFrm.I s → wordScopeFrm.R s (viewRet s t) ∧ wordScopeFrm.I (viewRet s t) :=
  fun _ _ _ => ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem wordScope_calls : ∀ s c rd, wordScopeFrm.I s → wordScopeFrm.R s (withCallsRd s c rd) ∧ wordScopeFrm.I (withCallsRd s c rd) :=
  fun _ _ _ _ => ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem wordScope_event : ∀ s e, wordScopeFrm.I s → wordScopeFrm.R s (withEvent s e) ∧ wordScopeFrm.I (withEvent s e) :=
  fun _ _ _ => ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem wordScope_hop {α : Type} {body : Contract α} (a : Address)
    (hb : Hoare wordScopeFrm body) : Hoare wordScopeFrm (Contract.hopCall a body) := by
  intro s v t hi h
  by_cases he : s.thisAddress = a
  · unfold Contract.hopCall at h
    rw [if_pos he] at h
    obtain ⟨q,hq,rfl⟩ := selfCall_success.mp h
    have hr := (hb _ _ _ trivial hq).1
    exact ⟨⟨rfl,hr.own,hr.foreign⟩,trivial⟩
  · obtain ⟨q,hq,rfl⟩ := (hopCall_success he).mp h
    have hr := (hb _ _ _ trivial hq).1
    have hne : s.thisAddress.toNat ≠ a.toNat := natne he
    refine ⟨⟨rfl,?_,?_⟩,trivial⟩
    · intro n hn
      change (q.switchSlotWorld a.toNat s.thisAddress.toNat).readSlot n = _
      rw [ContractState.switchSlotWorld_readSlot,hr.foreign _ _ hne hn]
      exact ContractState.switchSlotWorld_contractSlot_park s s.thisAddress.toNat a.toNat n
    · intro c n hc hn
      by_cases hca : c = a.toNat
      · subst c
        rw [ContractState.exitHop_contractSlot_callee]
        change q.readSlot n = _
        rw [hr.own n hn]
        exact ContractState.enterHop_readSlot _ _ _ _
      · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.contractSlot c n) = _
        rw [ContractState.switchSlotWorld_contractSlot_other _ _ _ _ _ hca,hr.foreign _ _ hca hn]
        exact ContractState.switchSlotWorld_contractSlot_other s s.thisAddress.toNat a.toNat c n hc

elab "word_scope_write_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``setStorage do throwError "not write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (wordScope_write _ _ (by unfold ScopeWord; decide))))

theorem token_transfer_wordScope (dst : Address) (v : Uint256) : Hoare wordScopeFrm (Tokens.ERC20.transfer dst v) := by
  simp -zeta only [Tokens.ERC20.transfer,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem token_transferFrom_wordScope (src dst : Address) (v : Uint256) : Hoare wordScopeFrm (Tokens.ERC20.transferFrom src dst v) := by
  simp -zeta only [Tokens.ERC20.transferFrom,Tokens.ERC20._spendAllowance,Tokens.ERC20._approve,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

elab "word_scope_token_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let h := c.getAppArgs.back!.consumeMData.getAppFn
  if h.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact wordScope_hop _ (token_transfer_wordScope _ _)))
  else if h.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact wordScope_hop _ (token_transferFrom_wordScope _ _ _)))
  else throwError "not token"

theorem strategy_financial_wordScope (e : StrategyEpochEntry) : Hoare wordScopeFrm e.body := by
  cases e <;> simp -zeta only [StrategyEpochEntry.body]
  all_goals repeat' (first
    | word_scope_write_leaf
    | word_scope_token_leaf
    | address_versions_strategy_helper
    | exact wordScope_view
    | exact wordScope_calls
    | exact wordScope_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem strategy_request_wordScope (e : StrategyRequestEntry) : Hoare wordScopeFrm e.body := by
  cases e <;> simp -zeta only [StrategyRequestEntry.body]
  all_goals repeat' (first
    | word_scope_write_leaf
    | word_scope_token_leaf
    | address_versions_strategy_helper
    | exact wordScope_view
    | exact wordScope_calls
    | exact wordScope_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem strategy_setApr_wordScope (ctx : Contracts.ExecutableCallContext) (apr : Uint256) : Hoare wordScopeFrm (IdleCreditVault._setApr ctx apr) := by
  repeat' (first
    | word_scope_write_leaf
    | word_scope_token_leaf
    | address_versions_strategy_helper
    | exact wordScope_view
    | exact wordScope_calls
    | exact wordScope_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem tranche_wordScope (e : TrancheEpochEntry) : Hoare wordScopeFrm e.body := by
  cases e <;> simp -zeta only [TrancheEpochEntry.body,
    Tokens.IdleCDOTranche.allowance,
    Tokens.IdleCDOTranche.balanceOf,
    Tokens.IdleCDOTranche.decimals,
    Tokens.IdleCDOTranche.totalSupply,
    Tokens.IdleCDOTranche.approve,
    Tokens.IdleCDOTranche.transfer,
    Tokens.IdleCDOTranche.transferFrom,
    Tokens.IdleCDOTranche.increaseAllowance,
    Tokens.IdleCDOTranche.decreaseAllowance,
    Tokens.IdleCDOTranche.mint,
    Tokens.IdleCDOTranche.burn,
    Tokens.IdleCDOTranche._approve,
    Tokens.IdleCDOTranche._transfer,
    Tokens.IdleCDOTranche._spendAllowance,
    Tokens.IdleCDOTranche._beforeTokenTransfer,
    Tokens.IdleCDOTranche._afterTokenTransfer,
    Tokens.IdleCDOTranche._mint,
    Tokens.IdleCDOTranche._burn, Contracts.emit]
  all_goals repeat' (first
    | word_scope_write_leaf
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem strategy_financial_wordScope_nonvacuous : ∀ e ∈ EpochStrategyWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a : Address),
    wordScopeFrm.I (strategyEntryState s a) ∧ Hoare wordScopeFrm e.body ∧
    e.body (strategyEntryState s a) = .success v q ∧ WordScope (strategyEntryState s a) q := by
  intro e he
  obtain ⟨s,q,v,a,hw,hi,hI,hF,h,hpost⟩ := EpochStrategyWitness.entries_nonvacuous e he
  exact ⟨s,q,v,a,trivial,strategy_financial_wordScope e,h,
    (strategy_financial_wordScope e _ _ _ trivial h).1⟩

theorem strategy_request_wordScope_nonvacuous : ∀ e ∈ EpochStrategyRequestWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a : Address),
    wordScopeFrm.I (strategyEntryState s a) ∧ Hoare wordScopeFrm e.body ∧
    e.body (strategyEntryState s a) = .success v q ∧ WordScope (strategyEntryState s a) q := by
  intro e he
  obtain ⟨s,q,v,a,hw,hi,hI,hF,h,hpost⟩ := EpochStrategyRequestWitness.entries_nonvacuous e he
  exact ⟨s,q,v,a,trivial,strategy_request_wordScope e,h,
    (strategy_request_wordScope e _ _ _ trivial h).1⟩

theorem strategy_setApr_wordScope_nonvacuous : ∃ (s q : ContractState) (v : Unit) (a : Address),
    wordScopeFrm.I (strategyEntryState s a) ∧ Hoare wordScopeFrm (IdleCreditVault._setApr Steps.Witness.ctx 1) ∧
    IdleCreditVault._setApr Steps.Witness.ctx 1 (strategyEntryState s a) = .success v q ∧ WordScope (strategyEntryState s a) q := by
  obtain ⟨s,q,v,a,hw,hi,hI,hF,h,hpost⟩ := EpochStrategyScalarWitness.entries_nonvacuous (.setApr Steps.Witness.ctx 1)
    (by simp [EpochStrategyScalarWitness.entries])
  exact ⟨s,q,v,a,trivial,strategy_setApr_wordScope Steps.Witness.ctx 1,h,
    (strategy_setApr_wordScope Steps.Witness.ctx 1 _ _ _ trivial h).1⟩

theorem tranche_wordScope_nonvacuous (isBB : Bool) : ∀ e ∈ EpochTrancheWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a tr : Address),
    wordScopeFrm.I (trancheEntryState s tr a) ∧ Hoare wordScopeFrm e.body ∧
    e.body (trancheEntryState s tr a) = .success v q ∧ WordScope (trancheEntryState s tr a) q := by
  intro e he
  obtain ⟨s,q,v,a,tr,hw,htr,hi,hF,h,hpost⟩ := EpochTrancheWitness.entries_nonvacuous isBB e he
  exact ⟨s,q,v,a,tr,trivial,tranche_wordScope e,h,
    (tranche_wordScope e _ _ _ trivial h).1⟩

open Steps.Witness

theorem token_wordScope_hop_nonvacuous : ∃ s t v,
    Hoare wordScopeFrm (Tokens.ERC20.transfer borrower 1) ∧ wordScopeFrm.I s ∧
    Contract.hopCall tok (Tokens.ERC20.transfer borrower 1) s = .success v t ∧ WordScope s t := by
  have hok : okB ((Contract.hopCall tok (Tokens.ERC20.transfer borrower 1)).run EpochFundsWitness.sending) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  have h := run_success_iff.mp hr
  exact ⟨EpochFundsWitness.sending,t,v,token_transfer_wordScope _ _,trivial,h,
    (wordScope_hop tok (token_transfer_wordScope borrower 1) _ _ _ trivial h).1⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
