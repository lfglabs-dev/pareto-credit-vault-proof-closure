import ParetoCreditVault.Audit.Verity.Source.InvariantEpochDefaultStopped

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def DefaultWord (n : Nat) : Prop := n = IdleCDOEpochVariant.defaulted.slot

structure DefaultWords (s t : ContractState) : Prop where
  this_eq : t.thisAddress = s.thisAddress
  own : ∀ n, DefaultWord n → t.readSlot n = s.readSlot n
  foreign : ∀ c n, c ≠ s.thisAddress.toNat → DefaultWord n →
    t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)

def defaultWordsFrm : Frm where
  R := DefaultWords
  I := fun _ => True
  refl := fun _ => ⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h2.this_eq.trans h1.this_eq,fun n hn => (h2.own n hn).trans (h1.own n hn),
    fun c n hc hn => (h2.foreign c n (by rw [h1.this_eq]; exact hc) hn).trans (h1.foreign c n hc hn)⟩

theorem defaultWords_write (n : Nat) (v : Uint256) (hn : ¬ DefaultWord n) :
    ∀ s, defaultWordsFrm.I s → defaultWordsFrm.R s (s.writeSlot n v) ∧ defaultWordsFrm.I (s.writeSlot n v) := by
  intro s _
  refine ⟨⟨rfl,?_,fun _ _ _ _ => rfl⟩,trivial⟩
  intro m hm
  have hne : m ≠ n := by intro he; exact hn (he ▸ hm)
  exact ContractState.readSlot_writeSlot_other s hne v

theorem defaultWords_view : ∀ s t, defaultWordsFrm.I s → defaultWordsFrm.R s (viewRet s t) ∧ defaultWordsFrm.I (viewRet s t) :=
  fun _ _ _ => ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem defaultWords_calls : ∀ s c rd, defaultWordsFrm.I s → defaultWordsFrm.R s (withCallsRd s c rd) ∧ defaultWordsFrm.I (withCallsRd s c rd) :=
  fun _ _ _ _ => ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem defaultWords_event : ∀ s e, defaultWordsFrm.I s → defaultWordsFrm.R s (withEvent s e) ∧ defaultWordsFrm.I (withEvent s e) :=
  fun _ _ _ => ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem defaultWords_hop {α : Type} {body : Contract α} (a : Address)
    (hb : Hoare defaultWordsFrm body) : Hoare defaultWordsFrm (Contract.hopCall a body) := by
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

elab "default_words_write_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``setStorage do throwError "not write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (defaultWords_write _ _ (by unfold DefaultWord; decide))))

theorem token_transfer_defaultWords (dst : Address) (v : Uint256) : Hoare defaultWordsFrm (Tokens.ERC20.transfer dst v) := by
  simp -zeta only [Tokens.ERC20.transfer,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem token_transferFrom_defaultWords (src dst : Address) (v : Uint256) : Hoare defaultWordsFrm (Tokens.ERC20.transferFrom src dst v) := by
  simp -zeta only [Tokens.ERC20.transferFrom,Tokens.ERC20._spendAllowance,Tokens.ERC20._approve,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

elab "default_words_token_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let h := c.getAppArgs.back!.consumeMData.getAppFn
  if h.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact defaultWords_hop _ (token_transfer_defaultWords _ _)))
  else if h.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact defaultWords_hop _ (token_transferFrom_defaultWords _ _ _)))
  else throwError "not token"

theorem strategy_financial_defaultWords (e : StrategyEpochEntry) : Hoare defaultWordsFrm e.body := by
  cases e <;> simp -zeta only [StrategyEpochEntry.body]
  all_goals repeat' (first
    | default_words_write_leaf
    | default_words_token_leaf
    | address_versions_strategy_helper
    | exact defaultWords_view
    | exact defaultWords_calls
    | exact defaultWords_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem strategy_request_defaultWords (e : StrategyRequestEntry) : Hoare defaultWordsFrm e.body := by
  cases e <;> simp -zeta only [StrategyRequestEntry.body]
  all_goals repeat' (first
    | default_words_write_leaf
    | default_words_token_leaf
    | address_versions_strategy_helper
    | exact defaultWords_view
    | exact defaultWords_calls
    | exact defaultWords_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem strategy_setApr_defaultWords (ctx : Contracts.ExecutableCallContext) (apr : Uint256) : Hoare defaultWordsFrm (IdleCreditVault._setApr ctx apr) := by
  repeat' (first
    | default_words_write_leaf
    | default_words_token_leaf
    | address_versions_strategy_helper
    | exact defaultWords_view
    | exact defaultWords_calls
    | exact defaultWords_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem tranche_defaultWords (e : TrancheEpochEntry) : Hoare defaultWordsFrm e.body := by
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
    | default_words_write_leaf
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem strategy_financial_defaultWords_nonvacuous : ∀ e ∈ EpochStrategyWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a : Address),
    defaultWordsFrm.I (strategyEntryState s a) ∧ Hoare defaultWordsFrm e.body ∧
    e.body (strategyEntryState s a) = .success v q ∧ DefaultWords (strategyEntryState s a) q := by
  intro e he
  obtain ⟨s,q,v,a,hw,hi,hI,hF,h,hpost⟩ := EpochStrategyWitness.entries_nonvacuous e he
  exact ⟨s,q,v,a,trivial,strategy_financial_defaultWords e,h,
    (strategy_financial_defaultWords e _ _ _ trivial h).1⟩

theorem strategy_request_defaultWords_nonvacuous : ∀ e ∈ EpochStrategyRequestWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a : Address),
    defaultWordsFrm.I (strategyEntryState s a) ∧ Hoare defaultWordsFrm e.body ∧
    e.body (strategyEntryState s a) = .success v q ∧ DefaultWords (strategyEntryState s a) q := by
  intro e he
  obtain ⟨s,q,v,a,hw,hi,hI,hF,h,hpost⟩ := EpochStrategyRequestWitness.entries_nonvacuous e he
  exact ⟨s,q,v,a,trivial,strategy_request_defaultWords e,h,
    (strategy_request_defaultWords e _ _ _ trivial h).1⟩

theorem strategy_setApr_defaultWords_nonvacuous : ∃ (s q : ContractState) (v : Unit) (a : Address),
    defaultWordsFrm.I (strategyEntryState s a) ∧ Hoare defaultWordsFrm (IdleCreditVault._setApr Steps.Witness.ctx 1) ∧
    IdleCreditVault._setApr Steps.Witness.ctx 1 (strategyEntryState s a) = .success v q ∧ DefaultWords (strategyEntryState s a) q := by
  obtain ⟨s,q,v,a,hw,hi,hI,hF,h,hpost⟩ := EpochStrategyScalarWitness.entries_nonvacuous (.setApr Steps.Witness.ctx 1)
    (by simp [EpochStrategyScalarWitness.entries])
  exact ⟨s,q,v,a,trivial,strategy_setApr_defaultWords Steps.Witness.ctx 1,h,
    (strategy_setApr_defaultWords Steps.Witness.ctx 1 _ _ _ trivial h).1⟩

theorem tranche_defaultWords_nonvacuous (isBB : Bool) : ∀ e ∈ EpochTrancheWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a tr : Address),
    defaultWordsFrm.I (trancheEntryState s tr a) ∧ Hoare defaultWordsFrm e.body ∧
    e.body (trancheEntryState s tr a) = .success v q ∧ DefaultWords (trancheEntryState s tr a) q := by
  intro e he
  obtain ⟨s,q,v,a,tr,hw,htr,hi,hF,h,hpost⟩ := EpochTrancheWitness.entries_nonvacuous isBB e he
  exact ⟨s,q,v,a,tr,trivial,tranche_defaultWords e,h,
    (tranche_defaultWords e _ _ _ trivial h).1⟩


def defaultZeroFrm (strat tok aa : Address) : Frm where
  R := fun s t => (lifecycleScopeFrm strat tok aa).R s t ∧ DefaultWords s t
  I := fun s => StopInv strat tok aa s ∧ s.readSlot IdleCDOEpochVariant.defaulted.slot = 0
  refl := fun s => ⟨(lifecycleScopeFrm strat tok aa).refl s,defaultWordsFrm.refl s⟩
  trans := fun h1 h2 => ⟨(lifecycleScopeFrm strat tok aa).trans h1.1 h2.1,defaultWordsFrm.trans h1.2 h2.2⟩

theorem defaultZero_step {strat tok aa : Address} {s t : ContractState}
    (hi : (defaultZeroFrm strat tok aa).I s) (hr : (defaultZeroFrm strat tok aa).R s t) :
    (defaultZeroFrm strat tok aa).R s t ∧ (defaultZeroFrm strat tok aa).I t :=
  ⟨hr,(lifecycleScope_step hi.1 hr.1).2,(hr.2.own _ rfl).trans hi.2⟩

theorem defaultZero_write {strat tok aa : Address} (n : Nat) (v : Uint256)
    (hn : ¬ ScopeWord n) (hd : ¬ DefaultWord n) :
    ∀ s, (defaultZeroFrm strat tok aa).I s → (defaultZeroFrm strat tok aa).R s (s.writeSlot n v) ∧
      (defaultZeroFrm strat tok aa).I (s.writeSlot n v) := by
  intro s hi
  exact defaultZero_step hi ⟨(lifecycleScope_write n v hn s hi.1).1,(defaultWords_write n v hd s trivial).1⟩

theorem defaultZero_view {strat tok aa : Address} : ∀ s t, (defaultZeroFrm strat tok aa).I s →
    (defaultZeroFrm strat tok aa).R s (viewRet s t) ∧ (defaultZeroFrm strat tok aa).I (viewRet s t) :=
  fun s t hi => defaultZero_step hi ⟨(lifecycleScope_view s t hi.1).1,(defaultWords_view s t trivial).1⟩

theorem defaultZero_calls {strat tok aa : Address} : ∀ s c rd, (defaultZeroFrm strat tok aa).I s →
    (defaultZeroFrm strat tok aa).R s (withCallsRd s c rd) ∧ (defaultZeroFrm strat tok aa).I (withCallsRd s c rd) :=
  fun s c rd hi => defaultZero_step hi ⟨(lifecycleScope_calls s c rd hi.1).1,(defaultWords_calls s c rd trivial).1⟩

theorem defaultZero_event {strat tok aa : Address} : ∀ s e, (defaultZeroFrm strat tok aa).I s →
    (defaultZeroFrm strat tok aa).R s (withEvent s e) ∧ (defaultZeroFrm strat tok aa).I (withEvent s e) :=
  fun s e hi => defaultZero_step hi ⟨(lifecycleScope_event s e hi.1).1,(defaultWords_event s e trivial).1⟩

theorem defaultZero_hop {strat tok aa : Address} {α : Type} {body : Contract α} (a : Address)
    (ha : Hoare addressVersionsFrm body) (hw : Hoare wordScopeFrm body) (hd : Hoare defaultWordsFrm body) :
    Hoare (defaultZeroFrm strat tok aa) (Contract.hopCall a body) := by
  intro s v t hi h
  exact defaultZero_step hi ⟨(lifecycleScope_hop a ha hw _ _ _ hi.1 h).1,(defaultWords_hop a hd _ _ _ trivial h).1⟩

theorem defaultZero_bind_pb0 {strat tok aa : Address} {β : Type} {k : Uint256 → Contract β}
    (hk : Hoare (defaultZeroFrm strat tok aa) (k 0)) :
    Hoare (defaultZeroFrm strat tok aa) (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>= k) := by
  intro s v t hi h
  obtain ⟨a,s1,h1,h2⟩ := bindM_success.mp h
  obtain ⟨hv,he⟩ := getStorage_inv h1
  rw [he,hv,hi.1.base.pb0] at h2
  exact hk _ _ _ hi h2

theorem defaultZero_selfCall {strat tok aa : Address} {α : Type} {body : Contract α}
    (hb : Hoare (defaultZeroFrm strat tok aa) body) :
    Hoare (defaultZeroFrm strat tok aa) (Contract.selfCall body) := by
  intro s v t hi h
  obtain ⟨q,hq,rfl⟩ := selfCall_success.mp h
  have hr := (hb {s with sender := s.thisAddress, msgValue := 0, returndata := []} v q
    ⟨⟨⟨hi.1.base.strat_eq,hi.1.base.tok_eq,hi.1.base.this_ne_strat,hi.1.base.this_ne_tok,
      hi.1.base.tok_ne_strat,hi.1.base.wired,hi.1.base.pb0⟩,hi.1.aa_eq,hi.1.this_ne_aa,hi.1.aa_ne_strat⟩,hi.2⟩ hq).1
  exact defaultZero_step hi ⟨⟨⟨⟨rfl,rfl,hr.1.1.addr.keys⟩,hr.1.1.own,hr.1.1.foreign⟩,
    ⟨rfl,hr.1.2.own,hr.1.2.foreign⟩⟩,⟨rfl,hr.2.own,hr.2.foreign⟩⟩

elab "default_zero_callee_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let body := c.getAppArgs.back!.consumeMData
  let head := body.getAppFn
  if head.isConstOf ``IdleCreditVault.sendInterestAndDeposits then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_financial_addressVersions (.send _ _)) (strategy_financial_wordScope (.send _ _)) (strategy_financial_defaultWords (.send _ _))))
  else if head.isConstOf ``IdleCreditVault.collectInstantWithdrawFunds then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_financial_addressVersions (.instant _ _)) (strategy_financial_wordScope (.instant _ _)) (strategy_financial_defaultWords (.instant _ _))))
  else if head.isConstOf ``IdleCreditVault.collectWithdrawFunds then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_financial_addressVersions (.collect _ _)) (strategy_financial_wordScope (.collect _ _)) (strategy_financial_defaultWords (.collect _ _))))
  else if head.isConstOf ``IdleCreditVault.reserveDefaultRecovery then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_financial_addressVersions (.reserve _)) (strategy_financial_wordScope (.reserve _)) (strategy_financial_defaultWords (.reserve _))))
  else if head.isConstOf ``IdleCreditVault.mintStrategyTokens then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_financial_addressVersions (.mint _)) (strategy_financial_wordScope (.mint _)) (strategy_financial_defaultWords (.mint _))))
  else if head.isConstOf ``IdleCreditVault.burnStrategyTokens then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_financial_addressVersions (.burn _)) (strategy_financial_wordScope (.burn _)) (strategy_financial_defaultWords (.burn _))))
  else if head.isConstOf ``IdleCreditVault.deposit then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_financial_addressVersions (.deposit _ _)) (strategy_financial_wordScope (.deposit _ _)) (strategy_financial_defaultWords (.deposit _ _))))
  else if head.isConstOf ``IdleCreditVault.setAprsWithBuffer then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_financial_addressVersions (.apr _ _ _ _)) (strategy_financial_wordScope (.apr _ _ _ _)) (strategy_financial_defaultWords (.apr _ _ _ _))))
  else if head.isConstOf ``IdleCreditVault.prepareStopEpochWithApr0 then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_financial_addressVersions (.prepare _ _)) (strategy_financial_wordScope (.prepare _ _)) (strategy_financial_defaultWords (.prepare _ _))))
  else if head.isConstOf ``IdleCreditVault.requestWithdraw then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_request_addressVersions (.normal _ _ _ _)) (strategy_request_wordScope (.normal _ _ _ _)) (strategy_request_defaultWords (.normal _ _ _ _))))
  else if head.isConstOf ``IdleCreditVault.requestInstantWithdraw then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_request_addressVersions (.instant _ _ _)) (strategy_request_wordScope (.instant _ _ _)) (strategy_request_defaultWords (.instant _ _ _))))
  else if head.isConstOf ``IdleCreditVault.claimWithdrawRequest then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_request_addressVersions (.claim _ _)) (strategy_request_wordScope (.claim _ _)) (strategy_request_defaultWords (.claim _ _))))
  else if head.isConstOf ``IdleCreditVault.claimInstantWithdrawRequest then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_request_addressVersions (.instantClaim _ _)) (strategy_request_wordScope (.instantClaim _ _)) (strategy_request_defaultWords (.instantClaim _ _))))
  else if head.isConstOf ``IdleCreditVault.finalizeDefaultRecovery then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_request_addressVersions (.finalize _ _ _)) (strategy_request_wordScope (.finalize _ _ _)) (strategy_request_defaultWords (.finalize _ _ _))))
  else if head.isConstOf ``IdleCreditVault._setApr then
    evalTactic (← `(tactic| exact defaultZero_hop _ (strategy_setApr_addressVersions _ _) (strategy_setApr_wordScope _ _) (strategy_setApr_defaultWords _ _)))
  else if head.isConstOf ``Tokens.IdleCDOTranche.mint then
    evalTactic (← `(tactic| exact defaultZero_hop _ (tranche_addressVersions (.mint _ _)) (tranche_wordScope (.mint _ _)) (tranche_defaultWords (.mint _ _))))
  else if head.isConstOf ``Tokens.IdleCDOTranche.burn then
    evalTactic (← `(tactic| exact defaultZero_hop _ (tranche_addressVersions (.burn _ _)) (tranche_wordScope (.burn _ _)) (tranche_defaultWords (.burn _ _))))
  else throwError "not checked callee"

elab "default_zero_write_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``setStorage do throwError "not write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (defaultZero_write _ _ (by unfold ScopeWord; decide) (by unfold DefaultWord; decide))))

elab "default_zero_token_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let h := c.getAppArgs.back!.consumeMData.getAppFn
  if h.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact defaultZero_hop _ (token_transfer_addressVersions _ _) (token_transfer_wordScope _ _) (token_transfer_defaultWords _ _)))
  else if h.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact defaultZero_hop _ (token_transferFrom_addressVersions _ _ _) (token_transferFrom_wordScope _ _ _) (token_transferFrom_defaultWords _ _ _)))
  else throwError "not token"

elab "default_zero_structural" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  let h := c.getAppFn
  if h.isConstOf ``Bind.bind || h.isConstOf ``Verity.bind then
    let bound := c.getAppArgs[c.getAppArgs.size - 2]!.consumeMData
    if bound.getAppFn.isConstOf ``getStorage then
      if ← isDefEq bound.getAppArgs.back! (← elabTerm (← `(IdleCDOEpochVariant.isProgrammableBorrower)) none) then
        evalTactic (← `(tactic| refine defaultZero_bind_pb0 ?_; simp -zeta only [bne_self_eq_false, Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, ↓reduceIte]))
      else evalTactic (← `(tactic| funds_structural))
    else evalTactic (← `(tactic| funds_structural))
  else if h.isConstOf ``Contract.tryWith then
    evalTactic (← `(tactic| refine Hoare.tryWith' ?_ (fun _ => ?_) (fun _ => ?_)))
  else if h.isConstOf ``Contract.selfCall then
    evalTactic (← `(tactic| refine defaultZero_selfCall ?_))
  else evalTactic (← `(tactic| funds_structural))

end ParetoCreditVault.Audit.Verity.Source.Invariant
