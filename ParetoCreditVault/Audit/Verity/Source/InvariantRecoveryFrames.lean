import ParetoCreditVault.Audit.Verity.Source.InvariantLossStopFull

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def RecoveryWord (n : Nat) : Prop := n = 225

structure RecoveryWords (s t : ContractState) : Prop where
  this_eq : t.thisAddress = s.thisAddress
  own : ∀ n, RecoveryWord n → t.readSlot n = s.readSlot n
  foreign : ∀ c n, c ≠ s.thisAddress.toNat → RecoveryWord n →
    t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)

def recoveryWordsFrm : Frm where
  R := RecoveryWords
  I := fun _ => True
  refl := fun _ => ⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h2.this_eq.trans h1.this_eq,fun n hn => (h2.own n hn).trans (h1.own n hn),
    fun c n hc hn => (h2.foreign c n (by rw [h1.this_eq]; exact hc) hn).trans (h1.foreign c n hc hn)⟩

theorem recoveryWords_write (n : Nat) (v : Uint256) (hn : ¬ RecoveryWord n) :
    ∀ s, recoveryWordsFrm.I s → recoveryWordsFrm.R s (s.writeSlot n v) ∧ recoveryWordsFrm.I (s.writeSlot n v) := by
  intro s _
  refine ⟨⟨rfl,?_,fun _ _ _ _ => rfl⟩,trivial⟩
  intro m hm
  have hne : m ≠ n := by intro he; exact hn (he ▸ hm)
  exact ContractState.readSlot_writeSlot_other s hne v

theorem recoveryWords_view : ∀ s t, recoveryWordsFrm.I s → recoveryWordsFrm.R s (viewRet s t) ∧ recoveryWordsFrm.I (viewRet s t) :=
  fun _ _ _ => ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem recoveryWords_calls : ∀ s c rd, recoveryWordsFrm.I s → recoveryWordsFrm.R s (withCallsRd s c rd) ∧ recoveryWordsFrm.I (withCallsRd s c rd) :=
  fun _ _ _ _ => ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem recoveryWords_event : ∀ s e, recoveryWordsFrm.I s → recoveryWordsFrm.R s (withEvent s e) ∧ recoveryWordsFrm.I (withEvent s e) :=
  fun _ _ _ => ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem recoveryWords_hop {α : Type} {body : Contract α} (a : Address)
    (hb : Hoare recoveryWordsFrm body) : Hoare recoveryWordsFrm (Contract.hopCall a body) := by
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

elab "recovery_words_write_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``setStorage do throwError "not write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (recoveryWords_write _ _ (by unfold RecoveryWord; decide))))

theorem token_transfer_recoveryWords (dst : Address) (v : Uint256) : Hoare recoveryWordsFrm (Tokens.ERC20.transfer dst v) := by
  simp -zeta only [Tokens.ERC20.transfer,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem token_transferFrom_recoveryWords (src dst : Address) (v : Uint256) : Hoare recoveryWordsFrm (Tokens.ERC20.transferFrom src dst v) := by
  simp -zeta only [Tokens.ERC20.transferFrom,Tokens.ERC20._spendAllowance,Tokens.ERC20._approve,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

elab "recovery_words_token_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let h := c.getAppArgs.back!.consumeMData.getAppFn
  if h.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact recoveryWords_hop _ (token_transfer_recoveryWords _ _)))
  else if h.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact recoveryWords_hop _ (token_transferFrom_recoveryWords _ _ _)))
  else throwError "not token"

theorem strategy_financial_recoveryWords (e : StrategyEpochEntry) : Hoare recoveryWordsFrm e.body := by
  cases e <;> simp -zeta only [StrategyEpochEntry.body]
  all_goals repeat' (first
    | recovery_words_write_leaf
    | recovery_words_token_leaf
    | address_versions_strategy_helper
    | exact recoveryWords_view
    | exact recoveryWords_calls
    | exact recoveryWords_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem strategy_setApr_recoveryWords (ctx : Contracts.ExecutableCallContext) (apr : Uint256) : Hoare recoveryWordsFrm (IdleCreditVault._setApr ctx apr) := by
  repeat' (first
    | recovery_words_write_leaf
    | recovery_words_token_leaf
    | address_versions_strategy_helper
    | exact recoveryWords_view
    | exact recoveryWords_calls
    | exact recoveryWords_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem tranche_recoveryWords (e : TrancheEpochEntry) : Hoare recoveryWordsFrm e.body := by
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
    | recovery_words_write_leaf
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem strategy_financial_recoveryWords_nonvacuous : ∀ e ∈ EpochStrategyWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a : Address),
    recoveryWordsFrm.I (strategyEntryState s a) ∧ Hoare recoveryWordsFrm e.body ∧
    e.body (strategyEntryState s a) = .success v q ∧ RecoveryWords (strategyEntryState s a) q := by
  intro e he
  obtain ⟨s,q,v,a,hw,hi,hI,hF,h,hpost⟩ := EpochStrategyWitness.entries_nonvacuous e he
  exact ⟨s,q,v,a,trivial,strategy_financial_recoveryWords e,h,
    (strategy_financial_recoveryWords e _ _ _ trivial h).1⟩

theorem strategy_setApr_recoveryWords_nonvacuous : ∃ (s q : ContractState) (v : Unit) (a : Address),
    recoveryWordsFrm.I (strategyEntryState s a) ∧ Hoare recoveryWordsFrm (IdleCreditVault._setApr Steps.Witness.ctx 1) ∧
    IdleCreditVault._setApr Steps.Witness.ctx 1 (strategyEntryState s a) = .success v q ∧ RecoveryWords (strategyEntryState s a) q := by
  obtain ⟨s,q,v,a,hw,hi,hI,hF,h,hpost⟩ := EpochStrategyScalarWitness.entries_nonvacuous (.setApr Steps.Witness.ctx 1)
    (by simp [EpochStrategyScalarWitness.entries])
  exact ⟨s,q,v,a,trivial,strategy_setApr_recoveryWords Steps.Witness.ctx 1,h,
    (strategy_setApr_recoveryWords Steps.Witness.ctx 1 _ _ _ trivial h).1⟩

theorem tranche_recoveryWords_nonvacuous (isBB : Bool) : ∀ e ∈ EpochTrancheWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a tr : Address),
    recoveryWordsFrm.I (trancheEntryState s tr a) ∧ Hoare recoveryWordsFrm e.body ∧
    e.body (trancheEntryState s tr a) = .success v q ∧ RecoveryWords (trancheEntryState s tr a) q := by
  intro e he
  obtain ⟨s,q,v,a,tr,hw,htr,hi,hF,h,hpost⟩ := EpochTrancheWitness.entries_nonvacuous isBB e he
  exact ⟨s,q,v,a,tr,trivial,tranche_recoveryWords e,h,
    (tranche_recoveryWords e _ _ _ trivial h).1⟩



def recoveryFrm (strat tok aa : Address) : Frm where
  R := fun s t => (lifecycleScopeFrm strat tok aa).R s t ∧
    t.storageWords (.contractSlot strat.toNat 225) = s.storageWords (.contractSlot strat.toNat 225)
  I := StopInv strat tok aa
  refl := fun s => ⟨(lifecycleScopeFrm strat tok aa).refl s,rfl⟩
  trans := fun h1 h2 => ⟨(lifecycleScopeFrm strat tok aa).trans h1.1 h2.1,h2.2.trans h1.2⟩

theorem recovery_step {strat tok aa : Address} {s t : ContractState}
    (hi : (recoveryFrm strat tok aa).I s) (hr : (recoveryFrm strat tok aa).R s t) :
    (recoveryFrm strat tok aa).R s t ∧ (recoveryFrm strat tok aa).I t :=
  ⟨hr,(lifecycleScope_step hi hr.1).2⟩

theorem recovery_write {strat tok aa : Address} (n : Nat) (v : Uint256) (hn : ¬ ScopeWord n) :
    ∀ s, (recoveryFrm strat tok aa).I s → (recoveryFrm strat tok aa).R s (s.writeSlot n v) ∧
      (recoveryFrm strat tok aa).I (s.writeSlot n v) :=
  fun s hi => recovery_step hi ⟨(lifecycleScope_write n v hn s hi).1,rfl⟩

theorem recovery_view {strat tok aa : Address} : ∀ s t, (recoveryFrm strat tok aa).I s →
    (recoveryFrm strat tok aa).R s (viewRet s t) ∧ (recoveryFrm strat tok aa).I (viewRet s t) :=
  fun s t hi => recovery_step hi ⟨(lifecycleScope_view s t hi).1,rfl⟩

theorem recovery_calls {strat tok aa : Address} : ∀ s c rd, (recoveryFrm strat tok aa).I s →
    (recoveryFrm strat tok aa).R s (withCallsRd s c rd) ∧ (recoveryFrm strat tok aa).I (withCallsRd s c rd) :=
  fun s c rd hi => recovery_step hi ⟨(lifecycleScope_calls s c rd hi).1,rfl⟩

theorem recovery_event {strat tok aa : Address} : ∀ s e, (recoveryFrm strat tok aa).I s →
    (recoveryFrm strat tok aa).R s (withEvent s e) ∧ (recoveryFrm strat tok aa).I (withEvent s e) :=
  fun s e hi => recovery_step hi ⟨(lifecycleScope_event s e hi).1,rfl⟩

theorem recovery_hop {strat tok aa : Address} {α : Type} {body : Contract α} (a : Address)
    (ha : Hoare addressVersionsFrm body) (hw : Hoare wordScopeFrm body) (hd : Hoare recoveryWordsFrm body) :
    Hoare (recoveryFrm strat tok aa) (Contract.hopCall a body) := by
  intro s v t hi h
  exact recovery_step hi ⟨(lifecycleScope_hop a ha hw _ _ _ hi h).1,
    (recoveryWords_hop a hd _ _ _ trivial h).1.foreign strat.toNat 225
      (natne hi.base.this_ne_strat.symm) rfl⟩

theorem recovery_prepareResolved {strat tok aa : Address}
    (a : Address) (ctx : Contracts.ExecutableCallContext) (i : Uint256) :
    Hoare (recoveryFrm strat tok aa) (Contract.hopCall a (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i false)) := by
  have ha : Hoare addressVersionsFrm (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i false) := by
    intro s v t hi h
    exact strategy_financial_addressVersions (.prepare ctx i) s v t hi
      (by simp only [StrategyEpochEntry.body, IdleCreditVault.prepareStopEpochWithApr0, Verity.bind, Bind.bind, Pure.pure, Verity.pure, h, Prod.mk.eta]; rfl)
  have hw : Hoare wordScopeFrm (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i false) := by
    intro s v t hi h
    exact strategy_financial_wordScope (.prepare ctx i) s v t hi
      (by simp only [StrategyEpochEntry.body, IdleCreditVault.prepareStopEpochWithApr0, Verity.bind, Bind.bind, Pure.pure, Verity.pure, h, Prod.mk.eta]; rfl)
  have hd : Hoare recoveryWordsFrm (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i false) := by
    intro s v t hi h
    exact strategy_financial_recoveryWords (.prepare ctx i) s v t hi
      (by simp only [StrategyEpochEntry.body, IdleCreditVault.prepareStopEpochWithApr0, Verity.bind, Bind.bind, Pure.pure, Verity.pure, h, Prod.mk.eta]; rfl)
  exact recovery_hop a ha hw hd

theorem recovery_bind_pb0 {strat tok aa : Address} {β : Type} {k : Uint256 → Contract β}
    (hk : Hoare (recoveryFrm strat tok aa) (k 0)) :
    Hoare (recoveryFrm strat tok aa) (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>= k) := by
  intro s v t hi h
  obtain ⟨a,s1,h1,h2⟩ := bindM_success.mp h
  obtain ⟨hv,he⟩ := getStorage_inv h1
  rw [he,hv,hi.base.pb0] at h2
  exact hk _ _ _ hi h2

theorem recovery_selfCall {strat tok aa : Address} {α : Type} {body : Contract α}
    (hb : Hoare (recoveryFrm strat tok aa) body) : Hoare (recoveryFrm strat tok aa) (Contract.selfCall body) := by
  intro s v t hi h
  obtain ⟨q,hq,rfl⟩ := selfCall_success.mp h
  have hr := (hb {s with sender := s.thisAddress, msgValue := 0, returndata := []} v q
    ⟨⟨hi.base.strat_eq,hi.base.tok_eq,hi.base.this_ne_strat,hi.base.this_ne_tok,
      hi.base.tok_ne_strat,hi.base.wired,hi.base.pb0⟩,hi.aa_eq,hi.this_ne_aa,hi.aa_ne_strat⟩ hq).1
  exact recovery_step hi ⟨⟨⟨⟨rfl,rfl,hr.1.1.addr.keys⟩,hr.1.1.own,hr.1.1.foreign⟩,
    ⟨rfl,hr.1.2.own,hr.1.2.foreign⟩⟩,hr.2⟩
elab "recovery_scope_callee_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let body := c.getAppArgs.back!.consumeMData
  let head := body.getAppFn
  if head.isConstOf ``IdleCreditVault.sendInterestAndDeposits then
    evalTactic (← `(tactic| exact recovery_hop _ (strategy_financial_addressVersions (.send _ _)) (strategy_financial_wordScope (.send _ _)) (strategy_financial_recoveryWords (.send _ _))))
  else if head.isConstOf ``IdleCreditVault.collectInstantWithdrawFunds then
    evalTactic (← `(tactic| exact recovery_hop _ (strategy_financial_addressVersions (.instant _ _)) (strategy_financial_wordScope (.instant _ _)) (strategy_financial_recoveryWords (.instant _ _))))
  else if head.isConstOf ``IdleCreditVault.collectWithdrawFunds then
    evalTactic (← `(tactic| exact recovery_hop _ (strategy_financial_addressVersions (.collect _ _)) (strategy_financial_wordScope (.collect _ _)) (strategy_financial_recoveryWords (.collect _ _))))
  else if head.isConstOf ``IdleCreditVault.reserveDefaultRecovery then
    evalTactic (← `(tactic| exact recovery_hop _ (strategy_financial_addressVersions (.reserve _)) (strategy_financial_wordScope (.reserve _)) (strategy_financial_recoveryWords (.reserve _))))
  else if head.isConstOf ``IdleCreditVault.mintStrategyTokens then
    evalTactic (← `(tactic| exact recovery_hop _ (strategy_financial_addressVersions (.mint _)) (strategy_financial_wordScope (.mint _)) (strategy_financial_recoveryWords (.mint _))))
  else if head.isConstOf ``IdleCreditVault.burnStrategyTokens then
    evalTactic (← `(tactic| exact recovery_hop _ (strategy_financial_addressVersions (.burn _)) (strategy_financial_wordScope (.burn _)) (strategy_financial_recoveryWords (.burn _))))
  else if head.isConstOf ``IdleCreditVault.deposit then
    evalTactic (← `(tactic| exact recovery_hop _ (strategy_financial_addressVersions (.deposit _ _)) (strategy_financial_wordScope (.deposit _ _)) (strategy_financial_recoveryWords (.deposit _ _))))
  else if head.isConstOf ``IdleCreditVault.setAprsWithBuffer then
    evalTactic (← `(tactic| exact recovery_hop _ (strategy_financial_addressVersions (.apr _ _ _ _)) (strategy_financial_wordScope (.apr _ _ _ _)) (strategy_financial_recoveryWords (.apr _ _ _ _))))
  else if head.isConstOf ``IdleCreditVault.prepareStopEpochWithApr0 then
    evalTactic (← `(tactic| exact recovery_hop _ (strategy_financial_addressVersions (.prepare _ _)) (strategy_financial_wordScope (.prepare _ _)) (strategy_financial_recoveryWords (.prepare _ _))))
  else if head.isConstOf ``IdleCreditVault.prepareStopEpochWithApr0Resolved then
    evalTactic (← `(tactic| exact recovery_prepareResolved _ _ _))
  else if head.isConstOf ``IdleCreditVault._setApr then
    evalTactic (← `(tactic| exact recovery_hop _ (strategy_setApr_addressVersions _ _) (strategy_setApr_wordScope _ _) (strategy_setApr_recoveryWords _ _)))
  else if head.isConstOf ``Tokens.IdleCDOTranche.mint then
    evalTactic (← `(tactic| exact recovery_hop _ (tranche_addressVersions (.mint _ _)) (tranche_wordScope (.mint _ _)) (tranche_recoveryWords (.mint _ _))))
  else if head.isConstOf ``Tokens.IdleCDOTranche.burn then
    evalTactic (← `(tactic| exact recovery_hop _ (tranche_addressVersions (.burn _ _)) (tranche_wordScope (.burn _ _)) (tranche_recoveryWords (.burn _ _))))
  else throwError "not checked callee"

elab "recovery_scope_write_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``setStorage do throwError "not write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (recovery_write _ _ (by unfold ScopeWord; decide))))

elab "recovery_scope_token_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let h := c.getAppArgs.back!.consumeMData.getAppFn
  if h.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact recovery_hop _ (token_transfer_addressVersions _ _) (token_transfer_wordScope _ _) (token_transfer_recoveryWords _ _)))
  else if h.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact recovery_hop _ (token_transferFrom_addressVersions _ _ _) (token_transferFrom_wordScope _ _ _) (token_transferFrom_recoveryWords _ _ _)))
  else throwError "not token"

elab "recovery_scope_structural" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  let h := c.getAppFn
  if h.isConstOf ``Bind.bind || h.isConstOf ``Verity.bind then
    let bound := c.getAppArgs[c.getAppArgs.size - 2]!.consumeMData
    if bound.getAppFn.isConstOf ``getStorage then
      if ← isDefEq bound.getAppArgs.back! (← elabTerm (← `(IdleCDOEpochVariant.isProgrammableBorrower)) none) then
        evalTactic (← `(tactic| refine recovery_bind_pb0 ?_; simp -zeta only [bne_self_eq_false, Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, ↓reduceIte]))
      else evalTactic (← `(tactic| funds_structural))
    else evalTactic (← `(tactic| funds_structural))
  else if h.isConstOf ``Contract.tryWith then
    evalTactic (← `(tactic| refine Hoare.tryWith' ?_ (fun _ => ?_) (fun _ => ?_)))
  else if h.isConstOf ``Contract.selfCall then
    evalTactic (← `(tactic| refine recovery_selfCall ?_))
  else evalTactic (← `(tactic| funds_structural))

theorem startEpoch_recovery_frame (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (recoveryFrm strat tok aa) (IdleCDOEpochVariant.startEpoch ctx) := by
  repeat' (first
    | recovery_scope_write_leaf
    | recovery_scope_token_leaf
    | recovery_scope_callee_leaf
    | address_versions_cdo_helper
    | exact recovery_view
    | exact recovery_calls
    | exact recovery_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | recovery_scope_structural
    | apply_assumption
    | hoare_step)


theorem startEpoch_preserves_DefaultPhase (ctx : Contracts.ExecutableCallContext)
    {s t : ContractState} (hw : DeploymentWiring s) (hi : DefaultPhase s)
    (h : IdleCDOEpochVariant.startEpoch ctx s = .success () t) : DefaultPhase t := by
  have hd := startEpoch_requires_defaulted_zero h
  have hn : ¬ recoveryFinalized s := fun hf => hi.finalized_defaulted hf hd
  have hr := (startEpoch_recovery_frame (strategyOf s) (tokenOf s) (aaOf s) ctx
    s () t (deployment_stopInv hw) h).1
  have hs : strategyOf t = strategyOf s := by
    unfold strategyOf
    exact congrArg wordToAddress (hr.1.1.addr.keys (.addr strategySlot) trivial)
  have hnt : ¬ recoveryFinalized t := by
    simpa only [recoveryFinalized,hs,hr.2] using hn
  exact ⟨fun hf => False.elim (hnt hf),fun hf => False.elim (hnt hf),
    startEpoch_establishes_DefaultStopped ctx hw h,
    fun _ _ => startEpoch_nonzero_endDate hw h⟩

namespace StartDefaultPhaseWitness
open Steps.Witness

theorem before_phase (caught : Bool) : DefaultPhase (StartDefaultStoppedWitness.before caught) := by
  have hf : ¬ recoveryFinalized (StartDefaultStoppedWitness.before caught) := by
    cases caught <;> unfold recoveryFinalized <;> decide +kernel
  have hd : (StartDefaultStoppedWitness.before caught).readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
    cases caught <;> decide +kernel
  exact ⟨fun h => False.elim (hf h),fun h => False.elim (hf h),
    fun h => False.elim (h hd),fun h _ => False.elim (h hd)⟩

theorem branches_nonvacuous (caught : Bool) : ∃ s t,
    DeploymentWiring s ∧ DefaultPhase s ∧
    (recoveryFrm (strategyOf s) (tokenOf s) (aaOf s)).I s ∧
    Hoare (recoveryFrm (strategyOf s) (tokenOf s) (aaOf s)) (IdleCDOEpochVariant.startEpoch ctx) ∧
    IdleCDOEpochVariant.startEpoch ctx s = .success () t ∧ DefaultPhase t ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = (if caught then 1 else 0) ∧
    ¬ recoveryFinalized t ∧ t.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 := by
  have hw : DeploymentWiring (StartDefaultStoppedWitness.before caught) := by
    cases caught
    · exact EpochEndWitness.before_wiring
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · constructor <;> decide +kernel
      all_goals decide +kernel
  have hok : okB ((IdleCDOEpochVariant.startEpoch ctx).run (StartDefaultStoppedWitness.before caught)) = true := by
    cases caught <;> decide +kernel
  obtain ⟨v,h⟩ := Interest1Stop.Episode.runPost_success _ _ hok
  cases v
  have hf : (StartDefaultStoppedWitness.after caught).readSlot IdleCDOEpochVariant.defaulted.slot =
      (if caught then 1 else 0) := by cases caught <;> decide +kernel
  have hi := before_phase caught
  have ht := startEpoch_preserves_DefaultPhase ctx hw hi h
  have hR := (startEpoch_recovery_frame (strategyOf (StartDefaultStoppedWitness.before caught))
    (tokenOf (StartDefaultStoppedWitness.before caught)) (aaOf (StartDefaultStoppedWitness.before caught)) ctx
    _ () _ (deployment_stopInv hw) h).1
  have hs : strategyOf (StartDefaultStoppedWitness.after caught) = strategyOf (StartDefaultStoppedWitness.before caught) := by
    unfold strategyOf
    exact congrArg wordToAddress (hR.1.1.addr.keys (.addr strategySlot) trivial)
  have hn : ¬ recoveryFinalized (StartDefaultStoppedWitness.after caught) := by
    cases caught <;> unfold recoveryFinalized <;> decide +kernel
  exact ⟨StartDefaultStoppedWitness.before caught,StartDefaultStoppedWitness.after caught,
    hw,hi,deployment_stopInv hw,startEpoch_recovery_frame _ _ _ _,h,ht,hf,hn,
    startEpoch_nonzero_endDate hw h⟩

theorem token_nonvacuous : ∃ s t u v w,
    recoveryWordsFrm.I s ∧ Tokens.ERC20.transfer user 1 s = .success v t ∧
    Tokens.ERC20.transferFrom cdo user 1 s = .success w u ∧ RecoveryWords s t ∧ RecoveryWords s u := by
  obtain ⟨s,t,u,v,w,_,ht,hf,_,_,_,_⟩ := LossStopWordsWitness.token_nonvacuous
  exact ⟨s,t,u,v,w,trivial,ht,hf,(token_transfer_recoveryWords user 1 _ _ _ trivial ht).1,
    (token_transferFrom_recoveryWords cdo user 1 _ _ _ trivial hf).1⟩

end StartDefaultPhaseWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
