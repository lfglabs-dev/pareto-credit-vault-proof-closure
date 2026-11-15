import ParetoCreditVault.Audit.Verity.Source.InvariantLossStopWords
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

/-- Fixed strategy coordinates while the stop carries its wiring. Strictness
is selected at transaction boundaries; the collection phase uses <=. -/
def ParkedLoss (strict : Bool) (strat : Address) (s : ContractState) : Prop :=
  ∀ e : Uint256, s.storageWords (.scoped strat.toNat (.mapUint 230 e)) ≠ 0 →
    if strict then e.val < (s.storageWords (.contractSlot strat.toNat 216)).val
    else e.val ≤ (s.storageWords (.contractSlot strat.toNat 216)).val

structure LossStopInv (cdo strat tok aa : Address) (strict running : Bool) (s : ContractState) : Prop where
  scope : StopInv strat tok aa s
  root : s.thisAddress = cdo
  strategyCdo : stratTok s strat 205 = cdo
  underlying : stratTok s strat 204 = tok
  price : ParkedLoss strict strat s
  running : running = true → s.readSlot 286 ≠ 0

def lossStopFrm (cdo strat tok aa : Address) (strict running : Bool) : Frm where
  R := (lifecycleScopeFrm strat tok aa).R
  I := LossStopInv cdo strat tok aa strict running
  refl := (lifecycleScopeFrm strat tok aa).refl
  trans := (lifecycleScopeFrm strat tok aa).trans

theorem lossStop_step {cdo strat tok aa : Address} {strict running : Bool} {s t : ContractState}
    (hi : (lossStopFrm cdo strat tok aa strict running).I s)
    (hr : (lossStopFrm cdo strat tok aa strict running).R s t)
    (hp : ParkedLoss strict strat t) (hRun : running = true → t.readSlot 286 ≠ 0) :
    (lossStopFrm cdo strat tok aa strict running).R s t ∧
    (lossStopFrm cdo strat tok aa strict running).I t := by
  refine ⟨hr,⟨(lifecycleScope_step hi.scope hr).2,hr.1.addr.this_eq.trans hi.root,?_,?_,hp,hRun⟩⟩
  unfold stratTok
  rw [hr.1.addr.keys (.scoped strat.toNat (.addr 205)) (natne hi.scope.base.this_ne_strat.symm)]
  exact hi.strategyCdo
  unfold stratTok
  rw [hr.1.addr.keys (.scoped strat.toNat (.addr 204)) (natne hi.scope.base.this_ne_strat.symm)]
  exact hi.underlying

theorem ParkedLoss.transport {strict : Bool} {strat : Address} {s t : ContractState}
    (hi : ParkedLoss strict strat s)
    (hm : ∀ e, t.storageWords (.scoped strat.toNat (.mapUint 230 e)) = s.storageWords (.scoped strat.toNat (.mapUint 230 e)))
    (he : t.storageWords (.contractSlot strat.toNat 216) = s.storageWords (.contractSlot strat.toNat 216)) :
    ParkedLoss strict strat t := by
  intro e hn
  rw [he]
  exact hi e (by simpa only [hm e] using hn)

theorem lossStop_write {cdo strat tok aa : Address} {strict running : Bool} (n : Nat) (v : Uint256)
    (hn : ¬ ScopeWord n) (hRun : running = false ∨ n ≠ 286) :
    ∀ s, (lossStopFrm cdo strat tok aa strict running).I s →
      (lossStopFrm cdo strat tok aa strict running).R s (s.writeSlot n v) ∧
      (lossStopFrm cdo strat tok aa strict running).I (s.writeSlot n v) := by
  intro s hi
  apply lossStop_step hi (lifecycleScope_write n v hn s hi.scope).1
  · exact hi.price
  · intro h
    have hne : n ≠ 286 := hRun.resolve_left (by simpa only [h] using Bool.noConfusion)
    rw [ContractState.readSlot_writeSlot_other s hne.symm v]
    exact hi.running h

theorem lossStop_view {cdo strat tok aa : Address} {strict running : Bool} :
    ∀ s t, (lossStopFrm cdo strat tok aa strict running).I s →
      (lossStopFrm cdo strat tok aa strict running).R s (viewRet s t) ∧
      (lossStopFrm cdo strat tok aa strict running).I (viewRet s t) :=
  fun s t hi => lossStop_step hi (lifecycleScope_view s t hi.scope).1 hi.price hi.running

theorem lossStop_calls {cdo strat tok aa : Address} {strict running : Bool} :
    ∀ s c rd, (lossStopFrm cdo strat tok aa strict running).I s →
      (lossStopFrm cdo strat tok aa strict running).R s (withCallsRd s c rd) ∧
      (lossStopFrm cdo strat tok aa strict running).I (withCallsRd s c rd) :=
  fun s c rd hi => lossStop_step hi (lifecycleScope_calls s c rd hi.scope).1 hi.price hi.running

theorem lossStop_event {cdo strat tok aa : Address} {strict running : Bool} :
    ∀ s e, (lossStopFrm cdo strat tok aa strict running).I s →
      (lossStopFrm cdo strat tok aa strict running).R s (withEvent s e) ∧
      (lossStopFrm cdo strat tok aa strict running).I (withEvent s e) :=
  fun s e hi => lossStop_step hi (lifecycleScope_event s e hi.scope).1 hi.price hi.running

theorem lossStop_lift {cdo strat tok aa : Address} {strict running : Bool} {α : Type} {body : Contract α}
    (ha : Hoare (lifecycleScopeFrm strat tok aa) body) (hl : Hoare lossWordsFrm body)
    (hr : Hoare (stopFrm strat tok aa runningKeep) body) :
    Hoare (lossStopFrm cdo strat tok aa strict running) body := by
  intro s v t hi h
  have hscope := (ha _ _ _ hi.scope h).1
  have hwords := (hl _ _ _ trivial h).1
  exact lossStop_step hi hscope
    (hi.price.transport (hwords.foreignPrice _ (natne hi.scope.base.this_ne_strat.symm))
      (hwords.foreignCounter _ (natne hi.scope.base.this_ne_strat.symm)))
    (fun hRun => by
      rw [(hr _ _ _ hi.scope h).1.keep_eq 286 (Or.inl rfl)]
      exact hi.running hRun)

theorem lossStop_hop {cdo strat tok aa : Address} {strict running : Bool} {α : Type} {body : Contract α}
    (a : Address) (ha : Hoare addressVersionsFrm body) (hw : Hoare wordScopeFrm body)
    (hl : Hoare lossWordsFrm body) (hr : Hoare (stopFrm strat tok aa runningKeep) (Contract.hopCall a body)) :
    Hoare (lossStopFrm cdo strat tok aa strict running) (Contract.hopCall a body) :=
  lossStop_lift (lifecycleScope_hop a ha hw) (lossWords_hop a hl) hr

theorem lossStop_prepareResolved {cdo strat tok aa : Address} {strict running : Bool}
    (a : Address) (ctx : Contracts.ExecutableCallContext) (i : Uint256)
    (hr : Hoare (stopFrm strat tok aa runningKeep) (Contract.hopCall a (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i false))) :
    Hoare (lossStopFrm cdo strat tok aa strict running) (Contract.hopCall a (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i false)) := by
  have ha : Hoare addressVersionsFrm (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i false) := by
    intro s v t hi h
    exact strategy_financial_addressVersions (.prepare ctx i) s v t hi
      (by simp only [StrategyEpochEntry.body, IdleCreditVault.prepareStopEpochWithApr0, Verity.bind, Bind.bind, Pure.pure, Verity.pure, h, Prod.mk.eta]; rfl)
  have hw : Hoare wordScopeFrm (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i false) := by
    intro s v t hi h
    exact strategy_financial_wordScope (.prepare ctx i) s v t hi
      (by simp only [StrategyEpochEntry.body, IdleCreditVault.prepareStopEpochWithApr0, Verity.bind, Bind.bind, Pure.pure, Verity.pure, h, Prod.mk.eta]; rfl)
  have hl : Hoare lossWordsFrm (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i false) := by
    intro s v t hi h
    exact strategy_financial_lossWords (.prepare ctx i) trivial s v t hi
      (by simp only [StrategyEpochEntry.body, IdleCreditVault.prepareStopEpochWithApr0, Verity.bind, Bind.bind, Pure.pure, Verity.pure, h, Prod.mk.eta]; rfl)
  exact lossStop_hop a ha hw hl hr

theorem lossStop_pb0 {cdo strat tok aa : Address} {strict running : Bool} {β : Type} {k : Uint256 → Contract β}
    (hk : Hoare (lossStopFrm cdo strat tok aa strict running) (k 0)) :
    Hoare (lossStopFrm cdo strat tok aa strict running) (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>= k) := by
  intro s v t hi h
  obtain ⟨a,u,hg,hk'⟩ := bindM_success.mp h
  obtain ⟨rfl,rfl⟩ := getStorage_inv hg
  rw [hi.scope.base.pb0] at hk'
  exact hk _ _ _ hi hk'

theorem lossStop_selfCall {cdo strat tok aa : Address} {strict running : Bool} {α : Type} {body : Contract α}
    (hb : Hoare (lossStopFrm cdo strat tok aa strict running) body) :
    Hoare (lossStopFrm cdo strat tok aa strict running) (Contract.selfCall body) := by
  intro s v t hi h
  obtain ⟨q,hq,rfl⟩ := selfCall_success.mp h
  have hr := hb {s with sender := s.thisAddress,msgValue := 0,returndata := []} v q
    ⟨⟨⟨hi.scope.base.strat_eq,hi.scope.base.tok_eq,hi.scope.base.this_ne_strat,hi.scope.base.this_ne_tok,
      hi.scope.base.tok_ne_strat,hi.scope.base.wired,hi.scope.base.pb0⟩,hi.scope.aa_eq,hi.scope.this_ne_aa,hi.scope.aa_ne_strat⟩,
      hi.root,hi.strategyCdo,hi.underlying,hi.price,hi.running⟩ hq
  refine ⟨⟨⟨⟨rfl,rfl,hr.1.1.addr.keys⟩,hr.1.1.own,hr.1.1.foreign⟩,
    ⟨rfl,hr.1.2.own,hr.1.2.foreign⟩⟩,?_⟩
  exact ⟨⟨⟨hr.2.scope.base.strat_eq,hr.2.scope.base.tok_eq,hi.scope.base.this_ne_strat,hi.scope.base.this_ne_tok,
    hr.2.scope.base.tok_ne_strat,⟨by change _ ≠ s.thisAddress.toNat; rw [← hr.1.1.addr.this_eq]; exact hr.2.scope.base.wired.1,by change _ ≠ s.thisAddress.toNat; rw [← hr.1.1.addr.this_eq]; exact hr.2.scope.base.wired.2⟩,hr.2.scope.base.pb0⟩,hr.2.scope.aa_eq,hi.scope.this_ne_aa,
    hr.2.scope.aa_ne_strat⟩,hi.root,hr.2.strategyCdo,hr.2.underlying,hr.2.price,hr.2.running⟩

theorem lossStop_read_stop {cdo strat tok aa : Address} {strict running : Bool} {a : Address} {f : StorageSlot Address}
    (ha : ∃ s, (lossStopFrm cdo strat tok aa strict running).I s ∧ a = s.readAddrSlot f.slot) :
    ∃ s, (stopFrm strat tok aa runningKeep).I s ∧ a = s.readAddrSlot f.slot := by
  obtain ⟨s,hi,ha⟩ := ha
  exact ⟨s,hi.scope,ha⟩

elab "loss_stop_callee_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let head := c.getAppArgs.back!.consumeMData.getAppFn
  if head.isConstOf ``IdleCreditVault.mintStrategyTokens then
    evalTactic (← `(tactic| exact lossStop_hop _ (strategy_financial_addressVersions (.mint _)) (strategy_financial_wordScope (.mint _)) (strategy_financial_lossWords (.mint _) trivial) (stop_hop_strategy (lossStop_read_stop (by assumption)) (fun x => mintStrategyTokens_frame x _))))
  else if head.isConstOf ``IdleCreditVault.burnStrategyTokens then
    evalTactic (← `(tactic| exact lossStop_hop _ (strategy_financial_addressVersions (.burn _)) (strategy_financial_wordScope (.burn _)) (strategy_financial_lossWords (.burn _) trivial) (stop_hop_strategy (lossStop_read_stop (by assumption)) (fun x => burnStrategyTokens_frame x _))))
  else if head.isConstOf ``IdleCreditVault.setAprsWithBuffer then
    evalTactic (← `(tactic| exact lossStop_hop _ (strategy_financial_addressVersions (.apr _ _ _ _)) (strategy_financial_wordScope (.apr _ _ _ _)) (strategy_financial_lossWords (.apr _ _ _ _) trivial) (stop_hop_strategy (lossStop_read_stop (by assumption)) (fun x => setAprsWithBuffer_frame x _ _ _ _))))
  else if head.isConstOf ``IdleCreditVault.prepareStopEpochWithApr0 then
    evalTactic (← `(tactic| exact lossStop_hop _ (strategy_financial_addressVersions (.prepare _ _)) (strategy_financial_wordScope (.prepare _ _)) (strategy_financial_lossWords (.prepare _ _) trivial) (stop_hop_strategy (lossStop_read_stop (by assumption)) (fun x => prepareStopEpochWithApr0_frame x _ _))))
  else if head.isConstOf ``IdleCreditVault.prepareStopEpochWithApr0Resolved then
    evalTactic (← `(tactic| exact lossStop_prepareResolved _ _ _ (stop_hop_strategy (lossStop_read_stop (by assumption)) (fun x => prepareStopEpochWithApr0Resolved_frame x _ _ _))))
  else if head.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact lossStop_hop _ (token_transfer_addressVersions _ _) (token_transfer_wordScope _ _) (token_transfer_lossWords _ _) (stop_hop_token (lossStop_read_stop (by assumption)) (erc20_transfer_mapOnly _ _))))
  else if head.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact lossStop_hop _ (token_transferFrom_addressVersions _ _ _) (token_transferFrom_wordScope _ _ _) (token_transferFrom_lossWords _ _ _) (stop_hop_token (lossStop_read_stop (by assumption)) (erc20_transferFrom_mapOnly _ _ _))))
  else if head.isConstOf ``Tokens.IdleCDOTranche.mint then
    evalTactic (← `(tactic| exact lossStop_hop _ (tranche_addressVersions (.mint _ _)) (tranche_wordScope (.mint _ _)) (tranche_mint_lossWords _ _) (stop_hop_tranche (lossStop_read_stop (by assumption)) (tranche_mint_plain _ _))))
  else throwError "not stable stop callee"

elab "loss_stop_write_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``setStorage do throwError "not write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (lossStop_write _ _ (by unfold ScopeWord; decide) (by first | exact Or.inl rfl | exact Or.inr (by decide)))))

elab "loss_stop_structural" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  let h := c.getAppFn
  if h.isConstOf ``Bind.bind || h.isConstOf ``Verity.bind then
    let bound := c.getAppArgs[c.getAppArgs.size - 2]!.consumeMData
    if bound.getAppFn.isConstOf ``getStorage then
      if ← isDefEq bound.getAppArgs.back! (← elabTerm (← `(IdleCDOEpochVariant.isProgrammableBorrower)) none) then
        evalTactic (← `(tactic| refine lossStop_pb0 ?_; simp -zeta only [bne_self_eq_false,Bool.false_eq_true,Bool.and_false,Bool.false_and,Bool.and_true,Bool.true_and,↓reduceIte]))
      else evalTactic (← `(tactic| stop_structural))
    else evalTactic (← `(tactic| stop_structural))
  else if h.isConstOf ``Contract.selfCall then
    evalTactic (← `(tactic| refine lossStop_selfCall ?_))
  else evalTactic (← `(tactic| stop_structural))

macro "loss_stop_frame" : tactic => `(tactic| repeat' (first
  | loss_stop_write_leaf
  | loss_stop_callee_leaf
  | address_versions_cdo_helper
  | exact lossStop_view
  | exact lossStop_calls
  | exact lossStop_event
  | exact hoare_mulI _ _ _
  | exact hoare_divI _ _ _
  | epoch_zeta_scalar
  | epoch_guarded_jp
  | loss_stop_structural
  | apply_assumption
  | hoare_step))

theorem lossStop_get {cdo strat tok aa : Address} {strict running : Bool} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (lossStopFrm cdo strat tok aa strict running) (IdleCDOEpochVariant.getFundsFromBorrower ctx amount) := by
  loss_stop_frame

theorem lossStop_accounting {cdo strat tok aa : Address} {strict running : Bool} (ctx : Contracts.ExecutableCallContext) :
    Hoare (lossStopFrm cdo strat tok aa strict running) (IdleCDOEpochVariant._updateAccounting ctx) := by
  loss_stop_frame

theorem lossStop_forced {cdo strat tok aa : Address} {strict running : Bool} (ctx : Contracts.ExecutableCallContext) :
    Hoare (lossStopFrm cdo strat tok aa strict running) (IdleCDOEpochVariant._forceUpdateAccounting ctx) := by
  loss_stop_frame

theorem lossStop_skim {cdo strat tok aa : Address} {strict running : Bool} (ctx : Contracts.ExecutableCallContext) :
    Hoare (lossStopFrm cdo strat tok aa strict running) (IdleCDOEpochVariant._skimDonatedAssets ctx) := by
  loss_stop_frame

namespace LossStopScopeWitness
open Steps.StopWitness Steps.StopFundedWitness

def before := { fundedState with sender := cdoAddr }

theorem before_inv (strict running : Bool) : LossStopInv cdoAddr stratAddr tokAddr aaAddr strict running before := by
  refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel,?_,fun _ => by decide +kernel⟩
  · constructor
    · constructor
      all_goals first | exact ⟨by decide +kernel,by decide +kernel⟩ | decide +kernel
    all_goals decide +kernel
  · intro e hn
    have hsn : stratAddr.toNat = 3 := by decide +kernel
    have htn : tokAddr.toNat = 4 := by decide +kernel
    have han : aaAddr.toNat = 5 := by decide +kernel
    have hbn : bbAddr.toNat = 6 := by decide +kernel
    have hcn : cdoAddr.toNat = 7 := by decide +kernel
    have hz : before.storageWords (.scoped stratAddr.toNat (.mapUint 230 e)) = 0 := by
      simp [before,fundedState,word,stopState,Links.writeKey,Links.writeScopedAddr,
        ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.writeContractSlot,ContractState.withStorageWords,
        defaultState,hsn,htn,han,hbn,hcn]
    exact False.elim (hn hz)

theorem simultaneous_nonvacuous (strict running : Bool) : ∃ s t u q r v,
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr strict running).I s ∧
    IdleCDOEpochVariant.getFundsFromBorrower ctx 1 s = .success () t ∧
    IdleCDOEpochVariant._updateAccounting ctx s = .success v u ∧
    IdleCDOEpochVariant._forceUpdateAccounting ctx s = .success () q ∧
    IdleCDOEpochVariant._skimDonatedAssets ctx s = .success () r ∧
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr strict running).I t ∧
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr strict running).I u ∧
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr strict running).I q ∧
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr strict running).I r := by
  have hg : Steps.Witness.okB ((IdleCDOEpochVariant.getFundsFromBorrower ctx 1).run before) = true := by decide +kernel
  have ha : Steps.Witness.okB ((IdleCDOEpochVariant._updateAccounting ctx).run before) = true := by decide +kernel
  have hf : Steps.Witness.okB ((IdleCDOEpochVariant._forceUpdateAccounting ctx).run before) = true := by decide +kernel
  have hs : Steps.Witness.okB ((IdleCDOEpochVariant._skimDonatedAssets ctx).run before) = true := by decide +kernel
  obtain ⟨x,t,hg⟩ := Steps.Witness.ok_of_okB hg; cases x
  obtain ⟨v,u,ha⟩ := Steps.Witness.ok_of_okB ha
  obtain ⟨x,q,hf⟩ := Steps.Witness.ok_of_okB hf; cases x
  obtain ⟨x,r,hs⟩ := Steps.Witness.ok_of_okB hs; cases x
  have hg := run_success_iff.mp hg
  have ha := run_success_iff.mp ha
  have hf := run_success_iff.mp hf
  have hs := run_success_iff.mp hs
  have hi := before_inv strict running
  exact ⟨before,t,u,q,r,v,hi,hg,ha,hf,hs,
    (lossStop_get ctx 1 _ _ _ hi hg).2,(lossStop_accounting ctx _ _ _ hi ha).2,
    (lossStop_forced ctx _ _ _ hi hf).2,(lossStop_skim ctx _ _ _ hi hs).2⟩

theorem hop_nonvacuous (strict running : Bool) : ∃ s t v,
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr strict running).I s ∧
    Hoare addressVersionsFrm (Tokens.ERC20.transferFrom borrowerAddr cdoAddr 1) ∧
    Hoare wordScopeFrm (Tokens.ERC20.transferFrom borrowerAddr cdoAddr 1) ∧
    Hoare lossWordsFrm (Tokens.ERC20.transferFrom borrowerAddr cdoAddr 1) ∧
    Hoare (stopFrm stratAddr tokAddr aaAddr runningKeep)
      (Contract.hopCall tokAddr (Tokens.ERC20.transferFrom borrowerAddr cdoAddr 1)) ∧
    Contract.hopCall tokAddr (Tokens.ERC20.transferFrom borrowerAddr cdoAddr 1) s = .success v t ∧
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr strict running).I t := by
  have hi := before_inv strict running
  have hb := token_transferFrom_lossWords borrowerAddr cdoAddr 1
  have ha := token_transferFrom_addressVersions borrowerAddr cdoAddr 1
  have hw := token_transferFrom_wordScope borrowerAddr cdoAddr 1
  have hr : Hoare (stopFrm stratAddr tokAddr aaAddr runningKeep)
      (Contract.hopCall tokAddr (Tokens.ERC20.transferFrom borrowerAddr cdoAddr 1)) :=
    stop_hop_token ⟨before,hi.scope,hi.scope.base.tok_eq.symm⟩ (erc20_transferFrom_mapOnly borrowerAddr cdoAddr 1)
  have hok : Steps.Witness.okB ((Contract.hopCall tokAddr (Tokens.ERC20.transferFrom borrowerAddr cdoAddr 1)).run before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have h := run_success_iff.mp h
  exact ⟨before,t,v,hi,ha,hw,hb,hr,h,(lossStop_hop tokAddr ha hw hb hr _ _ _ hi h).2⟩

theorem self_nonvacuous (strict running : Bool) : ∃ s t,
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr strict running).I s ∧
    Hoare (lossStopFrm cdoAddr stratAddr tokAddr aaAddr strict running) (IdleCDOEpochVariant.getFundsFromBorrower ctx 1) ∧
    Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx 1) s = .success () t ∧
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr strict running).I t := by
  have hi := before_inv strict running
  have hok : Steps.Witness.okB ((Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx 1)).run before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  cases v
  have h := run_success_iff.mp h
  exact ⟨before,t,hi,lossStop_get ctx 1,h,(lossStop_selfCall (lossStop_get ctx 1) _ _ _ hi h).2⟩
end LossStopScopeWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant



