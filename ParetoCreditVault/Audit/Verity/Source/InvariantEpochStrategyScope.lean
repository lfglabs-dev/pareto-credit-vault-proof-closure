import ParetoCreditVault.Audit.Verity.Source.InvariantEpochTrancheEntries

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Steps.Witness
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def strategyCdoFrm (root : Address) : Frm where
  R := fun s t => t.readAddrSlot IdleCreditVault.idleCDO.slot = s.readAddrSlot IdleCreditVault.idleCDO.slot
  I := fun s => s.readAddrSlot IdleCreditVault.idleCDO.slot = root
  refl := fun _ => rfl
  trans := fun h1 h2 => h2.trans h1

theorem strategyCdo_step {root : Address} {s t : ContractState}
    (hi : (strategyCdoFrm root).I s) (hr : (strategyCdoFrm root).R s t) :
    (strategyCdoFrm root).R s t ∧ (strategyCdoFrm root).I t := ⟨hr,hr.trans hi⟩

theorem strategyCdo_setAddr (root : Address) (f : StorageSlot Address) (v : Address)
    (ha : f.slot ≠ IdleCreditVault.idleCDO.slot ∨ v = root) :
    Hoare (strategyCdoFrm root) (setStorageAddr f v) := by
  intro s u t hi h
  obtain rfl := setStorageAddr_inv h
  apply strategyCdo_step hi
  rcases ha with ha | rfl
  · simp [strategyCdoFrm,ContractState.readAddrSlot,ContractState.storageAddr,
      ContractState.writeAddrSlot,Ne.symm ha]
  · by_cases hn : f.slot = IdleCreditVault.idleCDO.slot
    · rw [hn]
      simpa only [strategyCdoFrm,ContractState.readAddrSlot_writeAddrSlot_same] using hi.symm
    · simp [strategyCdoFrm,ContractState.readAddrSlot,ContractState.storageAddr,
        ContractState.writeAddrSlot,Ne.symm hn]

theorem strategyCdo_setWord (root : Address) (f : StorageSlot Uint256) (v : Uint256) :
    Hoare (strategyCdoFrm root) (setStorage f v) := by
  intro s u t hi h
  obtain rfl := setStorage_inv h
  exact strategyCdo_step hi (readAddrSlot_writeSlot s f.slot IdleCreditVault.idleCDO.slot v)

theorem strategyCdo_tokenHop {root a : Address} {α : Type} {body : Contract α}
    (hb : Hoare mapFrm body) : Hoare (strategyCdoFrm root) (Contract.hopCall a body) := by
  intro s v r hi h
  by_cases he : s.thisAddress = a
  · unfold Contract.hopCall at h
    rw [if_pos he] at h
    obtain ⟨t,ht,rfl⟩ := selfCall_success.mp h
    have hm := (hb _ _ _ trivial ht).1
    apply strategyCdo_step hi
    exact mapOnly_readAddrSlot hm _
  · obtain ⟨t,ht,rfl⟩ := (hopCall_success he).mp h
    have hm := (hb _ _ _ trivial ht).1
    have hp := hopCall_plain (A := fun c => c ≠ s.thisAddress.toNat) (callee := a)
      (fun e => e rfl) (mapOnly_keyAgree hm)
    apply strategyCdo_step hi
    exact congrArg wordToAddress (hp (.addr IdleCreditVault.idleCDO.slot) rfl)

elab "strategy_cdo_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  let head := c.getAppFn
  if head.isConstOf ``Verity.setStorage then
    evalTactic (← `(tactic| exact strategyCdo_setWord _ _ _))
  else if head.isConstOf ``Verity.setStorageAddr then
    evalTactic (← `(tactic| exact strategyCdo_setAddr _ _ _ (by first | exact Or.inl (by decide) | exact Or.inr (by assumption))))
  else if head.isConstOf ``Contract.hopCall then
    let body := c.getAppArgs.back!.consumeMData
    if body.getAppFn.isConstOf ``Tokens.ERC20.transfer then
      evalTactic (← `(tactic| exact strategyCdo_tokenHop (erc20_transfer_mapOnly _ _)))
    else if body.getAppFn.isConstOf ``Tokens.ERC20.transferFrom then
      evalTactic (← `(tactic| exact strategyCdo_tokenHop (erc20_transferFrom_mapOnly _ _ _)))
    else throwError "not token hop"
  else if head.isConst && head.constName!.toString.startsWith "ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault." then
    evalTactic (← `(tactic| unfold $(mkIdent head.constName!)))
  else throwError "not a strategy helper"


def StrategyScalarEntry.CdoScope (e : StrategyScalarEntry) (root : Address) : Prop :=
  match e with | .whitelist a => a = root | _ => True

instance (e : StrategyScalarEntry) (root : Address) : Decidable (e.CdoScope root) := by
  cases e <;> unfold StrategyScalarEntry.CdoScope <;> infer_instance

theorem strategy_financial_cdo_frame (e : StrategyEpochEntry) (root : Address) :
    Hoare (strategyCdoFrm root) e.body := by
  cases e <;> simp only [StrategyEpochEntry.body]
  all_goals repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | strategy_cdo_leaf
    | hoare_step
    | apply_assumption)
  all_goals intros
  all_goals apply strategyCdo_step (by assumption)
  all_goals rfl

theorem strategy_scalar_cdo_frame (e : StrategyScalarEntry) (root : Address)
    (hs : e.CdoScope root) : Hoare (strategyCdoFrm root) e.body := by
  cases e <;> simp only [StrategyScalarEntry.body]
  all_goals simp only [StrategyScalarEntry.CdoScope] at hs
  all_goals repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | strategy_cdo_leaf
    | hoare_step
    | apply_assumption)
  all_goals intros
  all_goals apply strategyCdo_step (by assumption)
  all_goals rfl

theorem strategy_request_cdo_frame (e : StrategyRequestEntry) (root : Address) :
    Hoare (strategyCdoFrm root) e.body := by
  cases e <;> simp only [StrategyRequestEntry.body]
  all_goals repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | strategy_cdo_leaf
    | hoare_step
    | apply_assumption)
  all_goals intros
  all_goals apply strategyCdo_step (by assumption)
  all_goals rfl

theorem strategy_entry_cdo_scope {s : ContractState} (caller : Address) (hw : DeploymentWiring s) :
    (strategyCdoFrm s.thisAddress).I (strategyEntryState s caller) := hw.cdo.strat_cdo

theorem strategy_entry_foreign_scope {s : ContractState} (x caller : Address) (hw : DeploymentWiring s)
    (hs : strategyOf s ≠ x) (ht : tokenOf s ≠ x) :
    (stratFrm x).I (strategyEntryState s caller) := by
  refine ⟨natne hs,?_,?_⟩
  · change (parkedAddr s (strategyOf s) IdleCreditVault.token.slot).toNat ≠ x.toNat
    rw [hw.strategy_token]
    exact natne ht
  · change (wordToAddress (s.storageWords (.scoped (strategyOf s).toNat (.addr 204)))).toNat ≠ x.toNat
    rw [hw.cdo.strat_tok]
    exact natne ht

theorem strategy_exit_preserves_deployment {α : Type} {body : Contract α}
    {s q : ContractState} {v : α} (caller : Address)
    (hf : ∀ x, Hoare (stratFrm x) body) (hid : Hoare (strategyCdoFrm s.thisAddress) body)
    (hw : DeploymentWiring s) (h : body (strategyEntryState s caller) = .success v q) :
    DeploymentWiring (s.exitHop q s.thisAddress (strategyOf s)) := by
  let t := s.exitHop q s.thisAddress (strategyOf s)
  have hc := (hf s.thisAddress _ _ _ (strategy_entry_scope caller hw) h).1
  have hk := hc.1
  change KeyAgree (fun c => c ≠ s.thisAddress.toNat) (s.enterHop s.thisAddress (strategyOf s)) q at hk
  have hp := hopCall_plain (A := fun c => c ≠ s.thisAddress.toNat) (fun e => e rfl) hk
  have ha (n : Nat) : t.readAddrSlot n = s.readAddrSlot n :=
    congrArg wordToAddress (hp (.addr n) rfl)
  have hstrat (n : Nat) (hn : q.readAddrSlot n = (strategyEntryState s caller).readAddrSlot n) :
      parkedAddr t (strategyOf s) n = parkedAddr s (strategyOf s) n := by
    change q.readAddrSlot n = (s.enterHop s.thisAddress (strategyOf s)).readAddrSlot n at hn
    rw [enterHop_readAddrSlot] at hn
    unfold parkedAddr
    rw [← hn]
    simp [t,ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot, ContractState.readAddrSlot, ContractState.storageAddr]
  have h201 := hstrat IdleCreditVault.token.slot hc.2.2.1
  have h204 := hstrat IdleCreditVault.underlyingToken.slot hc.2.2.2
  have h205 := hstrat IdleCreditVault.idleCDO.slot
    (hid _ _ _ (strategy_entry_cdo_scope caller hw) h).1
  have hm (x : Address) (hs : strategyOf s ≠ x) (ht : tokenOf s ≠ x)
      (hx : s.thisAddress ≠ x) (n : Nat) : parkedAddr t x n = parkedAddr s x n := by
    have hkx := (hf x _ _ _ (strategy_entry_foreign_scope x caller hw hs ht) h).1.1
    change KeyAgree (fun c => c ≠ x.toNat) (s.enterHop s.thisAddress (strategyOf s)) q at hkx
    have ho : KeyAgree (fun c => c ≠ x.toNat) s t :=
      keyAgree_trans (keyAgree_trans
        (enterHop_fixed (fun c => c ≠ x.toNat) s _ _ (natne hx)) hkx)
        (exitHop_fixed (fun c => c ≠ x.toNat) s q _ _ (natne hs))
    exact congrArg wordToAddress (ho (.scoped x.toNat (.addr n)) (by simp [Fixed]))
  have haa := hm (aaOf s) hw.tranche_fresh.2.1.symm hw.tranche_fresh.1.symm hw.cdo.ne_aa
    Tokens.IdleCDOTranche.minter.slot
  have hbb := hm (bbOf s) hw.tranche_fresh.2.2.2.symm hw.tranche_fresh.2.2.1.symm hw.cdo.ne_bb
    Tokens.IdleCDOTranche.minter.slot
  have hw' : CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) t := by
    refine ⟨(ha _).trans hw.cdo.strat_eq,(ha _).trans hw.cdo.stratTok_eq,
      (ha _).trans hw.cdo.tok_eq,(ha _).trans hw.cdo.aa_eq,(ha _).trans hw.cdo.bb_eq,
      hw.cdo.ne_strat,hw.cdo.ne_tok,hw.cdo.ne_aa,hw.cdo.ne_bb,hw.cdo.strat_ne_tok,
      h205.trans hw.cdo.strat_cdo,h204.trans hw.cdo.strat_tok,hw.cdo.aa_ne_bb⟩
  change DeploymentWiring t
  have hstrategy : strategyOf t = strategyOf s := ha _
  have htoken : tokenOf t = tokenOf s := ha _
  have haaOf : aaOf t = aaOf s := ha _
  have hbbOf : bbOf t = bbOf s := ha _
  have hthis : t.thisAddress = s.thisAddress := rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [hstrategy,htoken,haaOf,hbbOf] using hw'
  · simpa only [hstrategy,htoken] using h201.trans hw.strategy_token
  · simpa only [haaOf,hthis] using haa.trans hw.aa_minter
  · simpa only [hbbOf,hthis] using hbb.trans hw.bb_minter
  · exact (hp (.slot _) trivial).trans hw.programmable_zero
  · simpa only [haaOf,hbbOf,htoken,hstrategy] using hw.tranche_fresh

 theorem strategy_financial_preserves_epoch_scope (e : StrategyEpochEntry) (caller : Address)
     {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s)
     (hi : RunningEndDate s)
    (h : e.body (strategyEntryState s caller) = .success v q) :
     DeploymentWiring (s.exitHop q s.thisAddress (strategyOf s)) ∧
     RunningEndDate (s.exitHop q s.thisAddress (strategyOf s)) :=
   ⟨strategy_exit_preserves_deployment caller (strategy_epoch_body_frame e) (strategy_financial_cdo_frame e _) hw h,
    strategy_epoch_preserves_RunningEndDate e caller hw hi h⟩

 theorem strategy_scalar_preserves_epoch_scope (e : StrategyScalarEntry) (caller : Address)
     {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s)
     (hi : RunningEndDate s)
    (hs : e.CdoScope s.thisAddress)
    (h : e.body (strategyEntryState s caller) = .success v q) :
     DeploymentWiring (s.exitHop q s.thisAddress (strategyOf s)) ∧
     RunningEndDate (s.exitHop q s.thisAddress (strategyOf s)) :=
   ⟨strategy_exit_preserves_deployment caller (strategy_scalar_body_frame e) (strategy_scalar_cdo_frame e _ hs) hw h,
    strategy_scalar_preserves_RunningEndDate e caller hw hi h⟩

 theorem strategy_request_preserves_epoch_scope (e : StrategyRequestEntry) (caller : Address)
     {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s)
     (hi : RunningEndDate s)
    (h : e.body (strategyEntryState s caller) = .success v q) :
     DeploymentWiring (s.exitHop q s.thisAddress (strategyOf s)) ∧
     RunningEndDate (s.exitHop q s.thisAddress (strategyOf s)) :=
   ⟨strategy_exit_preserves_deployment caller (strategy_request_body_frame e) (strategy_request_cdo_frame e _) hw h,
    strategy_request_preserves_RunningEndDate e caller hw hi h⟩

 theorem strategy_financial_epoch_scope_nonvacuous : ∀ e ∈ EpochStrategyWitness.entries,
     ∃ (s q : ContractState) (v : e.resultType) (a : Address),
     DeploymentWiring s ∧ RunningEndDate s ∧
    (stratFrm s.thisAddress).I (strategyEntryState s a) ∧
     (strategyCdoFrm s.thisAddress).I (strategyEntryState s a) ∧
     (∀ x, Hoare (stratFrm x) e.body) ∧ Hoare (strategyCdoFrm s.thisAddress) e.body ∧
     e.body (strategyEntryState s a) = .success v q ∧
     DeploymentWiring (s.exitHop q s.thisAddress (strategyOf s)) ∧
     RunningEndDate (s.exitHop q s.thisAddress (strategyOf s)) := by
  intro e he
  obtain ⟨s,q,v,a,hw,hi,hsi,hf,h,hpost⟩ := EpochStrategyWitness.entries_nonvacuous e he
  exact ⟨s,q,v,a,hw,hi,hsi,strategy_entry_cdo_scope a hw,strategy_epoch_body_frame e,
    strategy_financial_cdo_frame e _,h,strategy_financial_preserves_epoch_scope e a hw hi h⟩

 theorem strategy_scalar_epoch_scope_nonvacuous : ∀ e ∈ EpochStrategyScalarWitness.entries,
     ∃ (s q : ContractState) (v : e.resultType) (a : Address),
     DeploymentWiring s ∧ RunningEndDate s ∧
    e.CdoScope s.thisAddress ∧
    (stratFrm s.thisAddress).I (strategyEntryState s a) ∧
     (strategyCdoFrm s.thisAddress).I (strategyEntryState s a) ∧
     (∀ x, Hoare (stratFrm x) e.body) ∧ Hoare (strategyCdoFrm s.thisAddress) e.body ∧
     e.body (strategyEntryState s a) = .success v q ∧
     DeploymentWiring (s.exitHop q s.thisAddress (strategyOf s)) ∧
     RunningEndDate (s.exitHop q s.thisAddress (strategyOf s)) := by
  have hok : EpochStrategyScalarWitness.entries.all (fun e =>
      okB (e.body.run (strategyEntryState EpochStrategyScalarWitness.before
        (EpochStrategyScalarWitness.caller e)))) = true := by decide +kernel
  have hscope : EpochStrategyScalarWitness.entries.all (fun e =>
      decide (e.CdoScope EpochStrategyScalarWitness.before.thisAddress)) = true := by decide +kernel
  intro e he
  obtain ⟨v,q,hr⟩ := ok_of_okB (List.all_eq_true.mp hok e he)
  have h := run_success_iff.mp hr
  have hs : e.CdoScope EpochStrategyScalarWitness.before.thisAddress :=
    of_decide_eq_true (List.all_eq_true.mp hscope e he)
  have hw := EpochStrategyScalarWitness.before_wiring
  have hi : RunningEndDate EpochStrategyScalarWitness.before := RunningEndDate.of_stopped (by decide +kernel)
  let a := EpochStrategyScalarWitness.caller e
  exact ⟨EpochStrategyScalarWitness.before,q,v,a,hw,hi,hs,strategy_entry_scope a hw,
    strategy_entry_cdo_scope a hw,strategy_scalar_body_frame e,strategy_scalar_cdo_frame e _ hs,h,
    strategy_scalar_preserves_epoch_scope e a hw hi hs h⟩

 theorem strategy_request_epoch_scope_nonvacuous : ∀ e ∈ EpochStrategyRequestWitness.entries,
     ∃ (s q : ContractState) (v : e.resultType) (a : Address),
     DeploymentWiring s ∧ RunningEndDate s ∧
    (stratFrm s.thisAddress).I (strategyEntryState s a) ∧
     (strategyCdoFrm s.thisAddress).I (strategyEntryState s a) ∧
     (∀ x, Hoare (stratFrm x) e.body) ∧ Hoare (strategyCdoFrm s.thisAddress) e.body ∧
     e.body (strategyEntryState s a) = .success v q ∧
     DeploymentWiring (s.exitHop q s.thisAddress (strategyOf s)) ∧
     RunningEndDate (s.exitHop q s.thisAddress (strategyOf s)) := by
  intro e he
  obtain ⟨s,q,v,a,hw,hi,hsi,hf,h,hpost⟩ := EpochStrategyRequestWitness.entries_nonvacuous e he
  exact ⟨s,q,v,a,hw,hi,hsi,strategy_entry_cdo_scope a hw,strategy_request_body_frame e,
    strategy_request_cdo_frame e _,h,strategy_request_preserves_epoch_scope e a hw hi h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
