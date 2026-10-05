import ParetoCreditVault.Audit.Verity.Source.InvariantEpochInitializationScope
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochCdoScalarScope

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def strategyVersionFrm : Frm where
  R := fun s t => t.readSlot 0 = s.readSlot 0
  I := fun _ => True
  refl := fun _ => rfl
  trans := fun h1 h2 => h2.trans h1

theorem strategyVersion_setWord (f : StorageSlot Uint256) (v : Uint256) (hf : f.slot ≠ 0) :
    Hoare strategyVersionFrm (setStorage f v) := by
  intro s u t hi h
  obtain rfl := setStorage_inv h
  refine ⟨?_,trivial⟩
  simp [strategyVersionFrm,ContractState.readSlot,ContractState.storage,ContractState.writeSlot,Ne.symm hf]

theorem strategyVersion_setAddr (f : StorageSlot Address) (v : Address) :
    Hoare strategyVersionFrm (setStorageAddr f v) := by
  intro s u t hi h
  obtain rfl := setStorageAddr_inv h
  exact ⟨rfl,trivial⟩

theorem strategyVersion_tokenHop {a : Address} {α : Type} {body : Contract α}
    (hb : Hoare mapFrm body) : Hoare strategyVersionFrm (Contract.hopCall a body) := by
  intro s v r hi h
  by_cases he : s.thisAddress = a
  · unfold Contract.hopCall at h
    rw [if_pos he] at h
    obtain ⟨t,ht,rfl⟩ := selfCall_success.mp h
    exact ⟨mapOnly_readSlot (hb _ _ _ trivial ht).1 _,trivial⟩
  · obtain ⟨t,ht,rfl⟩ := (hopCall_success he).mp h
    have hm := (hb _ _ _ trivial ht).1
    have hp := hopCall_plain (A := fun c => c ≠ s.thisAddress.toNat) (callee := a)
      (fun e => e rfl) (mapOnly_keyAgree hm)
    exact ⟨hp (.slot 0) trivial,trivial⟩

elab "strategy_version_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  let head := c.getAppFn
  if head.isConstOf ``setStorage then
    evalTactic (← `(tactic| exact strategyVersion_setWord _ _ (by decide)))
  else if head.isConstOf ``setStorageAddr then
    evalTactic (← `(tactic| exact strategyVersion_setAddr _ _))
  else if head.isConstOf ``Contract.hopCall then
    let body := c.getAppArgs.back!.consumeMData
    if body.getAppFn.isConstOf ``Tokens.ERC20.transfer then
      evalTactic (← `(tactic| exact strategyVersion_tokenHop (erc20_transfer_mapOnly _ _)))
    else if body.getAppFn.isConstOf ``Tokens.ERC20.transferFrom then
      evalTactic (← `(tactic| exact strategyVersion_tokenHop (erc20_transferFrom_mapOnly _ _ _)))
    else throwError "not token hop"
  else if head.isConst && head.constName!.toString.startsWith "ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault." then
    evalTactic (← `(tactic| unfold $(mkIdent head.constName!)))
  else throwError "not strategy helper"

theorem strategy_financial_version_frame (e : StrategyEpochEntry) : Hoare strategyVersionFrm e.body := by
  cases e <;> simp only [StrategyEpochEntry.body]
  all_goals repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | strategy_version_leaf
    | hoare_step
    | apply_assumption)
  all_goals intros
  all_goals exact ⟨rfl,trivial⟩

theorem strategy_scalar_version_frame (e : StrategyScalarEntry) : Hoare strategyVersionFrm e.body := by
  cases e <;> simp only [StrategyScalarEntry.body]
  all_goals repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | strategy_version_leaf
    | hoare_step
    | apply_assumption)
  all_goals intros
  all_goals exact ⟨rfl,trivial⟩

theorem strategy_request_version_frame (e : StrategyRequestEntry) : Hoare strategyVersionFrm e.body := by
  cases e <;> simp only [StrategyRequestEntry.body]
  all_goals repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | strategy_version_leaf
    | hoare_step
    | apply_assumption)
  all_goals intros
  all_goals exact ⟨rfl,trivial⟩

def strategyInitializedWord (s : ContractState) : Uint256 :=
  s.storageWords (.contractSlot (strategyOf s).toNat 0)

theorem strategy_exit_initialized_words {α : Type} {body : Contract α}
    {s q : ContractState} {v : α} (caller : Address)
    (hf : Hoare (stratFrm s.thisAddress) body) (hv : Hoare strategyVersionFrm body)
    (hw : DeploymentWiring s) (h : body (strategyEntryState s caller) = .success v q) :
    (s.exitHop q s.thisAddress (strategyOf s)).readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord (s.exitHop q s.thisAddress (strategyOf s)) = strategyInitializedWord s := by
  have hp := (hv _ _ _ trivial h).1
  have hk := (hf _ _ _ (strategy_entry_scope caller hw) h).1.1
  change KeyAgree (fun c => c ≠ s.thisAddress.toNat) (s.enterHop s.thisAddress (strategyOf s)) q at hk
  have hplain := hopCall_plain (A := fun c => c ≠ s.thisAddress.toNat) (fun e => e rfl) hk
  have hs : strategyOf (s.exitHop q s.thisAddress (strategyOf s)) = strategyOf s :=
    congrArg wordToAddress (hplain (.addr IdleCDOEpochVariant.strategy.slot) rfl)
  refine ⟨hplain (.slot 0) trivial,?_⟩
  unfold strategyInitializedWord
  rw [hs]
  change q.readSlot 0 = (s.enterHop s.thisAddress (strategyOf s)).readSlot 0 at hp
  change q.readSlot 0 = s.storageWords (.contractSlot (strategyOf s).toNat 0) at hp
  rw [ContractState.exitHop_contractSlot_callee]
  exact hp

theorem strategy_financial_preserves_initialized_words (e : StrategyEpochEntry) (caller : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s)
    (h : e.body (strategyEntryState s caller) = .success v q) :
    (s.exitHop q s.thisAddress (strategyOf s)).readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord (s.exitHop q s.thisAddress (strategyOf s)) = strategyInitializedWord s :=
  strategy_exit_initialized_words caller (strategy_epoch_body_frame e _) (strategy_financial_version_frame e) hw h

theorem strategy_financial_version_nonvacuous : ∀ e ∈ EpochStrategyWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a : Address),
    DeploymentWiring s ∧ (stratFrm s.thisAddress).I (strategyEntryState s a) ∧
    strategyVersionFrm.I (strategyEntryState s a) ∧
    Hoare (stratFrm s.thisAddress) e.body ∧ Hoare strategyVersionFrm e.body ∧
    e.body (strategyEntryState s a) = .success v q ∧
    (s.exitHop q s.thisAddress (strategyOf s)).readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord (s.exitHop q s.thisAddress (strategyOf s)) = strategyInitializedWord s := by
  intro e he
  obtain ⟨s,q,v,a,hw,hi,hsi,hf,h,hpost⟩ := EpochStrategyWitness.entries_nonvacuous e he
  exact ⟨s,q,v,a,hw,hsi,trivial,hf,strategy_financial_version_frame e,h,
    strategy_financial_preserves_initialized_words e a hw h⟩

theorem strategy_scalar_preserves_initialized_words (e : StrategyScalarEntry) (caller : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s)
    (h : e.body (strategyEntryState s caller) = .success v q) :
    (s.exitHop q s.thisAddress (strategyOf s)).readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord (s.exitHop q s.thisAddress (strategyOf s)) = strategyInitializedWord s :=
  strategy_exit_initialized_words caller (strategy_scalar_body_frame e _) (strategy_scalar_version_frame e) hw h

theorem strategy_scalar_version_nonvacuous : ∀ e ∈ EpochStrategyScalarWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a : Address),
    DeploymentWiring s ∧ (stratFrm s.thisAddress).I (strategyEntryState s a) ∧
    strategyVersionFrm.I (strategyEntryState s a) ∧
    Hoare (stratFrm s.thisAddress) e.body ∧ Hoare strategyVersionFrm e.body ∧
    e.body (strategyEntryState s a) = .success v q ∧
    (s.exitHop q s.thisAddress (strategyOf s)).readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord (s.exitHop q s.thisAddress (strategyOf s)) = strategyInitializedWord s := by
  intro e he
  obtain ⟨s,q,v,a,hw,hi,hsi,hf,h,hpost⟩ := EpochStrategyScalarWitness.entries_nonvacuous e he
  exact ⟨s,q,v,a,hw,hsi,trivial,hf,strategy_scalar_version_frame e,h,
    strategy_scalar_preserves_initialized_words e a hw h⟩

theorem strategy_request_preserves_initialized_words (e : StrategyRequestEntry) (caller : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s)
    (h : e.body (strategyEntryState s caller) = .success v q) :
    (s.exitHop q s.thisAddress (strategyOf s)).readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord (s.exitHop q s.thisAddress (strategyOf s)) = strategyInitializedWord s :=
  strategy_exit_initialized_words caller (strategy_request_body_frame e _) (strategy_request_version_frame e) hw h

theorem strategy_request_version_nonvacuous : ∀ e ∈ EpochStrategyRequestWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a : Address),
    DeploymentWiring s ∧ (stratFrm s.thisAddress).I (strategyEntryState s a) ∧
    strategyVersionFrm.I (strategyEntryState s a) ∧
    Hoare (stratFrm s.thisAddress) e.body ∧ Hoare strategyVersionFrm e.body ∧
    e.body (strategyEntryState s a) = .success v q ∧
    (s.exitHop q s.thisAddress (strategyOf s)).readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord (s.exitHop q s.thisAddress (strategyOf s)) = strategyInitializedWord s := by
  intro e he
  obtain ⟨s,q,v,a,hw,hi,hsi,hf,h,hpost⟩ := EpochStrategyRequestWitness.entries_nonvacuous e he
  exact ⟨s,q,v,a,hw,hsi,trivial,hf,strategy_request_version_frame e,h,
    strategy_request_preserves_initialized_words e a hw h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
