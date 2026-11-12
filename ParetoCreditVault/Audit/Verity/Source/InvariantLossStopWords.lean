import ParetoCreditVault.Audit.Verity.Source.InvariantLossEpochCycle
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

/-- The loss epoch counter and prices in every contract world. -/
structure LossWords (s t : ContractState) : Prop where
  this_eq : t.thisAddress = s.thisAddress
  ownCounter : t.readSlot 216 = s.readSlot 216
  foreignCounter : ∀ c, c ≠ s.thisAddress.toNat → t.storageWords (.contractSlot c 216) = s.storageWords (.contractSlot c 216)
  ownPrice : ∀ e : Uint256, t.readMapUint 230 e = s.readMapUint 230 e
  foreignPrice : ∀ c, c ≠ s.thisAddress.toNat → ∀ e : Uint256,
    t.storageWords (.scoped c (.mapUint 230 e)) = s.storageWords (.scoped c (.mapUint 230 e))

def lossWordsFrm : Frm where
  R := LossWords
  I := fun _ => True
  refl := fun _ => ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h2.this_eq.trans h1.this_eq,h2.ownCounter.trans h1.ownCounter,
    fun c hc => (h2.foreignCounter c (by rw [h1.this_eq]; exact hc)).trans (h1.foreignCounter c hc),
    fun e => (h2.ownPrice e).trans (h1.ownPrice e),
    fun c hc e => (h2.foreignPrice c (by rw [h1.this_eq]; exact hc) e).trans (h1.foreignPrice c hc e)⟩

theorem lossWords_write (n : Nat) (v : Uint256) (hn : n ≠ 216) :
    ∀ s, lossWordsFrm.I s → lossWordsFrm.R s (s.writeSlot n v) ∧ lossWordsFrm.I (s.writeSlot n v) := by
  intro s _
  exact ⟨⟨rfl,ContractState.readSlot_writeSlot_other s hn.symm v,
    fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩

theorem lossWords_map (n : Nat) (a : Address) (v : Uint256) :
    ∀ s, lossWordsFrm.I s → lossWordsFrm.R s (mapState s n a v) ∧ lossWordsFrm.I (mapState s n a v) :=
  fun _ _ => ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩

theorem lossWords_mapUint (n : Nat) (e v : Uint256) (hn : n ≠ 230) :
    ∀ s, lossWordsFrm.I s → lossWordsFrm.R s (s.writeMapUint n e v) ∧ lossWordsFrm.I (s.writeMapUint n e v) := by
  intro s _
  refine ⟨⟨rfl,rfl,fun _ _ => rfl,?_,fun _ _ _ => rfl⟩,trivial⟩
  intro x
  simp [ContractState.readMapUint,ContractState.storageMapUint,ContractState.writeMapUint,hn.symm]

theorem lossWords_view : ∀ s t, lossWordsFrm.I s → lossWordsFrm.R s (viewRet s t) ∧ lossWordsFrm.I (viewRet s t) :=
  fun _ _ _ => ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩
theorem lossWords_calls : ∀ s c rd, lossWordsFrm.I s → lossWordsFrm.R s (withCallsRd s c rd) ∧ lossWordsFrm.I (withCallsRd s c rd) :=
  fun _ _ _ _ => ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩
theorem lossWords_event : ∀ s e, lossWordsFrm.I s → lossWordsFrm.R s (withEvent s e) ∧ lossWordsFrm.I (withEvent s e) :=
  fun _ _ _ => ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩

theorem lossWords_hop {α : Type} {body : Contract α} (a : Address)
    (hb : Hoare lossWordsFrm body) : Hoare lossWordsFrm (Contract.hopCall a body) := by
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
      change (s.exitHop q s.thisAddress a).storageWords (.mapUint 230 e) = _
      rw [ContractState.exitHop_storageWords_plainNonSlot _ _ _ _ _ rfl,hr.foreignPrice _ hne]
      exact ContractState.enterHop_scoped_caller _ _ _ _ rfl
    · intro c hc e
      by_cases hca : c = a.toNat
      · subst c
        rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
        change q.readMapUint 230 e = _
        rw [hr.ownPrice]
        exact ContractState.enterHop_storageWords_plainNonSlot _ _ _ _ rfl
      · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.scoped c (.mapUint 230 e)) = _
        rw [ContractState.switchSlotWorld_scoped_other _ _ _ _ _ hca,hr.foreignPrice _ hca]
        exact ContractState.switchSlotWorld_scoped_other s s.thisAddress.toNat a.toNat c (.mapUint 230 e) hc

elab "loss_words_write_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  unless t.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``setStorage do throwError "not write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (lossWords_write _ _ (by decide))))

theorem token_transfer_lossWords (dst : Address) (v : Uint256) : Hoare lossWordsFrm (Tokens.ERC20.transfer dst v) := by
  simp -zeta only [Tokens.ERC20.transfer,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | exact lossWords_map _ _ _ | exact lossWords_event | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)

theorem token_transferFrom_lossWords (src dst : Address) (v : Uint256) : Hoare lossWordsFrm (Tokens.ERC20.transferFrom src dst v) := by
  simp -zeta only [Tokens.ERC20.transferFrom,Tokens.ERC20._spendAllowance,Tokens.ERC20._approve,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | exact lossWords_map _ _ _ | exact lossWords_event | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩

elab "loss_words_token_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let h := c.getAppArgs.back!.consumeMData.getAppFn
  if h.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact lossWords_hop _ (token_transfer_lossWords _ _)))
  else if h.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact lossWords_hop _ (token_transferFrom_lossWords _ _ _)))
  else throwError "not token"

/-- Collection and deposit are the two price/counter-changing calls, handled
by their source success theorems rather than this equality frame. -/
def StrategyEpochEntry.LossStable : StrategyEpochEntry → Prop
  | .collect _ _ | .deposit _ _ => False
  | _ => True

theorem strategy_financial_lossWords (e : StrategyEpochEntry) (he : e.LossStable) : Hoare lossWordsFrm e.body := by
  cases e <;> simp only [StrategyEpochEntry.LossStable] at he
  all_goals simp -zeta only [StrategyEpochEntry.body]
  all_goals repeat' (first
    | loss_words_write_leaf
    | loss_words_token_leaf
    | address_versions_strategy_helper
    | exact lossWords_map _ _ _
    | (apply Hoare.setMappingUint'; exact lossWords_mapUint _ _ _ (by decide))
    | exact lossWords_view
    | exact lossWords_calls
    | exact lossWords_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem strategy_setApr_lossWords (ctx : Contracts.ExecutableCallContext) (apr : Uint256) : Hoare lossWordsFrm (IdleCreditVault._setApr ctx apr) := by
  repeat' (first
    | loss_words_write_leaf
    | address_versions_strategy_helper
    | exact lossWords_view
    | exact lossWords_calls
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem tranche_mint_lossWords (dst : Address) (amount : Uint256) : Hoare lossWordsFrm (Tokens.IdleCDOTranche.mint dst amount) := by
  simp -zeta only [Tokens.IdleCDOTranche.mint,Tokens.IdleCDOTranche._mint,Tokens.IdleCDOTranche._beforeTokenTransfer,Tokens.IdleCDOTranche._afterTokenTransfer,Contracts.emit]
  repeat' (first | loss_words_write_leaf | exact lossWords_map _ _ _ | exact lossWords_event | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)

namespace LossStopWordsWitness
open Steps.Witness

def tokenBefore := ((({ defaultState with thisAddress := tok, sender := cdo }).writeMap 0 cdo 3).writeMap2 1 cdo cdo 3).writeSlot 216 7 |>.writeMapUint 230 1 42

theorem token_nonvacuous : ∃ s t u v w,
    lossWordsFrm.I s ∧
    Tokens.ERC20.transfer user 1 s = .success v t ∧
    Tokens.ERC20.transferFrom cdo user 1 s = .success w u ∧
    s.readSlot 216 = 7 ∧ s.readMapUint 230 1 = 42 ∧ LossWords s t ∧ LossWords s u := by
  have ht : okB ((Tokens.ERC20.transfer user 1).run tokenBefore) = true := by decide +kernel
  have hf : okB ((Tokens.ERC20.transferFrom cdo user 1).run tokenBefore) = true := by decide +kernel
  obtain ⟨v,t,ht⟩ := ok_of_okB ht
  obtain ⟨w,u,hf⟩ := ok_of_okB hf
  have ht := run_success_iff.mp ht
  have hf := run_success_iff.mp hf
  exact ⟨tokenBefore,t,u,v,w,trivial,ht,hf,by decide +kernel,by decide +kernel,
    (token_transfer_lossWords user 1 _ _ _ trivial ht).1,
    (token_transferFrom_lossWords cdo user 1 _ _ _ trivial hf).1⟩

theorem strategy_nonvacuous : ∀ e ∈ EpochStrategyWitness.entries, e.LossStable →
    ∃ (s t : ContractState) (v : e.resultType) (caller : Address),
      lossWordsFrm.I (strategyEntryState s caller) ∧ e.LossStable ∧
      e.body (strategyEntryState s caller) = .success v t ∧
      LossWords (strategyEntryState s caller) t := by
  intro e he hs
  obtain ⟨s,t,v,a,hw,hi,hI,hF,h,hpost⟩ := EpochStrategyWitness.entries_nonvacuous e he
  exact ⟨s,t,v,a,trivial,hs,h,(strategy_financial_lossWords e hs _ _ _ trivial h).1⟩

theorem setApr_nonvacuous : ∃ s t v caller,
    lossWordsFrm.I (strategyEntryState s caller) ∧
    IdleCreditVault._setApr Steps.Witness.ctx 1 (strategyEntryState s caller) = .success v t ∧
    LossWords (strategyEntryState s caller) t := by
  obtain ⟨s,t,v,a,hw,hi,hI,hF,h,hpost⟩ := EpochStrategyScalarWitness.entries_nonvacuous (.setApr Steps.Witness.ctx 1)
    (by simp [EpochStrategyScalarWitness.entries])
  exact ⟨s,t,v,a,trivial,h,(strategy_setApr_lossWords Steps.Witness.ctx 1 _ _ _ trivial h).1⟩

theorem tranche_mint_nonvacuous (isBB : Bool) : ∃ s t v caller tr,
    lossWordsFrm.I (trancheEntryState s tr caller) ∧
    Tokens.IdleCDOTranche.mint user 1 (trancheEntryState s tr caller) = .success v t ∧
    LossWords (trancheEntryState s tr caller) t := by
  obtain ⟨s,t,v,a,tr,hw,htr,hi,hF,h,hpost⟩ := EpochTrancheWitness.entries_nonvacuous isBB (.mint user 1)
    (by simp [EpochTrancheWitness.entries])
  exact ⟨s,t,v,a,tr,trivial,h,(tranche_mint_lossWords user 1 _ _ _ trivial h).1⟩

def hopBefore :=
  let s := ({ defaultState with thisAddress := cdo, sender := user }).writeSlot 216 7 |>.writeMapUint 230 1 42
  let s := Links.writeKey s (.contractSlot tok.toNat 216) 9
  let s := Links.writeKey s (.scoped tok.toNat (.mapUint 230 2)) 43
  Links.writeKey s (.scoped tok.toNat (.map 0 cdo)) 3

theorem hop_nonvacuous : ∃ s t v,
    lossWordsFrm.I s ∧ Hoare lossWordsFrm (Tokens.ERC20.transfer user 1) ∧
    Contract.hopCall tok (Tokens.ERC20.transfer user 1) s = .success v t ∧
    LossWords s t := by
  have ht : okB ((Contract.hopCall tok (Tokens.ERC20.transfer user 1)).run hopBefore) = true := by decide +kernel
  obtain ⟨v,t,ht⟩ := ok_of_okB ht
  have ht := run_success_iff.mp ht
  exact ⟨hopBefore,t,v,trivial,token_transfer_lossWords user 1,ht,
    (lossWords_hop tok (token_transfer_lossWords user 1) _ _ _ trivial ht).1⟩
end LossStopWordsWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant

