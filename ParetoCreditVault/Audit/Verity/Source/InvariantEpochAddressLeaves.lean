import ParetoCreditVault.Audit.Verity.Source.InvariantEpochAddressVersions

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

elab "address_versions_word_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``setStorage do throwError "not word write"
  evalTactic (← `(tactic| exact Hoare.setStorage' _ _ (addressVersions_write _ _ (by decide))))

elab "address_versions_strategy_helper" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let head := target.getAppArgs.back!.consumeMData.getAppFn
  if head.isConst && head.constName!.toString.startsWith "ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault." then
    evalTactic (← `(tactic| unfold $(mkIdent head.constName!)))
  else throwError "not strategy helper"

theorem strategy_financial_addressVersions (e : StrategyEpochEntry) : Hoare addressVersionsFrm e.body := by
  cases e <;> simp -zeta only [StrategyEpochEntry.body]
  all_goals repeat' (first
    | address_versions_word_leaf
    | address_versions_token_leaf
    | address_versions_strategy_helper
    | exact addressVersions_view
    | exact addressVersions_calls
    | exact addressVersions_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals intros
  all_goals refine ⟨⟨⟨rfl,rfl,?_⟩,rfl,fun _ _ => rfl⟩,trivial⟩
  all_goals intro k hk
  all_goals rcases k with n | ⟨c,n⟩ | n | n | ⟨n,a⟩ | ⟨n,a⟩ | ⟨n,a,b⟩ | ⟨n,ks,o⟩ | ⟨n,ks⟩ | ⟨c,k⟩
  all_goals simp [IsAddrKey] at hk
  all_goals rfl

theorem strategy_request_addressVersions (e : StrategyRequestEntry) : Hoare addressVersionsFrm e.body := by
  cases e <;> simp -zeta only [StrategyRequestEntry.body]
  all_goals repeat' (first
    | address_versions_word_leaf
    | address_versions_token_leaf
    | address_versions_strategy_helper
    | exact addressVersions_view
    | exact addressVersions_calls
    | exact addressVersions_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals intros
  all_goals refine ⟨⟨⟨rfl,rfl,?_⟩,rfl,fun _ _ => rfl⟩,trivial⟩
  all_goals intro k hk
  all_goals rcases k with n | ⟨c,n⟩ | n | n | ⟨n,a⟩ | ⟨n,a⟩ | ⟨n,a,b⟩ | ⟨n,ks,o⟩ | ⟨n,ks⟩ | ⟨c,k⟩
  all_goals simp [IsAddrKey] at hk
  all_goals rfl

theorem strategy_setApr_addressVersions (ctx : Contracts.ExecutableCallContext) (apr : Uint256) : Hoare addressVersionsFrm (IdleCreditVault._setApr ctx apr) := by
  repeat' (first
    | address_versions_word_leaf
    | address_versions_token_leaf
    | address_versions_strategy_helper
    | exact addressVersions_view
    | exact addressVersions_calls
    | exact addressVersions_event
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem tranche_addressVersions (e : TrancheEpochEntry) : Hoare addressVersionsFrm e.body := by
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
    | address_versions_word_leaf
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals intros
  all_goals refine ⟨⟨⟨rfl,rfl,?_⟩,rfl,fun _ _ => rfl⟩,trivial⟩
  all_goals intro k hk
  all_goals rcases k with n | ⟨c,n⟩ | n | n | ⟨n,a⟩ | ⟨n,a⟩ | ⟨n,a,b⟩ | ⟨n,ks,o⟩ | ⟨n,ks⟩ | ⟨c,k⟩
  all_goals simp [IsAddrKey] at hk
  all_goals rfl

theorem strategy_financial_addressVersions_nonvacuous : ∀ e ∈ EpochStrategyWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a : Address),
    addressVersionsFrm.I (strategyEntryState s a) ∧ Hoare addressVersionsFrm e.body ∧
    e.body (strategyEntryState s a) = .success v q ∧ AddressVersions (strategyEntryState s a) q := by
  intro e he
  obtain ⟨s,q,v,a,hw,hi,hI,hF,h,hpost⟩ := EpochStrategyWitness.entries_nonvacuous e he
  exact ⟨s,q,v,a,trivial,strategy_financial_addressVersions e,h,
    (strategy_financial_addressVersions e _ _ _ trivial h).1⟩

theorem strategy_request_addressVersions_nonvacuous : ∀ e ∈ EpochStrategyRequestWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a : Address),
    addressVersionsFrm.I (strategyEntryState s a) ∧ Hoare addressVersionsFrm e.body ∧
    e.body (strategyEntryState s a) = .success v q ∧ AddressVersions (strategyEntryState s a) q := by
  intro e he
  obtain ⟨s,q,v,a,hw,hi,hI,hF,h,hpost⟩ := EpochStrategyRequestWitness.entries_nonvacuous e he
  exact ⟨s,q,v,a,trivial,strategy_request_addressVersions e,h,
    (strategy_request_addressVersions e _ _ _ trivial h).1⟩

theorem strategy_setApr_addressVersions_nonvacuous : ∃ (s q : ContractState) (v : Unit) (a : Address),
    addressVersionsFrm.I (strategyEntryState s a) ∧ Hoare addressVersionsFrm (IdleCreditVault._setApr Steps.Witness.ctx 1) ∧
    IdleCreditVault._setApr Steps.Witness.ctx 1 (strategyEntryState s a) = .success v q ∧ AddressVersions (strategyEntryState s a) q := by
  obtain ⟨s,q,v,a,hw,hi,hI,hF,h,hpost⟩ := EpochStrategyScalarWitness.entries_nonvacuous (.setApr Steps.Witness.ctx 1)
    (by simp [EpochStrategyScalarWitness.entries])
  exact ⟨s,q,v,a,trivial,strategy_setApr_addressVersions Steps.Witness.ctx 1,h,
    (strategy_setApr_addressVersions Steps.Witness.ctx 1 _ _ _ trivial h).1⟩

theorem tranche_addressVersions_nonvacuous (isBB : Bool) : ∀ e ∈ EpochTrancheWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a tr : Address),
    addressVersionsFrm.I (trancheEntryState s tr a) ∧ Hoare addressVersionsFrm e.body ∧
    e.body (trancheEntryState s tr a) = .success v q ∧ AddressVersions (trancheEntryState s tr a) q := by
  intro e he
  obtain ⟨s,q,v,a,tr,hw,htr,hi,hF,h,hpost⟩ := EpochTrancheWitness.entries_nonvacuous isBB e he
  exact ⟨s,q,v,a,tr,trivial,tranche_addressVersions e,h,
    (tranche_addressVersions e _ _ _ trivial h).1⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
