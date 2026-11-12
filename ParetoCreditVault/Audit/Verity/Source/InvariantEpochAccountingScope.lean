import ParetoCreditVault.Audit.Verity.Source.InvariantEpochAddressLeaves

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

elab "address_versions_cdo_helper" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let head := target.getAppArgs.back!.consumeMData.getAppFn
  if head.isConst && head.constName!.toString.startsWith "ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant." then
    evalTactic (← `(tactic| unfold $(mkIdent head.constName!)))
  else throwError "not CDO helper"

elab "address_versions_callee_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let body := c.getAppArgs.back!.consumeMData
  let head := body.getAppFn
  if head.isConstOf ``IdleCreditVault.sendInterestAndDeposits then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_financial_addressVersions (.send _ _))))
  else if head.isConstOf ``IdleCreditVault.collectInstantWithdrawFunds then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_financial_addressVersions (.instant _ _))))
  else if head.isConstOf ``IdleCreditVault.collectWithdrawFunds then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_financial_addressVersions (.collect _ _))))
  else if head.isConstOf ``IdleCreditVault.reserveDefaultRecovery then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_financial_addressVersions (.reserve _))))
  else if head.isConstOf ``IdleCreditVault.mintStrategyTokens then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_financial_addressVersions (.mint _))))
  else if head.isConstOf ``IdleCreditVault.burnStrategyTokens then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_financial_addressVersions (.burn _))))
  else if head.isConstOf ``IdleCreditVault.deposit then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_financial_addressVersions (.deposit _ _))))
  else if head.isConstOf ``IdleCreditVault.setAprsWithBuffer then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_financial_addressVersions (.apr _ _ _ _))))
  else if head.isConstOf ``IdleCreditVault.prepareStopEpochWithApr0 then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_financial_addressVersions (.prepare _ _))))
  else if head.isConstOf ``IdleCreditVault.requestWithdraw then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_request_addressVersions (.normal _ _ _ _))))
  else if head.isConstOf ``IdleCreditVault.requestInstantWithdraw then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_request_addressVersions (.instant _ _ _))))
  else if head.isConstOf ``IdleCreditVault.claimWithdrawRequest then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_request_addressVersions (.claim _ _))))
  else if head.isConstOf ``IdleCreditVault.claimInstantWithdrawRequest then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_request_addressVersions (.instantClaim _ _))))
  else if head.isConstOf ``IdleCreditVault.finalizeDefaultRecovery then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_request_addressVersions (.finalize _ _ _))))
  else if head.isConstOf ``IdleCreditVault._setApr then
    evalTactic (← `(tactic| exact addressVersions_hop _ (strategy_setApr_addressVersions _ _)))
  else if head.isConstOf ``Tokens.IdleCDOTranche.mint then
    evalTactic (← `(tactic| exact addressVersions_hop _ (tranche_addressVersions (.mint _ _))))
  else if head.isConstOf ``Tokens.IdleCDOTranche.burn then
    evalTactic (← `(tactic| exact addressVersions_hop _ (tranche_addressVersions (.burn _ _))))
  else throwError "not checked callee"

theorem cdo_inner_accounting_addressVersions (ctx : Contracts.ExecutableCallContext) :
    Hoare addressVersionsFrm (IdleCDOEpochVariant._updateAccounting ctx) := by
  repeat' (first
    | address_versions_word_leaf
    | address_versions_token_leaf
    | address_versions_callee_leaf
    | address_versions_cdo_helper
    | exact addressVersions_view
    | exact addressVersions_calls
    | exact addressVersions_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem cdo_force_accounting_addressVersions (ctx : Contracts.ExecutableCallContext) :
    Hoare addressVersionsFrm (IdleCDOEpochVariant._forceUpdateAccounting ctx) := by
  repeat' (first
    | address_versions_word_leaf
    | address_versions_token_leaf
    | address_versions_callee_leaf
    | address_versions_cdo_helper
    | exact addressVersions_view
    | exact addressVersions_calls
    | exact addressVersions_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem cdo_public_accounting_addressVersions (ctx : Contracts.ExecutableCallContext) :
    Hoare addressVersionsFrm (IdleCDOEpochVariant.updateAccounting ctx) := by
  repeat' (first
    | address_versions_word_leaf
    | address_versions_token_leaf
    | address_versions_callee_leaf
    | address_versions_cdo_helper
    | exact addressVersions_view
    | exact addressVersions_calls
    | exact addressVersions_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)


theorem updateAccounting_preserves_epoch_scope (ctx : Contracts.ExecutableCallContext)
    {s t : ContractState} (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.updateAccounting ctx s = .success () t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s := by
  have hr := (cdo_public_accounting_addressVersions ctx _ _ _ trivial h).1
  have hp := (cdo_updateAccounting_epoch_frame _ _ ctx _ _ _ (deployment_cdoFrm hw lifecycleKeep) h).1.keep_eq _ (Or.inr rfl)
  have hs := addressVersions_preserves_scope hw hr hp
  exact ⟨hs.1,updateAccounting_preserves_RunningEndDate ctx hw hi h,hs.2⟩

namespace EpochAccountingScope
open Steps.Witness

inductive Part where | inner | forced | entry

def Part.resultType : Part → Type | .inner => Bool | _ => Unit

def Part.body (ctx : Contracts.ExecutableCallContext) : (e : Part) → Contract e.resultType
  | .inner => IdleCDOEpochVariant._updateAccounting ctx
  | .forced => IdleCDOEpochVariant._forceUpdateAccounting ctx
  | .entry => IdleCDOEpochVariant.updateAccounting ctx

theorem part_address_frame (ctx : Contracts.ExecutableCallContext) (e : Part) :
    Hoare addressVersionsFrm (e.body ctx) := by
  cases e
  · exact cdo_inner_accounting_addressVersions ctx
  · exact cdo_force_accounting_addressVersions ctx
  · exact cdo_public_accounting_addressVersions ctx

theorem part_cdo_frame (strat tok : Address) (ctx : Contracts.ExecutableCallContext) (e : Part) :
    Hoare (cdoFrm strat tok lifecycleKeep) (e.body ctx) := by
  cases e
  · exact cdo_inner_accounting_epoch_frame _ _ ctx
  · exact cdo_force_accounting_epoch_frame _ _ ctx
  · exact cdo_updateAccounting_epoch_frame _ _ ctx

theorem part_preserves_epoch_scope (ctx : Contracts.ExecutableCallContext) (e : Part)
    {s t : ContractState} {v : e.resultType} (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : e.body ctx s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s := by
  have hr := (part_address_frame ctx e _ _ _ trivial h).1
  have hc := (part_cdo_frame _ _ ctx e _ _ _ (deployment_cdoFrm hw lifecycleKeep) h).1
  have hs := addressVersions_preserves_scope hw hr (hc.keep_eq _ (Or.inr rfl))
  exact ⟨hs.1,RunningEndDate.transport hi (hc.keep_eq _ (Or.inl (Or.inl rfl)))
    (hc.keep_eq _ (Or.inl (Or.inr rfl))),hs.2⟩

theorem parts_nonvacuous (e : Part) : ∃ (s t : ContractState) (v : e.resultType),
    DeploymentWiring s ∧ RunningEndDate s ∧ addressVersionsFrm.I s ∧
    (cdoFrm (strategyOf s) (tokenOf s) lifecycleKeep).I s ∧
    Hoare addressVersionsFrm (e.body ctx) ∧
    Hoare (cdoFrm (strategyOf s) (tokenOf s) lifecycleKeep) (e.body ctx) ∧
    e.body ctx s = .success v t ∧ DeploymentWiring t ∧ RunningEndDate t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hok : okB ((e.body ctx).run EpochEndWitness.before) = true := by cases e <;> decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  have h := run_success_iff.mp hr
  have hw := EpochEndWitness.before_wiring
  have hi : RunningEndDate EpochEndWitness.before := RunningEndDate.of_stopped (by decide +kernel)
  exact ⟨EpochEndWitness.before,t,v,hw,hi,trivial,deployment_cdoFrm hw lifecycleKeep,
    part_address_frame ctx e,part_cdo_frame _ _ ctx e,h,part_preserves_epoch_scope ctx e hw hi h⟩

end EpochAccountingScope
end ParetoCreditVault.Audit.Verity.Source.Invariant
