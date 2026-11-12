import ParetoCreditVault.Audit.Verity.Source.InvariantEpochAuxiliaryEntries

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

elab "default_words_callee_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let body := c.getAppArgs.back!.consumeMData
  let head := body.getAppFn
  if head.isConstOf ``IdleCreditVault.sendInterestAndDeposits then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_financial_defaultWords (.send _ _))))
  else if head.isConstOf ``IdleCreditVault.collectInstantWithdrawFunds then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_financial_defaultWords (.instant _ _))))
  else if head.isConstOf ``IdleCreditVault.collectWithdrawFunds then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_financial_defaultWords (.collect _ _))))
  else if head.isConstOf ``IdleCreditVault.reserveDefaultRecovery then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_financial_defaultWords (.reserve _))))
  else if head.isConstOf ``IdleCreditVault.mintStrategyTokens then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_financial_defaultWords (.mint _))))
  else if head.isConstOf ``IdleCreditVault.burnStrategyTokens then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_financial_defaultWords (.burn _))))
  else if head.isConstOf ``IdleCreditVault.deposit then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_financial_defaultWords (.deposit _ _))))
  else if head.isConstOf ``IdleCreditVault.setAprsWithBuffer then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_financial_defaultWords (.apr _ _ _ _))))
  else if head.isConstOf ``IdleCreditVault.prepareStopEpochWithApr0 then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_financial_defaultWords (.prepare _ _))))
  else if head.isConstOf ``IdleCreditVault.requestWithdraw then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_request_defaultWords (.normal _ _ _ _))))
  else if head.isConstOf ``IdleCreditVault.requestInstantWithdraw then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_request_defaultWords (.instant _ _ _))))
  else if head.isConstOf ``IdleCreditVault.claimWithdrawRequest then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_request_defaultWords (.claim _ _))))
  else if head.isConstOf ``IdleCreditVault.claimInstantWithdrawRequest then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_request_defaultWords (.instantClaim _ _))))
  else if head.isConstOf ``IdleCreditVault.finalizeDefaultRecovery then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_request_defaultWords (.finalize _ _ _))))
  else if head.isConstOf ``IdleCreditVault._setApr then
    evalTactic (← `(tactic| exact defaultWords_hop _ (strategy_setApr_defaultWords _ _)))
  else if head.isConstOf ``Tokens.IdleCDOTranche.mint then
    evalTactic (← `(tactic| exact defaultWords_hop _ (tranche_defaultWords (.mint _ _))))
  else if head.isConstOf ``Tokens.IdleCDOTranche.burn then
    evalTactic (← `(tactic| exact defaultWords_hop _ (tranche_defaultWords (.burn _ _))))
  else throwError "not checked callee"

theorem cdo_funds_get_defaultWords (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare defaultWordsFrm (IdleCDOEpochVariant.getFundsFromBorrower ctx amount) := by
  repeat' (first
    | default_words_write_leaf
    | default_words_token_leaf
    | default_words_callee_leaf
    | address_versions_cdo_helper
    | exact defaultWords_view
    | exact defaultWords_calls
    | exact defaultWords_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem cdo_funds_send_defaultWords (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare defaultWordsFrm (IdleCDOEpochVariant.sendFundsToBorrower ctx amount) := by
  repeat' (first
    | default_words_write_leaf
    | default_words_token_leaf
    | default_words_callee_leaf
    | address_versions_cdo_helper
    | exact defaultWords_view
    | exact defaultWords_calls
    | exact defaultWords_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem cdo_accounting_inner_defaultWords (ctx : Contracts.ExecutableCallContext) :
    Hoare defaultWordsFrm (IdleCDOEpochVariant._updateAccounting ctx) := by
  repeat' (first
    | default_words_write_leaf
    | default_words_token_leaf
    | default_words_callee_leaf
    | address_versions_cdo_helper
    | exact defaultWords_view
    | exact defaultWords_calls
    | exact defaultWords_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem cdo_accounting_forced_defaultWords (ctx : Contracts.ExecutableCallContext) :
    Hoare defaultWordsFrm (IdleCDOEpochVariant._forceUpdateAccounting ctx) := by
  repeat' (first
    | default_words_write_leaf
    | default_words_token_leaf
    | default_words_callee_leaf
    | address_versions_cdo_helper
    | exact defaultWords_view
    | exact defaultWords_calls
    | exact defaultWords_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem cdo_accounting_public_defaultWords (ctx : Contracts.ExecutableCallContext) :
    Hoare defaultWordsFrm (IdleCDOEpochVariant.updateAccounting ctx) := by
  repeat' (first
    | default_words_write_leaf
    | default_words_token_leaf
    | default_words_callee_leaf
    | address_versions_cdo_helper
    | exact defaultWords_view
    | exact defaultWords_calls
    | exact defaultWords_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem cdo_writeOff_defaultWords (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address) :
    Hoare defaultWordsFrm (IdleCDOEpochVariant.writeOffDeposit ctx amount tr) := by
  repeat' (first
    | default_words_write_leaf
    | default_words_token_leaf
    | default_words_callee_leaf
    | address_versions_cdo_helper
    | exact defaultWords_view
    | exact defaultWords_calls
    | exact defaultWords_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem cdo_aux_preserves_DefaultStopped {α : Type} {body : Contract α} {s t : ContractState} {v : α}
    (hd : Hoare defaultWordsFrm body) (hr : Hoare (cdoFrm (strategyOf s) (tokenOf s) lifecycleKeep) body)
    (hw : DeploymentWiring s) (hi : DefaultStopped s) (h : body s = .success v t) : DefaultStopped t :=
  hi.transport ((hd _ _ _ trivial h).1.own _ rfl)
    ((hr _ _ _ (deployment_cdoFrm hw lifecycleKeep) h).1.keep_eq _ (Or.inl (Or.inl rfl)))

theorem getFunds_preserves_DefaultStopped (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    {s t : ContractState} {v : Unit} (hw : DeploymentWiring s) (hi : DefaultStopped s)
    (h : IdleCDOEpochVariant.getFundsFromBorrower ctx amount s = .success v t) : DefaultStopped t :=
  cdo_aux_preserves_DefaultStopped (cdo_funds_get_defaultWords ctx amount) (cdo_funds_get_frame _ _ ctx amount) hw hi h

theorem sendFunds_preserves_DefaultStopped (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    {s t : ContractState} {v : Unit} (hw : DeploymentWiring s) (hi : DefaultStopped s)
    (h : IdleCDOEpochVariant.sendFundsToBorrower ctx amount s = .success v t) : DefaultStopped t :=
  cdo_aux_preserves_DefaultStopped (cdo_funds_send_defaultWords ctx amount) (cdo_funds_send_frame _ _ ctx amount) hw hi h

theorem accounting_part_defaultWords (ctx : Contracts.ExecutableCallContext) (e : EpochAccountingScope.Part) :
    Hoare defaultWordsFrm (e.body ctx) := by
  cases e
  · exact cdo_accounting_inner_defaultWords ctx
  · exact cdo_accounting_forced_defaultWords ctx
  · exact cdo_accounting_public_defaultWords ctx

theorem accounting_preserves_DefaultStopped (ctx : Contracts.ExecutableCallContext) (e : EpochAccountingScope.Part)
    {s t : ContractState} {v : e.resultType} (hw : DeploymentWiring s) (hi : DefaultStopped s)
    (h : e.body ctx s = .success v t) : DefaultStopped t :=
  cdo_aux_preserves_DefaultStopped (accounting_part_defaultWords ctx e) (EpochAccountingScope.part_cdo_frame _ _ ctx e) hw hi h

theorem writeOff_preserves_DefaultStopped (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address)
    {s t : ContractState} (hw : DeploymentWiring s) (hi : DefaultStopped s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) : DefaultStopped t :=
  hi.transport ((cdo_writeOff_defaultWords ctx amount tr _ _ _ trivial h).1.own _ rfl)
    (writeOffDeposit_epochWord_frame _ (Or.inl rfl) href hw.cdo h)

namespace CdoDefaultStoppedWitness
open Steps.Witness

theorem accounting_nonvacuous (e : EpochAccountingScope.Part) : ∃ (s t : ContractState) (v : e.resultType),
    DeploymentWiring s ∧ DefaultStopped s ∧ defaultWordsFrm.I s ∧
    (cdoFrm (strategyOf s) (tokenOf s) lifecycleKeep).I s ∧
    Hoare defaultWordsFrm (e.body ctx) ∧ Hoare (cdoFrm (strategyOf s) (tokenOf s) lifecycleKeep) (e.body ctx) ∧
    e.body ctx s = .success v t ∧ DefaultStopped t := by
  have hok : okB ((e.body ctx).run EpochEndWitness.before) = true := by cases e <;> decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  have h := run_success_iff.mp hr
  have hw := EpochEndWitness.before_wiring
  have hi : DefaultStopped EpochEndWitness.before := DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)
  exact ⟨EpochEndWitness.before,t,v,hw,hi,trivial,deployment_cdoFrm hw lifecycleKeep,
    accounting_part_defaultWords ctx e,EpochAccountingScope.part_cdo_frame _ _ ctx e,h,accounting_preserves_DefaultStopped ctx e hw hi h⟩

theorem get_nonvacuous : ∃ s t,
    DeploymentWiring s ∧ DefaultStopped s ∧ defaultWordsFrm.I s ∧
    (cdoFrm (strategyOf s) (tokenOf s) lifecycleKeep).I s ∧
    Hoare defaultWordsFrm (IdleCDOEpochVariant.getFundsFromBorrower ctx 1) ∧
    Hoare (cdoFrm (strategyOf s) (tokenOf s) lifecycleKeep) (IdleCDOEpochVariant.getFundsFromBorrower ctx 1) ∧
    IdleCDOEpochVariant.getFundsFromBorrower ctx 1 s = .success () t ∧ DefaultStopped t := by
  let s := EpochFundsWitness.getting
  have hi : DefaultStopped s := fun h => False.elim (h (by decide +kernel))
  have hok : okB ((IdleCDOEpochVariant.getFundsFromBorrower ctx 1).run s) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  cases v
  have h := run_success_iff.mp hr
  have hw := EpochFundsWitness.getting_wiring
  exact ⟨s,t,hw,hi,trivial,deployment_cdoFrm hw lifecycleKeep,cdo_funds_get_defaultWords _ _,cdo_funds_get_frame _ _ _ _,h,
    getFunds_preserves_DefaultStopped ctx 1 hw hi h⟩

theorem send_nonvacuous : ∃ s t,
    DeploymentWiring s ∧ DefaultStopped s ∧ defaultWordsFrm.I s ∧
    (cdoFrm (strategyOf s) (tokenOf s) lifecycleKeep).I s ∧
    Hoare defaultWordsFrm (IdleCDOEpochVariant.sendFundsToBorrower ctx 1) ∧
    Hoare (cdoFrm (strategyOf s) (tokenOf s) lifecycleKeep) (IdleCDOEpochVariant.sendFundsToBorrower ctx 1) ∧
    IdleCDOEpochVariant.sendFundsToBorrower ctx 1 s = .success () t ∧ DefaultStopped t := by
  let s := EpochFundsWitness.sending
  have hi : DefaultStopped s := DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)
  have hok : okB ((IdleCDOEpochVariant.sendFundsToBorrower ctx 1).run s) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  cases v
  have h := run_success_iff.mp hr
  have hw := EpochFundsWitness.sending_wiring
  exact ⟨s,t,hw,hi,trivial,deployment_cdoFrm hw lifecycleKeep,cdo_funds_send_defaultWords _ _,cdo_funds_send_frame _ _ _ _,h,
    sendFunds_preserves_DefaultStopped ctx 1 hw hi h⟩

theorem writeOff_nonvacuous : ∃ s t,
    DeploymentWiring s ∧ DefaultStopped s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    defaultWordsFrm.I s ∧ Hoare defaultWordsFrm (IdleCDOEpochVariant.writeOffDeposit ctx 1 aa) ∧
    IdleCDOEpochVariant.writeOffDeposit ctx 1 aa s = .success () t ∧ DefaultStopped t := by
  let s := EpochStopWitness.writingOff
  have hw : DeploymentWiring s := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · constructor <;> decide +kernel
    all_goals decide +kernel
  have hi : DefaultStopped s := fun h => False.elim (h (by decide +kernel))
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := pareto_refines _ _ _
  exact ⟨s,EpochStopWitness.writtenOff,hw,hi,href,trivial,cdo_writeOff_defaultWords _ _ _,EpochStopWitness.writeoff_success,
    writeOff_preserves_DefaultStopped ctx 1 aa hw hi href EpochStopWitness.writeoff_success⟩

end CdoDefaultStoppedWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
