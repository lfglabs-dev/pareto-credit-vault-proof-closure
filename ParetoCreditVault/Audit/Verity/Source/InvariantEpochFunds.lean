import ParetoCreditVault.Audit.Verity.Source.InvariantEpochScalarEntries
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochFinancialEntries

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def lifecycleKeep (n : Nat) : Prop := n = IdleCDOEpochVariant.isEpochRunning.slot ∨
  n = IdleCDOEpochVariant.epochEndDate.slot

open Lean Meta Elab Tactic
private partial def fundsHead (e : Expr) : Expr :=
  match e with
  | .app f _ => fundsHead f
  | .mdata _ a => fundsHead a
  | _ => e
elab "funds_structural" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not StopPost"
  let c := target.getAppArgs.back!.consumeMData
  let h := fundsHead c
  unless h.isConst do throwError "not application"
  if h.constName! == ``Bind.bind || h.constName! == ``Verity.bind then
    let bound := c.getAppArgs[c.getAppArgs.size - 2]!
    if (fundsHead bound).isConstOf ``Verity.getStorageAddr then
      evalTactic (← `(tactic| refine Hoare.bindAddr _ (fun a ha => ?_)))
    else
      let bt ← inferType bound
      if bt.getAppArgs.size > 0 && bt.getAppArgs.back!.getAppFn.isConstOf ``Prod then
        evalTactic (← `(tactic| refine Hoare.bind' ?_ (fun ⟨p, q⟩ => ?_)))
      else
        evalTactic (← `(tactic| refine Hoare.bind' ?_ (fun _ => ?_)))
  else if h.constName! == ``ite then
    evalTactic (← `(tactic| refine Hoare.ite' ?_ ?_))
  else throwError "not structural"

elab "cdo_epoch_token_hop" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not token hop"
  let body := c.getAppArgs.back!.consumeMData
  if body.getAppFn.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact cdo_hop_token
      (StepsStrategy.erc20_transferFrom_mapOnly _ _ _) (by assumption)))
  else if body.getAppFn.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact cdo_hop_token
      (StepsStrategy.erc20_transfer_mapOnly _ _) (by assumption)))
  else throwError "not an ERC20 transfer body"


theorem cdo_funds_get_frame (strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (cdoFrm strat tok lifecycleKeep)
      (IdleCDOEpochVariant.getFundsFromBorrower ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant.getFundsFromBorrower,
    IdleCDOEpochVariant._checkNotAllowed,IdleCDOEpochVariant._borrower,
    IdleCDOEpochVariant._strategyBorrower,IdleCDOEpochVariant._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom]
  repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | cdo_epoch_token_hop
    | exact cdo_viewRet
    | exact cdo_withCallsRd
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | apply_assumption
    | hoare_step)

theorem cdo_funds_send_frame (strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (cdoFrm strat tok lifecycleKeep)
      (IdleCDOEpochVariant.sendFundsToBorrower ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant.sendFundsToBorrower,
    IdleCDOEpochVariant._checkNotAllowed,IdleCDOEpochVariant._borrower,
    IdleCDOEpochVariant._strategyBorrower,IdleCDOEpochVariant._transferUnderlyings,
    IdleCDOEpochVariant._safeTransfer]
  repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | cdo_epoch_token_hop
    | exact cdo_viewRet
    | exact cdo_withCallsRd
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | apply_assumption
    | hoare_step)

theorem getFundsFromBorrower_preserves_RunningEndDate (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) {s t : ContractState} (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.getFundsFromBorrower ctx amount s = .success () t) : RunningEndDate t :=
  cdoFrame_preserves_RunningEndDate (cdo_funds_get_frame _ _ ctx amount)
    (Or.inl rfl) (Or.inr rfl) (deployment_cdoFrm hw lifecycleKeep) hi h

theorem sendFundsToBorrower_preserves_RunningEndDate (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) {s t : ContractState} (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.sendFundsToBorrower ctx amount s = .success () t) : RunningEndDate t :=
  cdoFrame_preserves_RunningEndDate (cdo_funds_send_frame _ _ ctx amount)
    (Or.inl rfl) (Or.inr rfl) (deployment_cdoFrm hw lifecycleKeep) hi h

theorem cdo_inner_accounting_epoch_frame (strat tok : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoFrm strat tok lifecycleKeep) (IdleCDOEpochVariant._updateAccounting ctx) := by
  apply cdoFrm_mono (keep := stopAccountingKeep)
  · intro n hn
    rcases hn with rfl | rfl <;> unfold stopAccountingKeep <;> decide
  · exact stopEpoch_updateAccounting_frame ctx strat tok

elab "funds_update_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``IdleCDOEpochVariant._updateAccounting do throwError "not accounting"
  evalTactic (← `(tactic| exact cdo_inner_accounting_epoch_frame _ _ _))

theorem cdo_force_accounting_epoch_frame (strat tok : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoFrm strat tok lifecycleKeep) (IdleCDOEpochVariant._forceUpdateAccounting ctx) := by
  simp -zeta only [IdleCDOEpochVariant._forceUpdateAccounting]
  repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | funds_update_leaf | apply_assumption | hoare_step)
  all_goals exact cdo_writeSlot _ _ (by unfold lifecycleKeep; decide) (by decide)

theorem cdo_updateAccounting_epoch_frame (strat tok : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoFrm strat tok lifecycleKeep) (IdleCDOEpochVariant.updateAccounting ctx) := by
  simp -zeta only [IdleCDOEpochVariant.updateAccounting,IdleCDOEpochVariant._checkOnlyOwnerOrGuardian,
    IdleCDOEpochVariant._checkOnlyOwner,IdleCDOEpochVariant.owner,IdleCDOEpochVariant._checkNotAuthorized,
    IdleCDOEpochVariant._contractTokenBalance,IdleCDOEpochVariant._transferUnderlyings,
    IdleCDOEpochVariant._safeTransfer]
  repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | exact cdo_force_accounting_epoch_frame strat tok ctx
    | cdo_epoch_token_hop | exact cdo_withCallsRd | exact cdo_viewRet
    | apply_assumption | hoare_step)

theorem updateAccounting_preserves_RunningEndDate (ctx : Contracts.ExecutableCallContext)
    {s t : ContractState} (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.updateAccounting ctx s = .success () t) : RunningEndDate t :=
  cdoFrame_preserves_RunningEndDate (cdo_updateAccounting_epoch_frame _ _ ctx)
    (Or.inl rfl) (Or.inr rfl) (deployment_cdoFrm hw lifecycleKeep) hi h

namespace EpochFundsWitness
open Steps.Witness

def getting : ContractState := {EpochEndWitness.started with sender := cdo}
def sending : ContractState :=
  {FundingNonvacuity.before.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0 with sender := cdo}

theorem getting_wiring : DeploymentWiring getting := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem sending_wiring : DeploymentWiring sending := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem get_nonvacuous : ∃ s t, DeploymentWiring s ∧ RunningEndDate s ∧
    IdleCDOEpochVariant.getFundsFromBorrower ctx 1 s = .success () t ∧ RunningEndDate t := by
  have hi : RunningEndDate getting := by intro _; decide +kernel
  have ho : okB ((IdleCDOEpochVariant.getFundsFromBorrower ctx 1).run getting) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB ho
  have h := run_success_iff.mp hr
  exact ⟨getting,t,getting_wiring,hi,h,
    getFundsFromBorrower_preserves_RunningEndDate ctx 1 getting_wiring hi h⟩

theorem send_nonvacuous : ∃ s t, DeploymentWiring s ∧ RunningEndDate s ∧
    IdleCDOEpochVariant.sendFundsToBorrower ctx 1 s = .success () t ∧ RunningEndDate t := by
  have hi : RunningEndDate sending := RunningEndDate.of_stopped (by decide +kernel)
  have ho : okB ((IdleCDOEpochVariant.sendFundsToBorrower ctx 1).run sending) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB ho
  have h := run_success_iff.mp hr
  exact ⟨sending,t,sending_wiring,hi,h,
    sendFundsToBorrower_preserves_RunningEndDate ctx 1 sending_wiring hi h⟩
theorem accounting_nonvacuous : ∃ s t, DeploymentWiring s ∧ RunningEndDate s ∧
    IdleCDOEpochVariant.updateAccounting ctx s = .success () t ∧ RunningEndDate t := by
  have hw := EpochEndWitness.before_wiring
  have hi : RunningEndDate EpochEndWitness.before := RunningEndDate.of_stopped (by decide +kernel)
  have ho : okB ((IdleCDOEpochVariant.updateAccounting ctx).run EpochEndWitness.before) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB ho
  have h := run_success_iff.mp hr
  exact ⟨EpochEndWitness.before,t,hw,hi,h,updateAccounting_preserves_RunningEndDate ctx hw hi h⟩
end EpochFundsWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
