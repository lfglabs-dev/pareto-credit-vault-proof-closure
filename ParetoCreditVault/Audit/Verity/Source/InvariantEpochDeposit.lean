import ParetoCreditVault.Audit.Verity.Source.InvariantEpochMint

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators
section DeploymentClosure
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem cdoDeployFrm_epoch_instantBalance (tok strat tr : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._virtualBalance ctx tr true) := by
  simp -zeta only [IdleCDOEpochVariant._virtualBalance, ↓reduceIte, IdleCDOEpochVariant._trancheSupply,
    IdleCDOEpochVariant._tranchePrice]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cdoDeployFrm_withCallsRd _ _ | exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_getAARatio_instant (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._getAARatio ctx true) := by
  simp -zeta only [IdleCDOEpochVariant._getAARatio, ↓reduceIte]
  repeat' (first | with_reducible exact cdoDeployFrm_epoch_instantBalance _ _ _ _ | apply_assumption | hoare_jp | hoare_step)

theorem cdoDeployFrm_epoch_updateSplitRatio (tok strat : Address) (ratio : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._updateSplitRatio ratio) := by
  simp -zeta only [IdleCDOEpochVariant._updateSplitRatio]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)

/-- Choose a helper by its syntactic callee, avoiding reduction of unrelated generated bodies. -/
syntax "deploy_call " ident " => " tactic : tactic
elab_rules : tactic
  | `(tactic| deploy_call $fn:ident => $step:tactic) => do
    let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo fn
    let target ← Lean.Elab.Tactic.getMainTarget
    unless target.getAppArgs.size == 3 && target.getAppArgs[2]!.getAppFn.isConstOf name do
      throwError "different contract call"
    Lean.Elab.Tactic.evalTactic step

elab "deploy_join" : tactic => do
  let target ← Lean.Elab.Tactic.getMainTarget
  unless target.getAppArgs.size == 3 && target.getAppArgs[2]!.isLet do
    throwError "no generated join point"
  Lean.Elab.Tactic.evalTactic (← `(tactic| hoare_jp))

elab "deploy_assumption" : tactic => do
  let target ← Lean.Elab.Tactic.getMainTarget
  unless target.getAppFn.isConstOf ``Hoare && target.getAppArgs.size == 3 &&
      target.getAppArgs[2]!.getAppFn.isFVar do
    throwError "not a Hoare goal"
  Lean.Elab.Tactic.evalTactic (← `(tactic| (with_reducible apply_assumption; done)))

theorem cdoFixedDeployFrm_epoch_strategyDeposit_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyDeposit ctx target amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyDeposit]
  repeat' (with_reducible hoare_step)
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_deposit cdo strat tok ctx amount)

theorem cdoDeployFrm_epoch_guarded (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._guarded ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant._guarded]
  repeat' (first | with_reducible exact cdoDeployFrm_epoch_getContractValue _ _ _ | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_transferUnderlyingsFrom (tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (src dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._transferUnderlyingsFrom ctx src dst amount) := by
  simpa only [IdleCDOEpochVariant._transferUnderlyingsFrom, IdleCDOCreditVault._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom, IdleCDOCreditVault._safeTransferFrom,
    IdleCDOEpochVariant.token, IdleCDOCreditVault.token] using
      cdoDeployFrm_transferUnderlyingsFrom tok strat ctx src dst amount

theorem cdoDeployFrm_epoch_keyringCheckCredential (tok strat key : Address) (policy : Uint256) (user : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._keyringCheckCredential key policy user) := by
  simp only [IdleCDOEpochVariant._keyringCheckCredential]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoDeployFrm_withCallsRd _ _

theorem cdoDeployFrm_epoch_contractTokenBalance (tok strat target : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._contractTokenBalance ctx target) := by
  simp only [IdleCDOEpochVariant._contractTokenBalance]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoDeployFrm_withCallsRd _ _

theorem cdoFixedDeployFrm_epoch_deposit (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._deposit ctx amount tr) := by
  simp -zeta only [IdleCDOEpochVariant._deposit, IdleCDOEpochVariant._depositInStrategy]
  repeat' (first
    | with_reducible exact cdoFixedDeployFrm_epoch_mintSharesAtCurrPrice _ _ _ _ _ _ _ hne
    | (deploy_call IdleCDOEpochVariant._guarded => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_guarded _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateAccounting => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyingsFrom => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyings => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._getAARatio => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_getAARatio_instant _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateSplitRatio => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateSplitRatio _ _ _))
    | (with_reducible apply cdoFixedDeployFrm_epoch_strategyDeposit_read; simpa only [IdleCDOEpochVariant.strategy] using ha)
    | (deploy_call IdleCDOEpochVariant._contractTokenBalance => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_contractTokenBalance _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._keyringCheckCredential => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_keyringCheckCredential _ _ _ _ _))
    | with_reducible hoare_step)

theorem cdoFixedDeployFrm_epoch_depositAA (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.depositAA ctx amount) := by
  simp only [IdleCDOEpochVariant.depositAA]
  repeat' (with_reducible hoare_step)
  obtain ⟨s, hi, he⟩ := ha
  apply cdoFixedDeployFrm_epoch_deposit
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_aa

theorem cdoFixedDeployFrm_epoch_depositBB (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.depositBB ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant.depositBB, IdleCDOEpochVariant._checkNotAuthorized]
  repeat' (with_reducible hoare_step)
  obtain ⟨s, hi, he⟩ := ha
  apply cdoFixedDeployFrm_epoch_deposit
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_bb

theorem cdo_epochDepositAA_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (hi : DeployState s) (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : DeployState t := by
  exact (cdoFixedDeployFrm_epoch_depositAA s.thisAddress (tokenOf s) (strategyOf s) ctx amount
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1

theorem cdo_epochDepositBB_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (hi : DeployState s) (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : DeployState t := by
  exact (cdoFixedDeployFrm_epoch_depositBB s.thisAddress (tokenOf s) (strategyOf s) ctx amount
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1

end DeploymentClosure
end ParetoCreditVault.Audit.Verity.Source.Invariant
