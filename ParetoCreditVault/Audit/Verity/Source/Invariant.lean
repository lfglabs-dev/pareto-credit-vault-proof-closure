import ParetoCreditVault.Audit.Verity.Source.InvariantEpochFrames

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators
section DeploymentClosure
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem cdoFixedDeployFrm_mintSharesAtCurrPrice (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOCreditVault._mintSharesAtCurrPrice ctx amount dst tr) := by
  simp -zeta only [IdleCDOCreditVault._mintSharesAtCurrPrice, IdleCDOCreditVault._lastSavedNAV, IdleCDOCreditVault._trancheSupply]
  repeat' (first | exact cdoFixedDeployFrm_mintShares cdo tok strat tr dst ctx _ _ hne | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoDeployFrm_instantBalance (tok strat tr : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._virtualBalance ctx tr true) := by
  simp -zeta only [IdleCDOCreditVault._virtualBalance, ↓reduceIte, IdleCDOCreditVault._trancheSupply,
    IdleCDOCreditVault._tranchePrice]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cdoDeployFrm_withCallsRd _ _ | exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_getAARatio_instant (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._getAARatio ctx true) := by
  simp -zeta only [IdleCDOCreditVault._getAARatio, ↓reduceIte]
  repeat' (first | with_reducible exact cdoDeployFrm_instantBalance _ _ _ _ | apply_assumption | hoare_jp | hoare_step)

theorem cdoDeployFrm_updateSplitRatio (tok strat : Address) (ratio : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._updateSplitRatio ratio) := by
  simp -zeta only [IdleCDOCreditVault._updateSplitRatio]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)

theorem cdoFixedDeployFrm_strategyDeposit_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOCreditVault._strategyDeposit ctx target amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOCreditVault._strategyDeposit]
  repeat' (with_reducible hoare_step)
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_deposit cdo strat tok ctx amount)

theorem cdoDeployFrm_guarded (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._guarded ctx amount) := by
  simp -zeta only [IdleCDOCreditVault._guarded]
  repeat' (first | with_reducible exact cdoDeployFrm_getContractValue _ _ _ | with_reducible hoare_step)

theorem cdoFixedDeployFrm_deposit (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOCreditVault._deposit ctx amount tr) := by
  simp -zeta only [IdleCDOCreditVault._deposit,
    IdleCDOCreditVault._contractTokenBalance]
  repeat' (first
    | with_reducible exact cdoFixedDeployFrm_mintSharesAtCurrPrice _ _ _ _ _ _ _ hne
    | with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_guarded _ _ _ _)
    | with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_updateAccounting _ _ _)
    | with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_transferUnderlyingsFrom _ _ _ _ _ _)
    | with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_getAARatio_instant _ _ _)
    | with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_updateSplitRatio _ _ _)
    | (with_reducible apply cdoFixedDeployFrm_strategyDeposit_read; simpa only [IdleCDOCreditVault.strategy] using ha)
    | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_withCallsRd _ _ _

theorem cdoFixedDeployFrm_depositAA (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOCreditVault.depositAA ctx amount) := by
  simp only [IdleCDOCreditVault.depositAA]
  repeat' (with_reducible hoare_step)
  obtain ⟨s, hi, he⟩ := ha
  apply cdoFixedDeployFrm_deposit
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_aa

theorem cdoFixedDeployFrm_depositBB (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOCreditVault.depositBB ctx amount) := by
  simp -zeta only [IdleCDOCreditVault.depositBB, IdleCDOCreditVault._checkNotAuthorized]
  repeat' (with_reducible hoare_step)
  obtain ⟨s, hi, he⟩ := ha
  apply cdoFixedDeployFrm_deposit
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_bb

theorem cdo_depositAA_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (hi : DeployState s) (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) : DeployState t := by
  exact (cdoFixedDeployFrm_depositAA s.thisAddress (tokenOf s) (strategyOf s) ctx amount
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1

theorem cdo_depositBB_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (hi : DeployState s) (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) : DeployState t := by
  exact (cdoFixedDeployFrm_depositBB s.thisAddress (tokenOf s) (strategyOf s) ctx amount
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1

theorem cdoFixedDeployFrm_epoch_mintShares (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (shares underlyings : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._mintShares ctx tr dst shares underlyings) := by
  simp -zeta only [IdleCDOEpochVariant._mintShares, IdleCDOEpochVariant._trancheMint]
  refine Hoare.bind' (cdoFixedDeployFrm_trancheMint cdo tok strat tr dst shares hne) (fun _ => ?_)
  repeat' (first | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)

theorem cdoFixedDeployFrm_epoch_mintSharesAtCurrPrice (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amount dst tr) := by
  simp -zeta only [IdleCDOEpochVariant._mintSharesAtCurrPrice, IdleCDOEpochVariant._lastSavedNAV, IdleCDOEpochVariant._trancheSupply]
  repeat' (first | with_reducible exact cdoFixedDeployFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne | apply_assumption | hoare_jp | with_reducible hoare_step)
  all_goals first | exact hne | exact hne.symm | exact cdoFixedDeployFrm_viewRet _ _ _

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
  simp -zeta only [IdleCDOEpochVariant._deposit]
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

theorem cdoFixedDeployFrm_epoch_strategyMint_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyMintStrategyTokens ctx target amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyMintStrategyTokens]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_mintStrategyTokens cdo strat tok amount)

theorem cdoDeployFrm_epoch_calcInterest (tok strat : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._calcInterest amount) := by
  simp -zeta only [IdleCDOEpochVariant._calcInterest, IdleCDOEpochVariant._getStrategyApr,
    IdleCDOEpochVariant._strategyGetApr, IdleCDOEpochVariant._calcInterestWithApr]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_calculateManagementFee (tok strat : Address) (nav duration : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._calculateManagementFee nav duration) := by
  simp -zeta only [IdleCDOEpochVariant._calculateManagementFee, IdleCDOEpochVariant._strategyEpochNumber]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_performanceFee (tok strat : Address) (gain : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._performanceFee gain) := by
  simp -zeta only [IdleCDOEpochVariant._performanceFee]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_calcTrancheInterestShare (tok strat : Address) (interest : Uint256) (tr : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._calcTrancheInterestShare interest tr) := by
  simp -zeta only [IdleCDOEpochVariant._calcTrancheInterestShare]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_lastSavedNAV (tok strat : Address) (tr : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._lastSavedNAV tr) := by
  simp -zeta only [IdleCDOEpochVariant._lastSavedNAV]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_projectedTrancheNAV (tok strat : Address) (interest : Uint256) (tr : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._projectedTrancheNAV interest tr amount) := by
  simp -zeta only [IdleCDOEpochVariant._projectedTrancheNAV]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._lastSavedNAV => exact cdoDeployFrm_epoch_lastSavedNAV _ _ _)
    | (deploy_call IdleCDOEpochVariant._calculateManagementFee => exact cdoDeployFrm_epoch_calculateManagementFee _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._virtualPriceAux => exact cdoDeployFrm_epoch_virtualPriceAux _ _ _ _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_borrower (tok strat : Address)  :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._borrower) := by
  simp -zeta only [IdleCDOEpochVariant._borrower, IdleCDOEpochVariant._strategyBorrower]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_trancheSupply (tok strat : Address) (tr : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._trancheSupply tr) := by
  simp -zeta only [IdleCDOEpochVariant._trancheSupply]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_isWalletAllowed (tok strat user : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant.isWalletAllowed user) := by
  simp -zeta only [IdleCDOEpochVariant.isWalletAllowed]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._keyringCheckCredential => exact cdoDeployFrm_epoch_keyringCheckCredential _ _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoFixedDeployFrm_depositDuringEpoch (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.depositDuringEpoch ctx amount tr) := by
  simp -zeta only [IdleCDOEpochVariant.depositDuringEpoch, IdleCDOEpochVariant._checkTranche,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._mintStrategyTokens]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._mintShares => with_reducible exact cdoFixedDeployFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariant._skimDonatedAssets => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_call IdleCDOEpochVariant._guarded => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_guarded _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateAccounting => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyingsFrom => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyings => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._calcInterest => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_calcInterest _ _ _))
    | (deploy_call IdleCDOEpochVariant._projectedTrancheNAV => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_projectedTrancheNAV _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._borrower => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_borrower _ _))
    | (deploy_call IdleCDOEpochVariant._trancheSupply => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_trancheSupply _ _ _))
    | (deploy_call IdleCDOEpochVariant.isWalletAllowed => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_isWalletAllowed _ _ _))
    | (deploy_call IdleCDOEpochVariant._strategyMintStrategyTokens => (with_reducible apply cdoFixedDeployFrm_epoch_strategyMint_read; simpa only [IdleCDOEpochVariant.strategy] using ha))
    | deploy_assumption
    | deploy_join
    | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)

theorem cdo_depositDuringEpoch_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (hi : DeployState s) (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : DeployState t := by
  have htr : tr = aaOf s ∨ tr = bbOf s := by
    have hx := h
    unfold IdleCDOEpochVariant.depositDuringEpoch at hx
    obtain ⟨u, s1, hc, _⟩ := bindM_success.mp hx
    exact (Steps.checkTranche_success hc).1
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hi.deployment.cdo.ne_aa
    · rw [e]; exact hi.deployment.cdo.ne_bb
  exact (cdoFixedDeployFrm_depositDuringEpoch s.thisAddress (tokenOf s) (strategyOf s) tr ctx amount hne
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1





theorem tranche_burn_balance_guard {s t : ContractState} {a : Address}
    {amount : Uint256} {v : Unit}
    (h : Tokens.IdleCDOTranche.burn a amount s = .success v t) :
    amount.val ≤ (s.readMap 0 a).val := by
  unfold Tokens.IdleCDOTranche.burn at h
  peel sender s1 hSender
  obtain ⟨rfl, rfl⟩ := msgSender_inv hSender
  peel minter s2 hMinter
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv hMinter
  peel authorized s3 hAuth
  obtain ⟨_, rfl⟩ := require_inv hAuth
  simp only [Tokens.IdleCDOTranche._burn, Tokens.IdleCDOTranche._beforeTokenTransfer,
    pure_bind_c] at h
  peel nonzero s4 hNonzero
  obtain ⟨_, rfl⟩ := require_inv hNonzero
  peel balance s5 hBalance
  obtain ⟨rfl, rfl⟩ := getMapping_inv hBalance
  peel enough s6 hEnough
  obtain ⟨hEnough, rfl⟩ := require_inv hEnough
  exact (Core.Uint256.le_def _ _).mp (of_decide_eq_true hEnough)

theorem erc20Burn_balances {s : ContractState} {a : Address} {amount : Uint256}
    (hb : amount.val ≤ (s.readMap 0 a).val) (u : Fin (2 ^ 160)) :
    ((Steps.erc20Burn s a amount).readMap 0 (Core.Address.ofNat u.val)).val =
      Function.update (fun v : Fin (2 ^ 160) => (s.readMap 0 (Core.Address.ofNat v.val)).val)
        (addressIndex a) ((s.readMap 0 a).val - amount.val) u := by
  by_cases hu : u = addressIndex a
  · subst u
    simp [Steps.erc20Burn, mapState, ContractState.readMap, ContractState.storageMap,
      ContractState.writeSlot, ContractState.writeMap, address_of_index]
    exact Core.Uint256.subNoWrap hb
  · have haddr : Core.Address.ofNat u.val ≠ a := fun h => hu ((address_eq_index u a).mp h)
    simp [Steps.erc20Burn, mapState, ContractState.readMap, ContractState.storageMap,
      ContractState.writeSlot, ContractState.writeMap, Function.update_of_ne hu, haddr]

theorem tranche_burn_preserves_activeTokenConsistency {s t : ContractState}
    {a : Address} {amount : Uint256} {v : Unit} (hi : ActiveTokenConsistency s 0 2)
    (h : Tokens.IdleCDOTranche.burn a amount s = .success v t) : ActiveTokenConsistency t 0 2 := by
  have hb := tranche_burn_balance_guard h
  have hs := hb.trans (active_balance_le_supply hi a)
  have hj := Steps.tranche_burn_success h
  rw [hj]
  constructor
  · change (∑ u : Fin (2 ^ 160),
      ((Steps.erc20Burn s a amount).readMap 0 (Core.Address.ofNat u.val)).val) ≤
      ((Steps.erc20Burn s a amount).readSlot 2).val
    have hSupply : ((Steps.erc20Burn s a amount).readSlot 2).val =
        (s.readSlot 2).val - amount.val := by
      simpa [Steps.erc20Burn, mapState, ContractState.readSlot,
        ContractState.writeMap, ContractState.writeSlot, ContractState.storage] using Core.Uint256.subNoWrap hs
    rw [hSupply]
    simp_rw [erc20Burn_balances hb]
    have hsum := balanceSum_update_delta
      (fun u : Fin (2 ^ 160) => (s.readMap 0 (Core.Address.ofNat u.val)).val)
      (addressIndex a) ((s.readMap 0 a).val - amount.val)
    simp only [address_of_index] at hsum
    have hi := hi.balances_le_supply
    omega
  · exact ((Steps.erc20Burn s a amount).readSlot 2).isLt

theorem tranche_burn_hop_preserves_underlyingTokenConsistency {s t : ContractState}
    {tok a : Address} {amount : Uint256} {v : Unit}
    (hne : s.thisAddress.toNat ≠ tok.toNat) (hi : TokenConsistency s tok 0 2)
    (h : Contract.hopCall tok (Tokens.IdleCDOTranche.burn a amount) s = .success v t) :
    TokenConsistency t tok 0 2 := by
  exact hopCall_preserves_tokenConsistency hne hi
    (fun _ _ _ hp hb => tranche_burn_preserves_activeTokenConsistency hp hb) h


theorem erc20Burn_storageWords (s : ContractState) (a : Address) (amount : Uint256) (k : StorageKey)
    (hslot : k ≠ .slot 2) (huser : k ≠ .map 0 a) :
    (Steps.erc20Burn s a amount).storageWords k = s.storageWords k := by
  simp [Steps.erc20Burn, mapState, ContractState.writeMap, ContractState.writeSlot, hslot, huser]

theorem erc20Burn_addrKeep (s : ContractState) (a : Address) (amount : Uint256) :
    Steps.AddrKeep s (Steps.erc20Burn s a amount) := by
  exact (Steps.AddrKeep.mapState _ _ _ _).trans (Steps.AddrKeep.writeSlot _ _ _)

theorem tranche_burn_hop_protected {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t)
    (k : StorageKey) (ha : ¬ Steps.OwnAlias s.thisAddress.toNat k)
    (hp : Steps.HopKey tr.toNat k)
    (hslot : Steps.toInner s.thisAddress.toNat tr.toNat k ≠ .slot 2)
    (huser : Steps.toInner s.thisAddress.toNat tr.toNat k ≠ .map 0 dst)
    :
    t.storageWords k = s.storageWords k := by
  have hj := Steps.hopCall_effect' (f := fun w => Steps.erc20Burn w dst amount) hne (fun _ _ hb => Steps.tranche_burn_success hb) h
  rw [hj.sw]
  exact Steps.hopEffect_sw k ha hp (erc20Burn_storageWords _ _ _ _ hslot huser)

theorem tranche_burn_hop_rootSlot {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t) (n : Nat) :
    t.readSlot n = s.readSlot n := by
  apply tranche_burn_hop_protected hne h (.slot n)
  all_goals simp [Steps.OwnAlias, Steps.HopKey, Steps.toInner]

theorem tranche_burn_hop_contractSlot {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t)
    (n : Nat) (hn : n ≠ 2 ∨ other ≠ tr) :
    t.storageWords (.contractSlot other.toNat n) = s.storageWords (.contractSlot other.toNat n) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_burn_hop_protected hne h (.contractSlot other.toNat n)
  · simpa [Steps.OwnAlias] using hnat
  · trivial
  all_goals by_cases hc : other.toNat = tr.toNat
  all_goals simp only [Steps.toInner, hc, if_true, if_false]
  all_goals first
    | (simp; done)
    | (rcases hn with hn | hn
       · simpa using hn
       · exact False.elim (hn (Core.Address.toNat_injective _ _ hc)))

theorem tranche_burn_hop_map {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t)
    (n : Nat) (u : Address) (hn : n ≠ 0 ∨ other ≠ tr) :
    t.storageWords (.scoped other.toNat (.map n u)) = s.storageWords (.scoped other.toNat (.map n u)) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_burn_hop_protected hne h (.scoped other.toNat (.map n u))
  · simpa [Steps.OwnAlias] using hnat
  · intro _; rfl
  all_goals by_cases hc : other.toNat = tr.toNat
  all_goals simp only [Steps.toInner, hc, if_true, if_false]
  all_goals first
    | (simp; done)
    | (rcases hn with hn | hn
       · simp [hn]
       · exact False.elim (hn (Core.Address.toNat_injective _ _ hc)))

theorem tranche_burn_hop_map2 {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t)
    (n : Nat) (a b : Address) :
    t.storageWords (.scoped other.toNat (.map2 n a b)) = s.storageWords (.scoped other.toNat (.map2 n a b)) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_burn_hop_protected hne h (.scoped other.toNat (.map2 n a b))
  · simpa [Steps.OwnAlias] using hnat
  · intro _; rfl
  all_goals by_cases hc : other.toNat = tr.toNat <;> simp [Steps.toInner, hc]

theorem tranche_burn_hop_addrKeep {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t) :
    Steps.AddrKeep s t := by
  have hj := Steps.hopCall_effect' (f := fun w => Steps.erc20Burn w dst amount) hne (fun _ _ hb => Steps.tranche_burn_success hb) h
  exact Steps.AddrKeep.of_jrnl
    (Steps.AddrKeep.hop (Steps.natne hne) (erc20Burn_addrKeep _ _ _)) hj


/-- Every successful generated tranche burn preserves deployment obligations.
A tranche may coincide with the underlying or strategy token. -/
theorem tranche_burn_hop_preserves_DeployState {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hi : DeployState s) (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t) :
    DeployState t := by
  have ha := tranche_burn_hop_addrKeep hne h
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (ha.keys (.addr 212) trivial)
  have ht : tokenOf t = tokenOf s := congrArg wordToAddress (ha.keys (.addr 207) trivial)
  have hsupply := tranche_burn_hop_contractSlot hne hi.deployment.cdo.ne_strat h 103 (Or.inl (by decide +kernel))
  have hbal (u : Fin (2 ^ 160)) := tranche_burn_hop_map hne hi.deployment.cdo.ne_strat h 101
    (Core.Address.ofNat u.val) (Or.inl (by decide +kernel))
  refine ⟨deployment_of_keep hi.deployment ha (tranche_burn_hop_rootSlot hne h _), ?_, ?_, ?_, ?_⟩
  · rw [ht]
    by_cases htr : tr = tokenOf s
    · subst tr
      exact tranche_burn_hop_preserves_underlyingTokenConsistency (Steps.natne hi.deployment.cdo.ne_tok) hi.underlying h
    · constructor
      · have hm (u : Fin (2 ^ 160)) := tranche_burn_hop_map hne hi.deployment.cdo.ne_tok h 0
          (Core.Address.ofNat u.val) (Or.inr (Ne.symm htr))
        change (∑ u : Fin (2 ^ 160), (t.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val)))).val) ≤ (t.storageWords (.contractSlot (tokenOf s).toNat 2)).val
        simp_rw [hm]
        rw [tranche_burn_hop_contractSlot hne hi.deployment.cdo.ne_tok h 2 (Or.inr (Ne.symm htr))]
        exact hi.underlying.balances_le_supply
      · exact (t.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
  · rw [hst]
    constructor
    · change (∑ u : Fin (2 ^ 160), (t.storageWords (.scoped (strategyOf s).toNat
        (.map 101 (Core.Address.ofNat u.val)))).val) ≤ (t.storageWords (.contractSlot (strategyOf s).toNat 103)).val
      simp_rw [hbal]
      rw [hsupply]
      exact hi.strategy.balances_le_supply
    · exact (t.storageWords (.contractSlot (strategyOf s).toNat 103)).isLt
  · unfold RecoveryInitialized
    rw [hst]
    change t.storageWords (.contractSlot (strategyOf s).toNat 231) ≠ 0
    rw [tranche_burn_hop_contractSlot hne hi.deployment.cdo.ne_strat h 231 (Or.inl (by decide +kernel))]
    exact hi.initialized
  · constructor
    · rw [ht, hst, ha.this_eq, tranche_burn_hop_map2 hne hi.deployment.cdo.ne_tok h]
      exact hi.allowances.underlying_to_strategy
    · rw [hst, ha.this_eq, tranche_burn_hop_map2 hne hi.deployment.cdo.ne_strat h]
      exact hi.allowances.shares_to_strategy
    · rw [ht, hst, ha.this_eq, tranche_burn_hop_map2 hne hi.deployment.cdo.ne_tok h]
      exact hi.allowances.no_reverse_underlying


theorem cdoFixedDeployFrm_trancheBurn (cdo tok strat tr dst : Address) (amount : Uint256)
    (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount)) := by
  intro s v t hi h
  have hst : s.thisAddress ≠ tr := by rw [hi.2]; exact hne
  exact cdoFixedDeployFrm_of hi (tranche_burn_hop_addrKeep hst h)
    (tranche_burn_hop_preserves_DeployState hi.1.1 hst h)

theorem cdoFixedDeployFrm_epoch_withdrawOps (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount underlyings : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._withdrawOps ctx amount underlyings tr) := by
  simp -zeta only [IdleCDOEpochVariant._withdrawOps, IdleCDOEpochVariant._trancheBurn]
  repeat' (first
    | (deploy_call Contract.hopCall => with_reducible exact cdoFixedDeployFrm_trancheBurn _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariant._getAARatio => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_getAARatio_instant _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateSplitRatio => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateSplitRatio _ _ _))
    | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)

theorem cdoDeployFrm_strategyRequestWithdraw (tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount principal : Uint256) (user : Address) :
    Hoare (cdoDeployFrm tok strat) (Contract.hopCall strat (IdleCreditVault.requestWithdraw ctx amount user principal)) := by
  intro s v t hi h
  have hne : s.thisAddress ≠ strat := by rw [← hi.2.2]; exact hi.1.deployment.cdo.ne_strat
  obtain ⟨u, hu, rfl⟩ := (hopCall_success hne).mp h
  have hf := (strategy_requestWithdraw_protected ctx amount principal user) _ _ _ trivial hu
  have ha : Steps.AddrKeep s (s.exitHop u s.thisAddress strat) := by
    have hh := Steps.AddrKeep.hop (f := fun _ => u) (Steps.natne hne) (strategyRequestFrame_addrKeep hf.1)
    exact ⟨rfl, rfl, hh.keys⟩
  apply cdoDeployFrm_of hi ha
  rw [← hi.2.2] at hu ⊢
  exact strategy_requestWithdraw_preserves_DeployState hi.1 hu

theorem cdoDeployFrm_strategyRequestInstantWithdraw (tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (user : Address) :
    Hoare (cdoDeployFrm tok strat) (Contract.hopCall strat (IdleCreditVault.requestInstantWithdraw ctx amount user)) := by
  intro s v t hi h
  have hne : s.thisAddress ≠ strat := by rw [← hi.2.2]; exact hi.1.deployment.cdo.ne_strat
  obtain ⟨u, hu, rfl⟩ := (hopCall_success hne).mp h
  have hf := (strategy_requestInstantWithdraw_protected ctx amount user) _ _ _ trivial hu
  have ha : Steps.AddrKeep s (s.exitHop u s.thisAddress strat) := by
    have hh := Steps.AddrKeep.hop (f := fun _ => u) (Steps.natne hne) (strategyRequestFrame_addrKeep hf.1)
    exact ⟨rfl, rfl, hh.keys⟩
  apply cdoDeployFrm_of hi ha
  rw [← hi.2.2] at hu ⊢
  exact strategy_requestInstantWithdraw_preserves_DeployState hi.1 hu


theorem cdoDeployFrm_epoch_managedContractValue (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._managedContractValue ctx) := by
  simp -zeta only [IdleCDOEpochVariant._managedContractValue]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._contractTokenBalance => exact cdoDeployFrm_epoch_contractTokenBalance _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_userTrancheBal (tok strat user tr : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._userTrancheBal user tr) := by
  simp only [IdleCDOEpochVariant._userTrancheBal]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_trancheToUnderlyings (tok strat tr : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._trancheToUnderlyings amount tr) := by
  simp -zeta only [IdleCDOEpochVariant._trancheToUnderlyings]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._trancheSupply => exact cdoDeployFrm_epoch_trancheSupply _ _ _)
    | (deploy_call IdleCDOEpochVariant._lastSavedNAV => exact cdoDeployFrm_epoch_lastSavedNAV _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_withdrawRequestManagementFeeDuration (tok strat : Address) :
    Hoare (cdoDeployFrm tok strat) IdleCDOEpochVariant._withdrawRequestManagementFeeDuration := by
  simp -zeta only [IdleCDOEpochVariant._withdrawRequestManagementFeeDuration]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_totalWithdrawFees (tok strat : Address) (principal interest : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._totalWithdrawFees principal interest) := by
  simp -zeta only [IdleCDOEpochVariant._totalWithdrawFees]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._withdrawRequestManagementFeeDuration => exact cdoDeployFrm_epoch_withdrawRequestManagementFeeDuration _ _)
    | (deploy_call IdleCDOEpochVariant._calculateManagementFee => exact cdoDeployFrm_epoch_calculateManagementFee _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._performanceFee => exact cdoDeployFrm_epoch_performanceFee _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_calcInterestWithdrawRequest (tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._calcInterestWithdrawRequest ctx amount tr) := by
  simp -zeta only [IdleCDOEpochVariant._calcInterestWithdrawRequest]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._managedContractValue => exact cdoDeployFrm_epoch_managedContractValue _ _ _)
    | (deploy_call IdleCDOEpochVariant._calcInterest => exact cdoDeployFrm_epoch_calcInterest _ _ _)
    | (deploy_call IdleCDOEpochVariant._calcTrancheInterestShare => exact cdoDeployFrm_epoch_calcTrancheInterestShare _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._lastSavedNAV => exact cdoDeployFrm_epoch_lastSavedNAV _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoFixedDeployFrm_epoch_strategyRequestWithdraw_read (cdo tok strat target user : Address)
    (ctx : Contracts.ExecutableCallContext) (amount principal : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyRequestWithdraw ctx target amount user principal) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyRequestWithdraw]
  exact cdoDeployFrm_strategyRequestWithdraw _ _ _ _ _ _

theorem cdoFixedDeployFrm_epoch_strategyRequestInstantWithdraw_read (cdo tok strat target user : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx target amount user) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyRequestInstantWithdraw]
  exact cdoDeployFrm_strategyRequestInstantWithdraw _ _ _ _ _

theorem cdoFixedDeployFrm_requestWithdraw (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.requestWithdraw ctx amount tr) := by
  simp -zeta only [IdleCDOEpochVariant.requestWithdraw, IdleCDOEpochVariant._checkTranche,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._isInstantWithdrawEnabled,
    IdleCDOEpochVariant._strategyUnscaledApr]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._withdrawOps => exact cdoFixedDeployFrm_epoch_withdrawOps _ _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariant._skimDonatedAssets => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateAccounting => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariant.isWalletAllowed => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_isWalletAllowed _ _ _))
    | (deploy_call IdleCDOEpochVariant._userTrancheBal => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_userTrancheBal _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._trancheToUnderlyings => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_trancheToUnderlyings _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._calcInterestWithdrawRequest => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_calcInterestWithdrawRequest _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._totalWithdrawFees => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_totalWithdrawFees _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._strategyRequestWithdraw => (apply cdoFixedDeployFrm_epoch_strategyRequestWithdraw_read; simpa only [IdleCDOEpochVariant.strategy] using ha))
    | (deploy_call IdleCDOEpochVariant._strategyRequestInstantWithdraw => (apply cdoFixedDeployFrm_epoch_strategyRequestInstantWithdraw_read; simpa only [IdleCDOEpochVariant.strategy] using ha))
    | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals first
    | exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)
    | exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdo_requestWithdraw_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (hi : DeployState s) (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : DeployState t := by
  have htr : tr = aaOf s ∨ tr = bbOf s := by
    have hx := h
    unfold IdleCDOEpochVariant.requestWithdraw at hx
    obtain ⟨u, s1, hc, _⟩ := bindM_success.mp hx
    exact (Steps.checkTranche_success hc).1
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hi.deployment.cdo.ne_aa
    · rw [e]; exact hi.deployment.cdo.ne_bb
  exact (cdoFixedDeployFrm_requestWithdraw s.thisAddress (tokenOf s) (strategyOf s) tr ctx amount hne
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1


theorem deployState_of_sameWords {s t : ContractState} (hi : DeployState s)
    (hw : t.storageWords = s.storageWords) (ht : t.thisAddress = s.thisAddress) : DeployState t := by
  have hr (n : Nat) : t.readAddrSlot n = s.readAddrSlot n := congrArg wordToAddress (congrFun hw (.addr n))
  have hst : strategyOf t = strategyOf s := hr _
  have htok : tokenOf t = tokenOf s := hr _
  have haa : aaOf t = aaOf s := hr _
  have hbb : bbOf t = bbOf s := hr _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [hst, htok, haa, hbb]
      constructor
      · rw [hr]; exact hi.deployment.cdo.strat_eq
      · rw [hr]; exact hi.deployment.cdo.stratTok_eq
      · rw [hr]; exact hi.deployment.cdo.tok_eq
      · rw [hr]; exact hi.deployment.cdo.aa_eq
      · rw [hr]; exact hi.deployment.cdo.bb_eq
      · rw [ht]; exact hi.deployment.cdo.ne_strat
      · rw [ht]; exact hi.deployment.cdo.ne_tok
      · rw [ht]; exact hi.deployment.cdo.ne_aa
      · rw [ht]; exact hi.deployment.cdo.ne_bb
      · exact hi.deployment.cdo.strat_ne_tok
      · rw [hw, ht]; exact hi.deployment.cdo.strat_cdo
      · rw [hw]; exact hi.deployment.cdo.strat_tok
    · unfold parkedAddr; rw [hw, hst, htok]; exact hi.deployment.strategy_token
    · unfold parkedAddr; rw [hw, haa, ht]; exact hi.deployment.aa_minter
    · unfold parkedAddr; rw [hw, hbb, ht]; exact hi.deployment.bb_minter
    · change t.storageWords (.slot _) = 0
      rw [hw]; exact hi.deployment.programmable_zero
    · simpa only [haa,hbb,htok,hst] using hi.deployment.tranche_fresh
  · rw [htok]; constructor
    · rw [hw]; exact hi.underlying.balances_le_supply
    · rw [hw]; exact hi.underlying.supply_lt_word
  · rw [hst]; constructor
    · rw [hw]; exact hi.strategy.balances_le_supply
    · rw [hw]; exact hi.strategy.supply_lt_word
  · unfold RecoveryInitialized; rw [hst, hw]; exact hi.initialized
  · constructor
    · rw [htok, hst, ht, hw]; exact hi.allowances.underlying_to_strategy
    · rw [hst, ht, hw]; exact hi.allowances.shares_to_strategy
    · rw [htok, hst, ht, hw]; exact hi.allowances.no_reverse_underlying

theorem cdoFixedDeployFrm_selfCall {α : Type} (cdo tok strat : Address) (body : Contract α)
    (hb : Hoare (cdoFixedDeployFrm cdo tok strat) body) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (Contract.selfCall body) := by
  intro s v r hi h
  obtain ⟨t, ht, rfl⟩ := selfCall_success.mp h
  have he : (cdoFixedDeployFrm cdo tok strat).I
      { s with sender := s.thisAddress, msgValue := 0, returndata := [] } := by
    exact ⟨⟨deployState_of_sameWords hi.1.1 rfl rfl, hi.1.2.1, hi.1.2.2⟩, hi.2⟩
  obtain ⟨ha, hd⟩ := hb _ _ _ he ht
  have ha' : Steps.AddrKeep s
      { t with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue } := by
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    exact ha.keys k hk
  apply cdoFixedDeployFrm_of hi ha'
  exact deployState_of_sameWords hd.1.1 rfl ha.this_eq.symm

theorem cdoFixedDeployFrm_bindProgrammableZero {β : Type} (cdo tok strat : Address)
    (k : Uint256 → Contract β) (hk : Hoare (cdoFixedDeployFrm cdo tok strat) (k 0)) :
    Hoare (cdoFixedDeployFrm cdo tok strat)
      (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>= k) := by
  intro s v t hi h
  obtain ⟨a, s1, h1, h2⟩ := bindM_success.mp h
  obtain ⟨rfl, e⟩ := getStorage_inv h1
  subst s1
  rw [show s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 from hi.1.1.deployment.programmable_zero] at h2
  exact hk _ _ _ hi h2


theorem cdoFixedDeployFrm_authorize (cdo tok strat : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) IdleCDOEpochVariant._checkOnlyOwnerOrManager := by
  simp -zeta only [IdleCDOEpochVariant._checkOnlyOwnerOrManager, IdleCDOEpochVariant._checkNotAllowed,
    IdleCDOEpochVariant._strategyManager, IdleCDOEpochVariant.owner]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_mode (cdo tok strat : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) IdleCDOEpochVariant._checkProgrammableBorrowerMode := by
  simp only [IdleCDOEpochVariant._checkProgrammableBorrowerMode]
  apply cdoFixedDeployFrm_bindProgrammableZero
  simp -zeta
  with_reducible hoare_step

theorem cdoFixedDeployFrm_resolveStopEpochInterest (cdo tok strat : Address) (interest : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._resolveStopEpochInterest interest) := by
  simp only [IdleCDOEpochVariant._resolveStopEpochInterest]
  apply cdoFixedDeployFrm_bindProgrammableZero
  simp -zeta
  repeat' (with_reducible hoare_step)

theorem cdoFixedDeployFrm_withEvent (cdo tok strat : Address) :
    ∀ s e, (cdoFixedDeployFrm cdo tok strat).I s →
      (cdoFixedDeployFrm cdo tok strat).R s (withEvent s e) ∧
      (cdoFixedDeployFrm cdo tok strat).I (withEvent s e) := by
  intro s e hi
  obtain ⟨ha, hd⟩ := cdoDeployFrm_withEvent tok strat s e hi.1
  exact ⟨ha, hd, ha.this_eq.trans hi.2⟩

theorem cdoFixedDeployFrm_handleBorrowerDefault (cdo tok strat : Address) (ctx : Contracts.ExecutableCallContext) (funds : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._handleBorrowerDefault ctx funds) := by
  simp -zeta only [IdleCDOEpochVariant._handleBorrowerDefault, IdleCDOEpochVariant.paused, IdleCDOEpochVariant._pause, IdleCDOEpochVariant._msgSender]
  repeat' (first
    | (with_reducible apply cdoFixedDeployFrm_bindProgrammableZero; simp -zeta)
    | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals first
    | exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)
    | exact cdoFixedDeployFrm_withEvent _ _ _

theorem cdoFixedDeployFrm_strategyPendingWithdraws (cdo tok strat target : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyPendingWithdraws target) := by
  simp only [IdleCDOEpochVariant._strategyPendingWithdraws]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_getFundsFromBorrower (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.getFundsFromBorrower ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant.getFundsFromBorrower, IdleCDOEpochVariant._checkNotAllowed]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._borrower => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_borrower _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyingsFrom => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoFixedDeployFrm_feeReceiverAmount (cdo tok strat : Address) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._feeReceiverAmount amount) := by
  simp only [IdleCDOEpochVariant._feeReceiverAmount]
  repeat' (with_reducible hoare_step)

theorem cdoFixedDeployFrm_transferFeeUnderlyings (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._transferFeeUnderlyings ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant._transferFeeUnderlyings, IdleCDOEpochVariant.owner]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._feeReceiverAmount => exact cdoFixedDeployFrm_feeReceiverAmount _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._transferUnderlyings => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyings _ _ _ _ _))
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoFixedDeployFrm_previewLoss (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (loss : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds ctx target loss) := by
  simp only [IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_strategyPrepareStopEpochWithApr0Resolved_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (interest : Uint256) (isProg : Bool)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot IdleCDOEpochVariant.strategy.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx target interest isProg) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.1.2.2]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved]
  repeat' (with_reducible hoare_step)
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_prepareStopEpochWithApr0Resolved cdo strat tok ctx interest isProg)

theorem cdoFixedDeployFrm_strategyPrepareStopEpochWithApr0_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (interest : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot IdleCDOEpochVariant.strategy.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx target interest) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.1.2.2]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0,
    IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved]
  repeat' (with_reducible hoare_step)
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_prepareStopEpochWithApr0Resolved cdo strat tok ctx interest false)

theorem cdoFixedDeployFrm_strategyCollectWithdrawFunds_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot IdleCDOEpochVariant.strategy.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx target amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.1.2.2]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyCollectWithdrawFunds]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_collectWithdrawFunds cdo strat tok ctx amount)

theorem cdoFixedDeployFrm_strategyBurnStrategyTokens_read (cdo tok strat target : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot IdleCDOEpochVariant.strategy.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyBurnStrategyTokens ctx target amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.1.2.2]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyBurnStrategyTokens]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_burnStrategyTokens cdo strat tok amount)

theorem cdoFixedDeployFrm_mintSharesAtCurrPrice_readAA (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ tr = s.readAddrSlot IdleCDOEpochVariant.AATranche.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amount dst tr) := by
  obtain ⟨s, hi, he⟩ := hread
  apply cdoFixedDeployFrm_epoch_mintSharesAtCurrPrice
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_aa



theorem cdoFixedDeployFrm_calcInterestWithApr (cdo tok strat : Address) (amount apr : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._calcInterestWithApr amount apr) := by
  simp only [IdleCDOEpochVariant._calcInterestWithApr]
  repeat' (with_reducible hoare_step)

theorem cdoFixedDeployFrm_strategyDeposit_readSlot (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot IdleCDOEpochVariant.strategy.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyDeposit ctx target amount) := by
  apply cdoFixedDeployFrm_epoch_strategyDeposit_read
  simpa only [IdleCDOEpochVariant.strategy] using hread

theorem cdoFixedDeployFrm_strategyMint_readSlot (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot IdleCDOEpochVariant.strategy.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyMintStrategyTokens ctx target amount) := by
  apply cdoFixedDeployFrm_epoch_strategyMint_read
  simpa only [IdleCDOEpochVariant.strategy] using hread

theorem cdoFixedDeployFrm_stop_pendingInstant (cdo tok strat : Address)  :
    Hoare (cdoFixedDeployFrm cdo tok strat) IdleCDOEpochVariant._pendingInstant := by
  simp only [IdleCDOEpochVariant._pendingInstant, IdleCDOEpochVariant._strategyPendingInstantWithdraws]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_stop_pendingWithdrawals (cdo tok strat : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) IdleCDOEpochVariant._pendingWithdrawals := by
  simp only [IdleCDOEpochVariant._pendingWithdrawals, IdleCDOEpochVariant._strategyPendingWithdraws]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_mintStrategyTokens (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._mintStrategyTokens ctx amount) := by
  simp only [IdleCDOEpochVariant._mintStrategyTokens]
  repeat' (first
    | (apply cdoFixedDeployFrm_strategyMint_readSlot; assumption)
    | with_reducible hoare_step)

theorem cdoFixedDeployFrm_burnStrategyTokens (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._burnStrategyTokens ctx amount) := by
  simp only [IdleCDOEpochVariant._burnStrategyTokens]
  repeat' (first
    | (apply cdoFixedDeployFrm_strategyBurnStrategyTokens_read; assumption)
    | with_reducible hoare_step)

theorem cdoFixedDeployFrm_stop_maxApr (cdo tok strat : Address) (target : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyMaxApr target) := by
  simp only [IdleCDOEpochVariant._strategyMaxApr]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_stop_unscaledApr (cdo tok strat : Address) (target : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyUnscaledApr target) := by
  simp only [IdleCDOEpochVariant._strategyUnscaledApr]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_stop_checkNotAllowed (cdo tok strat : Address) (condition : Bool) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._checkNotAllowed condition) := by
  simp only [IdleCDOEpochVariant._checkNotAllowed]
  repeat' (with_reducible hoare_step)

theorem cdoFixedDeployFrm_stop_beforeStop (cdo tok strat : Address) (closing : Bool) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._beforeStopEpoch closing) := by
  simp only [IdleCDOEpochVariant._beforeStopEpoch]
  with_reducible hoare_step

theorem cdoFixedDeployFrm_stop_owner (cdo tok strat : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) IdleCDOEpochVariant.owner := by
  simp only [IdleCDOEpochVariant.owner]
  repeat' (with_reducible hoare_step)

theorem cdoFixedDeployFrm_stop_unpause (cdo tok strat : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) IdleCDOEpochVariant._unpause := by
  simp -zeta -zetaHave only [IdleCDOEpochVariant._unpause, IdleCDOEpochVariant._msgSender]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals first
    | exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)
    | exact cdoFixedDeployFrm_withEvent _ _ _

syntax "deploy_stop_call " ident " => " tactic : tactic
elab_rules : tactic
  | `(tactic| deploy_stop_call $fn:ident => $step:tactic) => do
    let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo fn
    let target := (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)).consumeMData
    unless target.getAppArgs.size == 3 && target.getAppArgs[2]!.consumeMData.getAppFn.isConstOf name do
      throwError "different stop call"
    Lean.Elab.Tactic.evalTactic step

elab "deploy_structural" : tactic => do
  let target := (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)).consumeMData
  unless target.getAppFn.isConstOf ``Hoare && target.getAppArgs.size == 3 do
    throwError "not structural Hoare goal"
  let body := target.getAppArgs[2]!.consumeMData
  if body.getAppFn.isConstOf ``Bind.bind then
    let args := body.getAppArgs
    let lhs := args[4]!.consumeMData
    let frame := target.getAppArgs[0]!
    let goal ← Lean.Elab.Tactic.getMainGoal
    if lhs.getAppFn.isConstOf ``getStorageAddr then
      let proof := Lean.mkAppN (Lean.mkConst ``Hoare.bindAddr) #[frame, args[3]!, lhs.getAppArgs[0]!, args[5]!]
      let gs ← goal.apply proof
      let (_, g1) ← gs[0]!.intro1P
      let (_, g2) ← g1.intro1P
      Lean.Elab.Tactic.replaceMainGoal [g2]
    else if lhs.isConstOf ``contractAddress || lhs.isConstOf ``msgSender then
      let nm := if lhs.isConstOf ``contractAddress then ``Hoare.bindThis else ``Hoare.bindSender
      let proof := Lean.mkAppN (Lean.mkConst nm) #[frame, args[3]!, args[5]!]
      let gs ← goal.apply proof
      let (_, g1) ← gs[0]!.intro1P
      let (_, g2) ← g1.intro1P
      Lean.Elab.Tactic.replaceMainGoal [g2]
    else
      let proof := Lean.mkAppN (Lean.mkConst ``Hoare.bind') #[frame, args[2]!, args[3]!, args[4]!, args[5]!]
      let gs ← goal.apply proof
      let (_, continued) ← gs[1]!.intro1P
      Lean.Elab.Tactic.replaceMainGoal [gs[0]!, continued]
  else if body.getAppFn.isConstOf ``ite then
    Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible refine Hoare.ite' ?_ ?_))
  else if body.getAppFn.isConstOf ``Pure.pure then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact Hoare.pure' _))
  else if body.getAppFn.isConstOf ``getStorage then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact Hoare.getStorage' _))
  else if body.getAppFn.isConstOf ``getStorageAddr then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact Hoare.getStorageAddr' _))
  else if body.isConstOf ``blockTimestamp then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact Hoare.blockTimestamp'))
  else if body.getAppFn.isConstOf ``Verity.Stdlib.Math.AddPanic.addPanic then
    Lean.Elab.Tactic.evalTactic (← `(tactic| first | exact Hoare.addU' _ _ | exact Hoare.addI' _ _))
  else if body.getAppFn.isConstOf ``Verity.Stdlib.Math.SubPanic.subPanic then
    Lean.Elab.Tactic.evalTactic (← `(tactic| first | exact Hoare.subU' _ _ | exact Hoare.subI' _ _))
  else if body.getAppFn.isConstOf ``Verity.Stdlib.Math.MulPanic.mulPanic then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact Hoare.mulU' _ _))
  else if body.getAppFn.isConstOf ``Verity.Stdlib.Math.DivPanic.divPanic then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact Hoare.divU' _ _))
  else if body.getAppFn.isConstOf ``setStorage then
    Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible refine Hoare.setStorage' _ _ ?_))
  else if body.getAppFn.isConstOf ``Contract.hopCallView then
    Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible refine Hoare.hopCallView' _ _ ?_))
  else if body.getAppFn.isConstOf ``Contracts.emit then
    Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible refine Hoare.emit' _ _ ?_ ?_))
  else
    Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible hoare_step))

elab "deploy_beta" : tactic => do
  let target := (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)).consumeMData
  unless target.getAppFn.isConstOf ``Hoare && target.getAppArgs.size == 3 do throwError "not Hoare"
  let body := target.getAppArgs[2]!
  let mut next := body.consumeMData.headBeta.consumeMData
  if next.isApp then
    if let .letE n ty v rest nondep := next.getAppFn.consumeMData then
      next := .letE n ty v (Lean.mkAppN rest (next.getAppArgs.map (fun a => a.liftLooseBVars 0 1))) nondep
  if body == next then throwError "not a head beta step"
  let goal ← Lean.Elab.Tactic.getMainGoal
  Lean.Elab.Tactic.replaceMainGoal [← goal.change (Lean.mkAppN target.getAppFn (target.getAppArgs.set! 2 next))]

elab "deploy_stop_join" : tactic => do
  let target := (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)).consumeMData
  unless target.getAppArgs.size == 3 do throwError "not a join"
  let body := target.getAppArgs[2]!.consumeMData
  let .letE n valueType value rest _ := body | throwError "not a let"
  let rec arity : Lean.Expr → Nat
    | .lam _ _ b _ => 1 + arity b
    | _ => 0
  let count := arity value
  if !n.toString.startsWith "__do_jp" then
    let next := rest.instantiate1 value
    let args := target.getAppArgs.set! 2 next
    let goal ← Lean.Elab.Tactic.getMainGoal
    Lean.Elab.Tactic.replaceMainGoal [← goal.change (Lean.mkAppN target.getAppFn args)]
  else
    unless count >= 1 && count <= 4 do throwError "unsupported join arity"
    let goal ← Lean.Elab.Tactic.getMainGoal
    let defined ← goal.define `deploymentJoin valueType value
    let (fn, introduced) ← defined.intro1P
    let nextBody := rest.instantiate1 (.fvar fn)
    let nextTarget := Lean.mkAppN target.getAppFn (target.getAppArgs.set! 2 nextBody)
    let changed ← introduced.withContext (introduced.change nextTarget)
    Lean.Elab.Tactic.replaceMainGoal [changed]
    let ident := Lean.mkIdent `deploymentJoin
    if count == 1 then
      Lean.Elab.Tactic.evalTactic (← `(tactic| (refine Hoare.jp1 (j := $ident:ident) ?_ ?_; (on_goal 2 => (intro hjp; clear_value $ident:ident)); (on_goal 1 => (intro _; dsimp -zeta -zetaHave only [$ident:ident])))))
    else if count == 2 then
      Lean.Elab.Tactic.evalTactic (← `(tactic| (refine Hoare.jp2 (j := $ident:ident) ?_ ?_; (on_goal 2 => (intro hjp; clear_value $ident:ident)); (on_goal 1 => (intro _ _; dsimp -zeta -zetaHave only [$ident:ident])))))
    else if count == 3 then
      Lean.Elab.Tactic.evalTactic (← `(tactic| (refine Hoare.jp3 (j := $ident:ident) ?_ ?_; (on_goal 2 => (intro hjp; clear_value $ident:ident)); (on_goal 1 => (intro _ _ _; dsimp -zeta -zetaHave only [$ident:ident])))))
    else
      Lean.Elab.Tactic.evalTactic (← `(tactic| (refine Hoare.jp4 (j := $ident:ident) ?_ ?_; (on_goal 2 => (intro hjp; clear_value $ident:ident)); (on_goal 1 => (intro _ _ _ _; dsimp -zeta -zetaHave only [$ident:ident])))))

elab "deploy_pb" : tactic => do
  let target := (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)).consumeMData
  unless target.getAppArgs.size == 3 do throwError "not Hoare"
  let body := target.getAppArgs[2]!.consumeMData
  unless body.getAppArgs.any (fun a => a.getAppFn.isConstOf ``getStorage &&
      a.getAppArgs.any (fun b => b.isConstOf ``IdleCDOEpochVariant.isProgrammableBorrower)) do
    throwError "not programmable read bind"
  Lean.Elab.Tactic.evalTactic (← `(tactic| (apply cdoFixedDeployFrm_bindProgrammableZero; simp -zeta -zetaHave only [show ((0 : Uint256) != 0) = false from by decide +kernel, Bool.false_eq_true, if_false, Bool.and_false])))

theorem cdoFixedDeployFrm_stopEpoch_internal (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (apr interest loss : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._stopEpoch ctx apr interest loss) := by
  simp -zeta -zetaHave only [IdleCDOEpochVariant._stopEpoch]
  repeat' (first
    | (deploy_stop_call IdleCDOEpochVariant._pendingInstant => exact cdoFixedDeployFrm_stop_pendingInstant _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._pendingWithdrawals => exact cdoFixedDeployFrm_stop_pendingWithdrawals _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._strategyPendingWithdraws => exact cdoFixedDeployFrm_strategyPendingWithdraws _ _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._strategyMaxApr => exact cdoFixedDeployFrm_stop_maxApr _ _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._strategyUnscaledApr => exact cdoFixedDeployFrm_stop_unscaledApr _ _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._checkNotAllowed => exact cdoFixedDeployFrm_stop_checkNotAllowed _ _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._beforeStopEpoch => exact cdoFixedDeployFrm_stop_beforeStop _ _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant.owner => exact cdoFixedDeployFrm_stop_owner _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._unpause => exact cdoFixedDeployFrm_stop_unpause _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._checkOnlyOwnerOrManager => exact cdoFixedDeployFrm_authorize _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._checkProgrammableBorrowerMode => exact cdoFixedDeployFrm_mode _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._resolveStopEpochInterest => exact cdoFixedDeployFrm_resolveStopEpochInterest _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._skimDonatedAssets => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._accrueManagementFee => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_accrueManagementFee _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant.getContractValue => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_getContractValue _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._contractTokenBalance => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_contractTokenBalance _ _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._calcInterestWithApr => exact cdoFixedDeployFrm_calcInterestWithApr _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved => (apply cdoFixedDeployFrm_strategyPrepareStopEpochWithApr0Resolved_read; assumption))
    | (deploy_stop_call IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds => exact cdoFixedDeployFrm_previewLoss _ _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._strategyCollectWithdrawFunds => (apply cdoFixedDeployFrm_strategyCollectWithdrawFunds_read; assumption))
    | (deploy_stop_call IdleCDOEpochVariant._mintStrategyTokens => exact cdoFixedDeployFrm_mintStrategyTokens _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._strategyMintStrategyTokens => (apply cdoFixedDeployFrm_strategyMint_readSlot; assumption))
    | (deploy_stop_call IdleCDOEpochVariant._strategyDeposit => (apply cdoFixedDeployFrm_strategyDeposit_readSlot; assumption))
    | (deploy_stop_call IdleCDOEpochVariant._burnStrategyTokens => exact cdoFixedDeployFrm_burnStrategyTokens _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._strategyBurnStrategyTokens => (apply cdoFixedDeployFrm_strategyBurnStrategyTokens_read; assumption))
    | (deploy_stop_call IdleCDOEpochVariant._handleBorrowerDefault => exact cdoFixedDeployFrm_handleBorrowerDefault _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant.getFundsFromBorrower => exact cdoFixedDeployFrm_getFundsFromBorrower _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._transferFeeUnderlyings => exact cdoFixedDeployFrm_transferFeeUnderlyings _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._transferUnderlyings => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._feeReceiverAmount => exact cdoFixedDeployFrm_feeReceiverAmount _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._mintSharesAtCurrPrice => (apply cdoFixedDeployFrm_mintSharesAtCurrPrice_readAA; assumption))
    | (deploy_stop_call IdleCDOEpochVariant._getAARatio => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_getAARatio_instant _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._updateSplitRatio => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateSplitRatio _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._updateAccounting => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateAccounting _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._forceUpdateAccounting => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_forceUpdateAccounting _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._setScaledApr => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_setScaledApr _ _ _ _))
    | (deploy_stop_call Contract.selfCall => apply cdoFixedDeployFrm_selfCall)
    | (deploy_stop_call Contract.tryWith => with_reducible refine Hoare.tryWith' ?_ (fun _ => ?_) (fun _ => ?_))
    | deploy_pb
    | deploy_assumption | deploy_beta | deploy_stop_join | deploy_structural)
  all_goals first
    | exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)
    | exact cdoFixedDeployFrm_viewRet _ _ _
    | exact cdoFixedDeployFrm_withEvent _ _ _
    | exact cdoFixedDeployFrm_withCallsRd _ _ _
    | (repeat' (first
        | exact fun _ h => absurd h List.not_mem_nil
        | refine List.forall_mem_cons.mpr ⟨Hoare.toWord_word_pure _, ?_⟩))


theorem cdoFixedDeployFrm_setEpochParams (cdo tok strat : Address) (duration buffer : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.setEpochParams duration buffer) := by
  simp -zeta -zetaHave only [IdleCDOEpochVariant.setEpochParams, IdleCDOEpochVariant._checkNotAllowed]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._checkOnlyOwnerOrManager => exact cdoFixedDeployFrm_authorize _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)

theorem cdoFixedDeployFrm_stopEpoch (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (apr interest : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.stopEpoch ctx apr interest) := by
  simpa only [IdleCDOEpochVariant.stopEpoch] using cdoFixedDeployFrm_stopEpoch_internal cdo tok strat ctx apr interest 0

theorem cdoFixedDeployFrm_stopEpochWithDuration (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (apr interest duration loss : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss) := by
  simp -zeta -zetaHave only [IdleCDOEpochVariant.stopEpochWithDuration, IdleCDOEpochVariant._afterStopEpochWithDuration]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._stopEpoch => exact cdoFixedDeployFrm_stopEpoch_internal _ _ _ _ _ _ _)
    | (deploy_call IdleCDOEpochVariant.setEpochParams => exact cdoFixedDeployFrm_setEpochParams _ _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._setScaledApr => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_setScaledApr _ _ _ _))
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdo_stopEpoch_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {apr interest : Uint256} {v : Unit}
    (hi : DeployState s) (h : IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success v t) : DeployState t := by
  exact (cdoFixedDeployFrm_stopEpoch s.thisAddress (tokenOf s) (strategyOf s) ctx apr interest
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1

theorem cdo_stopEpochWithDuration_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {apr interest duration loss : Uint256} {v : Unit}
    (hi : DeployState s) (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success v t) : DeployState t := by
  exact (cdoFixedDeployFrm_stopEpochWithDuration s.thisAddress (tokenOf s) (strategyOf s) ctx apr interest duration loss
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1


/-- Historical impossibility for CandidateInvDBeforeRepair, without a reachability or source-exploit claim. -/
theorem invDBeforeRepair_strategyInstant_preservation_impossible :
    ¬ (∀ (s t : ContractState) (ctx : Contracts.ExecutableCallContext)
        (amount : Uint256) (user : Address) (v : Unit),
      CandidateInvDBeforeRepair s →
      IdleCreditVault.requestInstantWithdraw ctx amount user
        (s.enterHop s.thisAddress (strategyOf s)) = .success v t →
      CandidateInvDBeforeRepair (s.exitHop t s.thisAddress (strategyOf s))) := by
  intro hall
  obtain ⟨s, t, v, hi, h, _, hn⟩ := strategy_requestInstantWithdraw_can_break_CandidateInvDBeforeRepair
  exact hn (hall s t Steps.Witness.ctx 1000000000 Steps.Witness.cdo v hi h)


/-- Source call-graph premise for the external CDO request entry (A-CDO-SELF-1).
In the executable model msgSender reads ContractState.sender. -/
def CdoDoesNotRequestItself (s : ContractState) : Prop := s.sender ≠ s.thisAddress

/-- Receipt basis in the active strategy coordinate, with the CDO explicit. -/
def ActiveCdoNoReceipts (s : ContractState) (cdo : Address) : Prop :=
  (s.storageWords (.map 209 cdo)).val +
  (s.storageWords (.map 210 cdo)).val +
  (s.storageWords (.map 227 cdo)).val +
  (s.storageWords (.mapChain 219 [cdo.toNat] 0)).val +
  (s.storageWords (.mapChain 219 [cdo.toNat] 2)).val = 0

/-- The instant-request summary frames all CDO receipt kinds when its user
is distinct from the CDO. No restriction on other users' receipts is added. -/
theorem strategy_requestInstantWithdraw_preserves_ActiveCdoNoReceipts
    {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {user cdo : Address} {v : Unit}
    (hi : ActiveCdoNoReceipts s cdo) (hne : user ≠ cdo)
    (h : IdleCreditVault.requestInstantWithdraw ctx amount user s = .success v t) :
    ActiveCdoNoReceipts t cdo := by
  have hf := Steps.requestInstantWithdraw_frame ctx amount user (run_success_iff.mpr h)
  unfold ActiveCdoNoReceipts at *
  have h209 := hf (.map 209 cdo) (by simp [Steps.InstantRequestWrites])
  have h210 := hf (.map 210 cdo) (by simp [Steps.InstantRequestWrites, hne.symm])
  have h227 := hf (.map 227 cdo) (by simp [Steps.InstantRequestWrites])
  have h0 := hf (.mapChain 219 [cdo.toNat] 0) (by simp [Steps.InstantRequestWrites])
  have h2 := hf (.mapChain 219 [cdo.toNat] 2) (by simp [Steps.InstantRequestWrites])
  rw [h209, h210, h227, h0, h2]
  exact hi

/-- The normal/APR0/finalized request summary frames all CDO receipt kinds
under the same recipient separation premise. -/
theorem strategy_requestWithdraw_preserves_ActiveCdoNoReceipts
    {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount principal : Uint256} {user cdo strat tok : Address} {v : Unit}
    (href : Steps.RefinesPareto ctx cdo strat tok)
    (hcaller : s.sender = cdo) (hstrategy : s.thisAddress ≠ cdo)
    (hi : ActiveCdoNoReceipts s cdo) (hne : user ≠ cdo)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal s = .success v t) :
    ActiveCdoNoReceipts t cdo := by
  have hf := Steps.strategy_requestWithdraw_frame href amount user principal hcaller hstrategy
    (run_success_iff.mpr h)
  have hn : cdo.toNat ≠ user.toNat := Steps.natne hne.symm
  unfold ActiveCdoNoReceipts at *
  have h209 := hf (.map 209 cdo) (by simp [Steps.StrategyRequestWrites, hne.symm])
  have h210 := hf (.map 210 cdo) (by simp [Steps.StrategyRequestWrites])
  have h227 := hf (.map 227 cdo) (by simp [Steps.StrategyRequestWrites, hne.symm])
  have h0 := hf (.mapChain 219 [cdo.toNat] 0) (by simp [Steps.StrategyRequestWrites, hn])
  have h2 := hf (.mapChain 219 [cdo.toNat] 2) (by simp [Steps.StrategyRequestWrites, hn])
  rw [h209, h210, h227, h0, h2]
  exact hi

namespace RequestNonvacuity
open Steps.Witness

def user : Address := Core.Address.ofNat 8

def instantRun := (IdleCreditVault.requestInstantWithdraw ctx 1000000000 user).run
  (CE4Deployed.before.enterHop CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before))

/-- A nonzero request with a genuine external recipient on an CandidateInvD state. -/
theorem instant_succeeds : okB instantRun = true := by decide +kernel

theorem instant_nonvacuous : ∃ s t v, CandidateInvD s ∧ user ≠ s.thisAddress ∧
    IdleCreditVault.requestInstantWithdraw ctx 1000000000 user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB instant_succeeds
  exact ⟨CE4Deployed.before, t, v, CE4Deployed.before_CandidateInvD, by decide +kernel,
    run_success_iff.mp h⟩
end RequestNonvacuity

namespace CdoRequestNonvacuity
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def before : ContractState :=
  Links.writeKey CE4Deployed.before (.scoped aa.toNat (.map 0 user)) 1000000000000000000

theorem underlying_words (k : StorageKey) :
    before.storageWords (.scoped tok.toNat k) = CE4Deployed.before.storageWords (.scoped tok.toNat k) := by
  have ha : aa.toNat = 1 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  simp [before, Links.writeKey, ContractState.withStorageWords, ha, ht]

theorem strategy_words (k : StorageKey) :
    before.storageWords (.scoped strat.toNat k) = CE4Deployed.before.storageWords (.scoped strat.toNat k) := by
  have ha : aa.toNat = 1 := by decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  simp [before, Links.writeKey, ContractState.withStorageWords, ha, hs]

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := by decide +kernel
  simpa only [ReceiptWordsZero, hn, ho, strategy_words] using CE4Deployed.before_receipts_zero

theorem before_deployState : DeployState before := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tok := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot tok.toNat 2) =
          CE4Deployed.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
      simpa only [Tokens.ERC20._balances, Tokens.ERC20._totalSupply, underlying_words, hSupply]
        using CE4Deployed.underlying_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
  · have hn : strategyOf before = strat := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot strat.toNat 103) =
          CE4Deployed.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
      simpa only [ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply, strategy_words, hSupply]
        using CE4Deployed.strategy_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel

def result := (IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa).run before

theorem succeeds : okB result = true := by decide +kernel

theorem nonvacuous : ∃ s t v, CandidateInvD s ∧ CdoDoesNotRequestItself s ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB succeeds
  exact ⟨before, t, v, before_CandidateInvD, by unfold CdoDoesNotRequestItself; decide +kernel,
    run_success_iff.mp h⟩
end CdoRequestNonvacuity

namespace RequestNonvacuity
open Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def normalRun := (IdleCreditVault.requestWithdraw ctx 1000000 user 1000000).run
  (CE4Deployed.before.enterHop CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before))

theorem normal_succeeds : okB normalRun = true := by decide +kernel

theorem normal_nonvacuous : ∃ s t v, CandidateInvD s ∧ user ≠ s.thisAddress ∧
    IdleCreditVault.requestWithdraw ctx 1000000 user 1000000
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB normal_succeeds
  exact ⟨CE4Deployed.before, t, v, CE4Deployed.before_CandidateInvD, by decide +kernel,
    run_success_iff.mp h⟩
end RequestNonvacuity

namespace SendReserveCE
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := Links.writeKey CE4Deployed.before (.scoped tok.toNat (.map 0 user)) 0
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 100000000
  s.writeContractSlot strat.toNat 222 100000000

def result := (IdleCreditVault.sendInterestAndDeposits ctx 100000000).run
  (before.enterHop cdo strat)
def activeAfter := match result with
  | .success _ t => t
  | .revert _ t => t
def after := before.exitHop activeAfter cdo strat

abbrev stratIndex : Fin (2 ^ 160) := ⟨3, by decide +kernel⟩
theorem address_strat_index (u : Fin (2 ^ 160)) :
    Core.Address.ofNat u.val = strat ↔ u = stratIndex := by
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg Core.Address.toNat h
    change u.val % (2 ^ 160) = 3 at hv
    rw [Nat.mod_eq_of_lt u.isLt] at hv
    exact hv
  · intro h; subst u; decide +kernel

theorem underlying_consistent : TokenConsistency before tok 0 2 := by
  apply tokenConsistency_of_single_balance stratIndex 100000000
  · intro u
    have hi := address_strat_index u
    have hu := RequestResetCE.address_index u
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hbb : bb.toNat = 2 := by decide +kernel
    have hv : (100000000 : Uint256).val = 100000000 := by decide +kernel
    simp [before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, hs, ht, hc, ha, hbb, hi, hu, hv]
    split_ifs <;> simp_all
  · decide +kernel

theorem strategy_words (k : StorageKey) :
    before.storageWords (.scoped strat.toNat k) = CE4Deployed.before.storageWords (.scoped strat.toNat k) := by
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  simp [before, Links.writeKey, ContractState.writeContractSlot, ContractState.withStorageWords, hs, ht]

theorem strategy_consistent : TokenConsistency before strat 101 103 := by
  constructor
  · have hSupply : before.storageWords (.contractSlot strat.toNat 103) =
        CE4Deployed.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
    simpa only [ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply, strategy_words, hSupply] using CE4Deployed.strategy_consistent.balances_le_supply
  · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := by decide +kernel
  simpa only [ReceiptWordsZero, hn, ho, strategy_words] using CE4Deployed.before_receipts_zero

theorem before_deployState : DeployState before := by
  refine ⟨?_, underlying_consistent, strategy_consistent, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel

theorem succeeds : okB result = true := by decide +kernel

theorem reserve_fails : ¬ ReserveBound after := by
  unfold ReserveBound
  decide +kernel

theorem actual_success : ∃ v, IdleCreditVault.sendInterestAndDeposits ctx 100000000
    (before.enterHop before.thisAddress (strategyOf before)) = .success v activeAfter := by
  obtain ⟨v, t, h⟩ := ok_of_okB succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  refine ⟨v, ?_⟩
  rw [hc, hs]
  have ha : activeAfter = t := by simp [activeAfter, h]
  rw [ha]
  exact run_success_iff.mp h

theorem after_deployState : DeployState after := by
  obtain ⟨v, h⟩ := actual_success
  have ht := strategy_sendInterestAndDeposits_preserves_DeployState before_deployState h
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  simpa only [after, hc, hs] using ht

theorem internal_boundary_accounting_fact : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.sendInterestAndDeposits ctx 100000000
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) ∧
    ¬ CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v, h⟩ := actual_success
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  refine ⟨before, activeAfter, v, before_CandidateInvD, h, ?_, ?_⟩
  · simpa only [after, hc, hs] using after_deployState
  · intro hi
    apply reserve_fails
    simpa only [after, hc, hs] using hi.2.reserve

end SendReserveCE

namespace ReserveDefaultCE
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def result := (IdleCreditVault.reserveDefaultRecovery 1).run
  (CE4Deployed.before.enterHop cdo strat)
def activeAfter := match result with
  | .success _ t => t
  | .revert _ t => t
def after := CE4Deployed.before.exitHop activeAfter cdo strat

theorem succeeds : okB result = true := by decide +kernel

theorem actual_success : ∃ v, IdleCreditVault.reserveDefaultRecovery 1
    (CE4Deployed.before.enterHop CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before)) =
      .success v activeAfter := by
  obtain ⟨v, t, h⟩ := ok_of_okB succeeds
  have hc : CE4Deployed.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf CE4Deployed.before = strat := by decide +kernel
  refine ⟨v, ?_⟩
  rw [hc, hs]
  have ha : activeAfter = t := by simp [activeAfter, h]
  rw [ha]
  exact run_success_iff.mp h

theorem reserve_fails : ¬ ReserveBound after := by
  unfold ReserveBound
  decide +kernel

theorem after_deployState : DeployState after := by
  obtain ⟨v, h⟩ := actual_success
  have ht := strategy_reserveDefaultRecovery_preserves_DeployState CE4Deployed.before_deployState h
  have hc : CE4Deployed.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf CE4Deployed.before = strat := by decide +kernel
  simpa only [after, hc, hs] using ht

theorem internal_boundary_accounting_fact : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.reserveDefaultRecovery 1
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) ∧
    ¬ CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v, h⟩ := actual_success
  have hc : CE4Deployed.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf CE4Deployed.before = strat := by decide +kernel
  refine ⟨CE4Deployed.before, activeAfter, v, CE4Deployed.before_CandidateInvD, h, ?_, ?_⟩
  · simpa only [after, hc, hs] using after_deployState
  · intro hi
    apply reserve_fails
    simpa only [after, hc, hs] using hi.2.reserve
end ReserveDefaultCE

/-- Observations protected by a strategy mint/burn to the CDO. Token
consistency is proved separately from the generated successful body. -/
structure CdoShareFrame (s t : ContractState) : Prop where
  addr : Steps.AddrKeep s t
  scalar : ∀ n, t.readSlot n = s.readSlot n
  slots : ∀ c n, c ≠ s.thisAddress.toNat → n ≠ 103 →
    t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)
  maps : ∀ c k, c ≠ s.thisAddress.toNat → k.isPlainNonSlot = true →
    k ≠ .map 101 s.thisAddress →
    t.storageWords (.scoped c k) = s.storageWords (.scoped c k)

theorem invD_of_cdoShareFrame {s t : ContractState} (hi : CandidateInvD s)
    (hd : DeployState t) (hf : CdoShareFrame s t) : CandidateInvD t := by
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  have haa : aaOf t = aaOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
  have hns := Steps.natne hi.1.deployment.cdo.ne_strat.symm
  have hnu := Steps.natne hi.1.deployment.cdo.ne_tok.symm
  have hsupply (tr : Address) (hne : s.thisAddress ≠ tr) :
      Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    simp only [Price1Proof.supplyOf, hf.addr.this_eq, if_neg hne]
    exact hf.slots tr.toNat 2 (Steps.natne hne.symm) (by decide +kernel)
  have hm (n : Nat) (u : Address) (hn : n ≠ 101) :
      t.storageWords (.scoped (strategyOf s).toNat (.map n u)) =
      s.storageWords (.scoped (strategyOf s).toNat (.map n u)) :=
    hf.maps _ _ hns rfl (by simp [hn])
  have hc (n : Nat) (ks : List Nat) (o : Nat) :
      t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
    hf.maps _ _ hns rfl (by simp)
  have hu (n : Nat) (e : Uint256) :
      t.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) :=
    hf.maps _ _ hns rfl (by simp)
  have hp (n : Nat) (hn : n ≠ 103) :
      t.storageWords (.contractSlot (strategyOf s).toNat n) =
      s.storageWords (.contractSlot (strategyOf s).toNat n) := hf.slots _ _ hns hn
  have hr (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
    unfold receiptShareBasis
    rw [hst, hm 209 u (by decide +kernel), hm 210 u (by decide +kernel),
      hm 227 u (by decide +kernel), hc 219 [u.toNat] 0, hc 219 [u.toNat] 2]
  refine ⟨hd, ⟨?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold EmptyOrCheckpoint Checkpoint
      rw [haa, hsupply _ hi.1.deployment.cdo.ne_aa, hf.scalar, hf.scalar]
      exact hi.2.aa
    · unfold EmptyOrCheckpoint Checkpoint
      rw [hbb, hsupply _ hi.1.deployment.cdo.ne_bb, hf.scalar, hf.scalar]
      exact hi.2.bb
    · unfold FeeBound
      rw [hf.scalar]
      exact hi.2.fee
    · unfold OpenAPR0Accounting openAPR0Principal
      simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber]
      rw [hst, hp 218 (by decide +kernel)]
      simp_rw [hc, hp 216 (by decide +kernel)]
      exact hi.2.apr0
    · intro u
      rw [hr]
      by_cases he : u = s.thisAddress
      · subst u
        rw [hi.2.cdo_no_receipts]
        exact Nat.zero_le _
      · rw [hst, hf.maps _ _ hns rfl (by simp [he])]
        exact hi.2.no_orphans u
    · intro e
      unfold instantEpochBucket instantReceipt
      rw [hst, hu]
      simp_rw [hc]
      exact hi.2.instant_epochs e
    · unfold ReserveBound
      simp only [IdleCreditVault.defaultRecoveryReserve, Tokens.ERC20._balances]
      rw [hst, htok, hp 222 (by decide +kernel), hf.maps _ _ hnu rfl (by simp)]
      exact hi.2.reserve
  · unfold CdoNoReceipts
    rw [hf.addr.this_eq, hr]
    exact hi.2.cdo_no_receipts

/-- Transport a strategy body frame to the CDO coordinate. Only the
strategy's supply and the CDO's own strategy shares may change. -/
theorem cdoShareFrame_of_strategyFrame {s t : ContractState}
    (hne : s.thisAddress.toNat ≠ (strategyOf s).toNat)
    (ha : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t)
    (hw : ∀ k, k ≠ .slot 103 → k ≠ .map 101 s.thisAddress →
      t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k) :
    CdoShareFrame s (s.exitHop t s.thisAddress (strategyOf s)) := by
  have ho : ClaimCore.OwnWorld (s.enterHop s.thisAddress (strategyOf s)) t :=
    ⟨fun c n => hw _ (by simp) (by simp), fun c k => hw _ (by simp) (by simp)⟩
  have hh := Steps.AddrKeep.hop (f := fun _ => t) hne ha
  refine ⟨⟨rfl, rfl, hh.keys⟩, ?_, ?_, ?_⟩
  · intro n
    exact ClaimCore.exitHop_slot s t _ _ hne ho n
  · intro c n hn h103
    by_cases hc : c = (strategyOf s).toNat
    · subst c
      rw [ClaimCore.exitHop_contractSlot_callee s t _ _ hne n,
        hw _ (by simp [h103]) (by simp), ClaimCore.enterHop_slot]
    · exact ClaimCore.exitHop_contractSlot_other s t _ _ hne ho c hn hc n
  · intro c k hn hk hmap
    by_cases hc : c = (strategyOf s).toNat
    · subst c
      have hslot : k ≠ .slot 103 := by intro he; subst k; contradiction
      rw [ClaimCore.exitHop_scoped_callee s t _ _ hne k hk,
        hw _ hslot hmap, ClaimCore.enterHop_plainNonSlot s _ _ k hk]
    · exact ClaimCore.exitHop_scoped_other s t _ _ hne ho c hn hc k


/-- Complete repaired CandidateInvD preservation by the generated strategy mint.
Only input CandidateInvD and actual successful execution are public hypotheses. -/
theorem mintStrategyTokens_preserves_CandidateInvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : CandidateInvD s)
    (h : IdleCreditVault.mintStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := mintStrategyTokens_preserves_DeployState hi.1 h
  have hj := (Steps.strategy_mintStrategyTokens_success h).2
  have hj' : Steps.Jrnl
      (Steps.strategyMint (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) t := hj
  have ha := (Steps.keep_strategyMint _ _ _).of_jrnl hj'
  apply invD_of_cdoShareFrame hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj'.sw]
  simp only [Steps.strategyMint, mapState_storageWords, ContractState.storageWords_writeMap]
  rw [if_neg (by simpa [ContractState.enterHop] using hm)]
  rw [ContractState.storageWords_writeSlot, if_neg (by simpa using hn)]

/-- Complete repaired CandidateInvD preservation by the generated strategy burn.
CdoNoReceipts protects backing when the CDO's shares decrease. -/
theorem burnStrategyTokens_preserves_CandidateInvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : CandidateInvD s)
    (h : IdleCreditVault.burnStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := burnStrategyTokens_preserves_DeployState hi.1 h
  have hj := (Steps.strategy_burnStrategyTokens_success h).2
  have ha' : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s))
      (Steps.strategyBurn (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) :=
    (Steps.AddrKeep.mapState _ _ _ _).trans (Steps.AddrKeep.writeSlot _ _ _)
  have ha := ha'.of_jrnl hj
  apply invD_of_cdoShareFrame hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj.sw]
  simp only [Steps.strategyBurn, ContractState.storageWords_writeSlot]
  rw [if_neg (by simpa using hn)]
  rw [mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa [ContractState.enterHop] using hm)]

namespace StrategyShareNonvacuity
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def mintRun := (IdleCreditVault.mintStrategyTokens 1).run
  (CE4Deployed.before.enterHop CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before))
def burnRun := (IdleCreditVault.burnStrategyTokens 1).run
  (CE4Deployed.before.enterHop CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before))

theorem mint_succeeds : okB mintRun = true := by decide +kernel
theorem burn_succeeds : okB burnRun = true := by decide +kernel

theorem mint_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.mintStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB mint_succeeds
  exact ⟨CE4Deployed.before, t, v, CE4Deployed.before_CandidateInvD, run_success_iff.mp h⟩

theorem burn_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.burnStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB burn_succeeds
  exact ⟨CE4Deployed.before, t, v, CE4Deployed.before_CandidateInvD, run_success_iff.mp h⟩
end StrategyShareNonvacuity


namespace DepositNonvacuity
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def before : ContractState :=
  CE4Deployed.before.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0

theorem underlying_words (k : StorageKey) :
    before.storageWords (.scoped tok.toNat k) = CE4Deployed.before.storageWords (.scoped tok.toNat k) := by
  have ha : aa.toNat = 1 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  simp [before, ContractState.writeSlot]

theorem strategy_words (k : StorageKey) :
    before.storageWords (.scoped strat.toNat k) = CE4Deployed.before.storageWords (.scoped strat.toNat k) := by
  have ha : aa.toNat = 1 := by decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  simp [before, ContractState.writeSlot]

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := by decide +kernel
  simpa only [ReceiptWordsZero, hn, ho, strategy_words] using CE4Deployed.before_receipts_zero

theorem before_deployState : DeployState before := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tok := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot tok.toNat 2) =
          CE4Deployed.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
      simpa only [Tokens.ERC20._balances, Tokens.ERC20._totalSupply, underlying_words, hSupply]
        using CE4Deployed.underlying_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
  · have hn : strategyOf before = strat := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot strat.toNat 103) =
          CE4Deployed.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
      simpa only [ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply, strategy_words, hSupply]
        using CE4Deployed.strategy_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel


def creditAARun := (IdleCDOCreditVault.depositAA ctx 1000000).run before

theorem creditAA_succeeds : okB creditAARun = true := by decide +kernel

theorem creditAA_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCDOCreditVault.depositAA ctx 1000000 s = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB creditAA_succeeds
  exact ⟨before, t, v, before_CandidateInvD, run_success_iff.mp h⟩

def creditBBRun := (IdleCDOCreditVault.depositBB ctx 1000000).run before

theorem creditBB_succeeds : okB creditBBRun = true := by decide +kernel

theorem creditBB_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCDOCreditVault.depositBB ctx 1000000 s = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB creditBB_succeeds
  exact ⟨before, t, v, before_CandidateInvD, run_success_iff.mp h⟩

def epochAARun := (IdleCDOEpochVariant.depositAA ctx 1000000).run before

theorem epochAA_succeeds : okB epochAARun = true := by decide +kernel

theorem epochAA_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCDOEpochVariant.depositAA ctx 1000000 s = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB epochAA_succeeds
  exact ⟨before, t, v, before_CandidateInvD, run_success_iff.mp h⟩

def epochBBRun := (IdleCDOEpochVariant.depositBB ctx 1000000).run before

theorem epochBB_succeeds : okB epochBBRun = true := by decide +kernel

theorem epochBB_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCDOEpochVariant.depositBB ctx 1000000 s = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB epochBB_succeeds
  exact ⟨before, t, v, before_CandidateInvD, run_success_iff.mp h⟩

end DepositNonvacuity

namespace FundedStopNonvacuity
open Steps Steps.StopWitness
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
abbrev borrowerAddr : Address := (10 : Address)
abbrev ctx := Links.paretoCtx cdoAddr stratAddr tokAddr

def before : ContractState :=
  let s := StopFundedWitness.fundedState.writeContractSlot tokAddr.toNat 2 1000
  let s := Links.writeScopedAddr s aaAddr Tokens.IdleCDOTranche.minter.slot cdoAddr
  let s := Links.writeScopedAddr s bbAddr Tokens.IdleCDOTranche.minter.slot cdoAddr
  let s := Links.writeKey s (.scoped tokAddr.toNat (.map2 1 cdoAddr stratAddr)) Tokens.ERC20.MAX_UINT256
  Links.writeKey s (.scoped stratAddr.toNat (.map2 102 cdoAddr stratAddr)) ERC20Upgradeable.MAX_UINT256


theorem underlying_consistent : TokenConsistency before tokAddr 0 2 := by
  apply tokenConsistency_of_single_balance (addressIndex borrowerAddr) 1000
  · intro u
    have hi := address_eq_index u borrowerAddr
    have hv : (1000 : Uint256).val = 1000 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, hi, hv, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · decide +kernel

theorem strategy_consistent : TokenConsistency before stratAddr 101 103 := by
  apply tokenConsistency_of_single_balance (addressIndex cdoAddr) 100
  · intro u
    have hi := address_eq_index u cdoAddr
    have hv : (100 : Uint256).val = 100 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, hi, hv, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · decide +kernel

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = stratAddr := by decide +kernel
  unfold ReceiptWordsZero
  rw [hn]
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · intro u e
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · intro e
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]

theorem before_deployState : DeployState before := by
  refine ⟨?_, underlying_consistent, strategy_consistent, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · left; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel

def entry := runStagePost stopNormalEntry before
def preparation := runStagePost (stopNormalPreparation ctx stratAddr) entry
def accrual := runStagePost (stopNormalAccrual ctx stratAddr 100 10) preparation
def pulled := runStagePost (stopNormalPull ctx 100 20) accrual
def settlement := runStagePost (stopCashSettlement ctx stratAddr 20 10 100) pulled
def net := runStagePost (stopCashNet 100 10 9) settlement
def finished := runStagePost (stopCashFinish ctx 7 stratAddr 100 0 19 81) net

theorem entry_check : runStageCheck stopNormalEntry stratAddr before = true := by decide +kernel
theorem preparation_check : runStageCheck (stopNormalPreparation ctx stratAddr)
    (⟨0, 100, 10, 20, false⟩ : StopPreparationPacket) entry = true := by decide +kernel
theorem accrual_check : runStageCheck (stopNormalAccrual ctx stratAddr 100 10) (20, 0) preparation = true := by decide +kernel
theorem pull_check : runStageCheck (stopNormalPull ctx 100 20) () accrual = true := by decide +kernel
theorem settlement_check : runStageCheck (stopCashSettlement ctx stratAddr 20 10 100) 9 pulled = true := by decide +kernel
theorem net_check : runStageCheck (stopCashNet 100 10 9) (19, 81) settlement = true := by decide +kernel
theorem finish_check : runStageCheck (stopCashFinish ctx 7 stratAddr 100 0 19 81) () net = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem internal_success : IdleCDOEpochVariant._stopEpoch ctx 7 0 0 before = .success () finished := by
  rw [stopEpoch_segments, stopS0_normal_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_normal_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 100, 10, 20, false⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_cash_factor]
  apply bindM_success.mpr
  refine ⟨(20, 0), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_pb0_of_pull accrual_pb0 (runStage_success pull_check)
  rw [stopS5_cash_settlement_factor]
  apply bindM_success.mpr
  refine ⟨9, settlement, runStage_success settlement_check, ?_⟩
  rw [stopS7_cash_factor]
  apply bindM_success.mpr
  exact ⟨(19, 81), net, runStage_success net_check, runStage_success finish_check⟩

theorem stop_success : IdleCDOEpochVariant.stopEpoch ctx 7 0 before = .success () finished := by
  simpa only [IdleCDOEpochVariant.stopEpoch] using internal_success
theorem stop_nonvacuous : ∃ s t, CandidateInvD s ∧
    IdleCDOEpochVariant.stopEpoch ctx 7 0 s = .success () t :=
  ⟨before, finished, before_CandidateInvD, stop_success⟩

/-- Empty tranche supplies are explicitly permitted by CandidateInvD. This witness
still has real token supply, nonzero active strategy shares and cash funding. -/
theorem nonzero_funding_inputs :
    (before.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val = 100 ∧
    (before.storageWords (.contractSlot stratAddr.toNat 211)).val = 20 ∧
    (before.storageWords (.scoped stratAddr.toNat (.map 101 cdoAddr))).val = 100 ∧
    (before.storageWords (.scoped tokAddr.toNat (.map 0 borrowerAddr))).val = 1000 := by decide +kernel

end FundedStopNonvacuity

namespace FinalizationNonvacuity
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def before : ContractState :=
  Links.writeKey ((CE4Deployed.before.writeAddrSlot IdleCDOEpochVariant._owner.slot user).writeSlot IdleCDOEpochVariant.defaulted.slot 1)
    (.scoped tok.toNat (.map2 1 user strat)) 1000000

theorem underlying_balances (u : Address) :
    before.storageWords (.scoped tok.toNat (.map 0 u)) = CE4Deployed.before.storageWords (.scoped tok.toNat (.map 0 u)) := by
  simp [before, Links.writeKey, ContractState.writeSlot, ContractState.writeAddrSlot]

theorem strategy_words (k : StorageKey) :
    before.storageWords (.scoped strat.toNat k) = CE4Deployed.before.storageWords (.scoped strat.toNat k) := by
  have ha : aa.toNat = 1 := by decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  simp [before, Links.writeKey, ContractState.writeSlot, ContractState.writeAddrSlot, hs, ht]

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := by decide +kernel
  simpa only [ReceiptWordsZero, hn, ho, strategy_words] using CE4Deployed.before_receipts_zero

theorem before_deployState : DeployState before := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tok := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot tok.toNat 2) =
          CE4Deployed.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
      simpa only [Tokens.ERC20._balances, Tokens.ERC20._totalSupply, underlying_balances, hSupply]
        using CE4Deployed.underlying_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
  · have hn : strategyOf before = strat := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot strat.toNat 103) =
          CE4Deployed.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
      simpa only [ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply, strategy_words, hSupply]
        using CE4Deployed.strategy_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel



def cdoRun := (IdleCDOEpochVariant.finalizeDefault ctx 1000000 user).run before
theorem cdo_succeeds : okB cdoRun = true := by decide +kernel
theorem cdo_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCDOEpochVariant.finalizeDefault ctx 1000000 user s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB cdo_succeeds
  exact ⟨before,t,v,before_CandidateInvD,run_success_iff.mp h⟩
def strategyRun := (IdleCreditVault.finalizeDefaultRecovery ctx 1000000 user).run (before.enterHop cdo strat)
theorem strategy_succeeds : okB strategyRun = true := by decide +kernel
theorem strategy_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.finalizeDefaultRecovery ctx 1000000 user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB strategy_succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  exact ⟨before,t,v,before_CandidateInvD,by simpa only [hc,hs] using run_success_iff.mp h⟩
end FinalizationNonvacuity

namespace AprPrepareCE
open Steps Steps.Witness
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
def before := (LegacyReset.before.writeContractSlot strat.toNat 231 1).writeContractSlot strat.toNat 217 0

theorem before_inv : CandidateInv' before := by
  have hs : strat.toNat = 3 := by decide +kernel
  have hn : strategyOf LegacyReset.before = strat := by decide +kernel
  have ha : aaOf LegacyReset.before = aa := by decide +kernel
  have hb : bbOf LegacyReset.before = bb := by decide +kernel
  have haa : aa.toNat = 1 := by decide +kernel
  have hbb : bb.toNat = 2 := by decide +kernel
  have hthis : LegacyReset.before.thisAddress = cdo := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ht : tokenOf LegacyReset.before = tok := by decide +kernel
  have htok : tok.toNat = 4 := by decide +kernel
  have old := LegacyReset.before_inv'
  constructor
  · constructor
    · simpa [before, EmptyOrCheckpoint, Checkpoint, Price1Proof.supplyOf, aaOf,
        ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot, ContractState.storage,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok,
        IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.lastNAVAA] using old.aa
    · simpa [before, EmptyOrCheckpoint, Checkpoint, Price1Proof.supplyOf, bbOf,
        ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot, ContractState.storage,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok,
        IdleCDOEpochVariant.priceBB, IdleCDOEpochVariant.lastNAVBB] using old.bb
    · simpa [before, FeeBound, ContractState.readSlot, ContractState.storage,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok] using old.fee
    · simpa [before, OpenAPR0Accounting, openAPR0Principal, strategyOf, ContractState.readAddrSlot, ContractState.storageAddr,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok,
        IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber] using old.apr0
    · simpa [before, NoOrphanReceipts, receiptShareBasis, strategyOf, ContractState.readAddrSlot, ContractState.storageAddr,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok] using old.no_orphans
    · simpa [before, instantEpochBucket, instantReceipt, strategyOf, ContractState.readAddrSlot, ContractState.storageAddr,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok] using old.instant_epochs
    · simpa [before, ReserveBound, strategyOf, tokenOf, ContractState.readAddrSlot, ContractState.storageAddr,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok,
        IdleCreditVault.defaultRecoveryReserve] using old.reserve
  · simpa [before, CdoNoReceipts, receiptShareBasis, strategyOf, ContractState.readAddrSlot, ContractState.storageAddr,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok] using old.cdo_no_receipts

theorem underlying_words (k : StorageKey) :
    before.storageWords (.scoped tok.toNat k) = LegacyReset.before.storageWords (.scoped tok.toNat k) := by
  have hs : strat.toNat = 3 := by decide +kernel
  simp [before, ContractState.writeContractSlot, hs]
theorem strategy_balances (u : Address) :
    before.storageWords (.scoped strat.toNat (.map 101 u)) = LegacyReset.before.storageWords (.scoped strat.toNat (.map 101 u)) := by
  have hs : strat.toNat = 3 := by decide +kernel
  simp [before, ContractState.writeContractSlot, hs]

theorem before_deploy : DeployState before := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have ht : tokenOf before = tok := by decide +kernel
    rw [ht]
    constructor
    · have hh : before.storageWords (.contractSlot tok.toNat 2) = LegacyReset.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
      simpa only [Tokens.ERC20._balances, Tokens.ERC20._totalSupply, underlying_words, hh] using LegacyReset.underlying_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
  · have ht : strategyOf before = strat := by decide +kernel
    rw [ht]
    constructor
    · have hh : before.storageWords (.contractSlot strat.toNat 103) = LegacyReset.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
      simpa only [ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply, strategy_balances, hh] using LegacyReset.strategy_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := ⟨before_deploy, before_inv⟩

def result := (IdleCreditVault.prepareStopEpochWithApr0 ctx 2).run (before.enterHop cdo strat)
def activeAfter := match result with | .success _ t => t | .revert _ t => t
def after := before.exitHop activeAfter cdo strat

theorem succeeds : okB result = true := by decide +kernel

theorem actual_success : ∃ v, IdleCreditVault.prepareStopEpochWithApr0 ctx 2
    (before.enterHop before.thisAddress (strategyOf before)) = .success v activeAfter := by
  obtain ⟨v,t,h⟩ := ok_of_okB succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  have ht : activeAfter = t := by simp [activeAfter, h]
  exact ⟨v,by simpa only [hc,hs,ht] using run_success_iff.mp h⟩

theorem after_not_apr0 : ¬ OpenAPR0Accounting after := by
  classical
  intro hh
  have ht : (after.storageWords (.contractSlot (strategyOf after).toNat IdleCreditVault.apr0TotalPrincipal.slot)).val = 0 := by decide +kernel
  have hu : openAPR0Principal after (Core.Address.ofNat RequestResetCE.requester.val) = 200 := by decide +kernel
  have hs : openAPR0Principal after (Core.Address.ofNat RequestResetCE.requester.val) ≤
      ∑ u : Fin (2 ^ 160), openAPR0Principal after (Core.Address.ofNat u.val) :=
    Finset.single_le_sum (s := Finset.univ) (f := fun u : Fin (2 ^ 160) => openAPR0Principal after (Core.Address.ofNat u.val)) (a := RequestResetCE.requester) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  unfold OpenAPR0Accounting at hh
  rw [← hh,ht,hu] at hs
  omega

theorem after_deploy : DeployState after := by
  obtain ⟨v,h⟩ := actual_success
  have ht := strategy_prepareStopEpochWithApr0_preserves_DeployState before_deploy h
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  simpa only [after,hc,hs] using ht

theorem internal_boundary_accounting_fact : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.prepareStopEpochWithApr0 ctx 2 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) ∧
    ¬ CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,h⟩ := actual_success
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  refine ⟨before,activeAfter,v,before_CandidateInvD,h,?_,?_⟩
  · simpa only [after,hc,hs] using after_deploy
  · intro hi
    apply after_not_apr0
    simpa only [after,hc,hs] using hi.2.apr0

end AprPrepareCE

namespace ClaimNonvacuity
open Steps Steps.Witness
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before (instant : Bool) : ContractState :=
  let s := CE4Deployed.before.writeSlot IdleCDOEpochVariant.epochEndDate.slot 0
  let s := s.writeSlot IdleCDOEpochVariant.allowInstantWithdraw.slot 1
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 user)) 0
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 100000000
  let s := Links.writeKey s (.scoped strat.toNat (.map 101 user)) 200
  let s := Links.writeKey s (.scoped strat.toNat (.map 101 cdo)) 999999800
  let s := Links.writeKey s (.scoped strat.toNat (.map (if instant then 210 else 209) user)) 200
  if instant then
    let s := Links.writeKey s (.scoped strat.toNat (.mapChain 228 [user.toNat, 0] 0)) 200
    Links.writeKey s (.scoped strat.toNat (.mapUint 229 0)) 200
  else s

theorem underlying_consistent (instant : Bool) : TokenConsistency (before instant) tok 0 2 := by
  apply tokenConsistency_of_single_balance SendReserveCE.stratIndex 100000000
  · intro u
    have hi := SendReserveCE.address_strat_index u
    have hu := RequestResetCE.address_index u
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hb : bb.toNat = 2 := by decide +kernel
    have hv : (100000000 : Uint256).val = 100000000 := by decide +kernel
    cases instant <;> simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
      Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,hs,ht,hc,ha,hb,hi,hu,hv]
    all_goals split_ifs <;> simp_all
  · cases instant <;> decide +kernel

theorem strategy_consistent (instant : Bool) : TokenConsistency (before instant) strat 101 103 := by
  apply tokenConsistency_of_two_balances CE4Deployed.cdoIndex RequestResetCE.requester 999999800 200
  · intro u
    have hfirst := CE4Deployed.address_cdo_index u
    have hsecond := RequestResetCE.address_index u
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hb : bb.toNat = 2 := by decide +kernel
    by_cases hf : u = CE4Deployed.cdoIndex
    · subst u; cases instant <;> decide +kernel
    · by_cases hu : u = RequestResetCE.requester
      · subst u; cases instant <;> decide +kernel
      · cases instant <;> simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
          Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
          ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
          Verity.defaultState,hfirst,hsecond,hf,hu,hs,ht,hc,ha,hb]
  · cases instant <;> decide +kernel

theorem before_deploy (instant : Bool) : DeployState (before instant) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases instant <;> constructor
    all_goals first | (constructor <;> decide +kernel) | decide +kernel
  · have ht : tokenOf (before instant) = tok := by cases instant <;> decide +kernel
    rw [ht]; exact underlying_consistent instant
  · have ht : strategyOf (before instant) = strat := by cases instant <;> decide +kernel
    rw [ht]; exact strategy_consistent instant
  · unfold RecoveryInitialized; cases instant <;> decide +kernel
  · cases instant <;> constructor <;> decide +kernel

theorem open_principal_zero (instant : Bool) (u : Address) : openAPR0Principal (before instant) u = 0 := by
  have hn : strategyOf (before instant) = strat := by cases instant <;> decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  unfold openAPR0Principal
  rw [hn]
  cases instant <;> simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
    ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
    Verity.defaultState,hs,ht,hc,ha,hb]

theorem no_orphans (instant : Bool) : NoOrphanReceipts (before instant) := by
  intro u
  have hn : strategyOf (before instant) = strat := by cases instant <;> decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  unfold receiptShareBasis
  rw [hn]
  by_cases he : u = user
  · subst u; cases instant <;> decide +kernel
  · cases instant <;> simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
      Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,ERC20Upgradeable._balances,hs,ht,hc,ha,hb,he]

theorem instant_receipt (instant : Bool) (u : Fin (2 ^ 160)) (e : Uint256) :
    (instantReceipt (before instant) (Core.Address.ofNat u.val) e).val =
      if instant = true ∧ e = 0 ∧ u = RequestResetCE.requester then 200 else 0 := by
  have hn : strategyOf (before instant) = strat := by cases instant <;> decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  have hu : user.toNat = 9 := by decide +kernel
  have he : e.val = 0 ↔ e = 0 := ⟨fun h => Core.Uint256.ext h, fun h => congrArg Core.Uint256.val h⟩
  have hi := RequestResetCE.address_index u
  have hidx : u.val % Core.Address.modulus = 9 ↔ u = RequestResetCE.requester := by
    change (Core.Address.ofNat u.val).toNat = user.toNat ↔ _
    exact ⟨fun h => hi.mp (Core.Address.toNat_injective _ _ h), fun h => congrArg Core.Address.toNat (hi.mpr h)⟩
  have hv : (200 : Uint256).val = 200 := by decide +kernel
  unfold instantReceipt
  rw [hn]
  cases instant <;> simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
    ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
    Verity.defaultState,hs,ht,hc,ha,hb,hu,he,hi,hidx,hv,Core.Address.toNat_ofNat, and_comm]

theorem instant_epochs (instant : Bool) (e : Uint256) :
    ((before instant).storageWords (.scoped (strategyOf (before instant)).toNat (.mapUint 229 e))).val = instantEpochBucket (before instant) e := by
  have hn : strategyOf (before instant) = strat := by cases instant <;> decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  have hv : (200 : Uint256).val = 200 := by decide +kernel
  unfold instantEpochBucket
  simp_rw [instant_receipt]
  rw [hn]
  cases instant <;> by_cases he : e = 0
  all_goals simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
    ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
    Verity.defaultState,hs,ht,hc,ha,hb,hv,he]

theorem before_CandidateInvD (instant : Bool) : CandidateInvD (before instant) := by
  refine ⟨before_deploy instant, ⟨?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, no_orphans instant, instant_epochs instant, ?_⟩
    · right; unfold Checkpoint; cases instant <;> decide +kernel
    · left; cases instant <;> decide +kernel
    · unfold FeeBound; cases instant <;> decide +kernel
    · unfold OpenAPR0Accounting
      simp_rw [open_principal_zero]
      simp only [Finset.sum_const_zero]
      cases instant <;> decide +kernel
    · unfold ReserveBound; cases instant <;> decide +kernel
  · unfold CdoNoReceipts receiptShareBasis
    cases instant <;> decide +kernel

def normalCdoRun := (IdleCDOEpochVariant.claimWithdrawRequest ctx).run (before false)
def instantCdoRun := (IdleCDOEpochVariant.claimInstantWithdrawRequest ctx).run (before true)
def normalStrategyRun := (IdleCreditVault.claimWithdrawRequest ctx user).run ((before false).enterHop cdo strat)
def instantStrategyRun := (IdleCreditVault.claimInstantWithdrawRequest ctx user).run ((before true).enterHop cdo strat)
theorem normal_cdo_succeeds : okB normalCdoRun = true := by decide +kernel
theorem instant_cdo_succeeds : okB instantCdoRun = true := by decide +kernel
theorem normal_strategy_succeeds : okB normalStrategyRun = true := by decide +kernel
theorem instant_strategy_succeeds : okB instantStrategyRun = true := by decide +kernel

theorem normal_cdo_nonvacuous : ∃ s t v, CandidateInvD s ∧ IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB normal_cdo_succeeds
  exact ⟨before false,t,v,before_CandidateInvD false,run_success_iff.mp h⟩
theorem instant_cdo_nonvacuous : ∃ s t v, CandidateInvD s ∧ IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB instant_cdo_succeeds
  exact ⟨before true,t,v,before_CandidateInvD true,run_success_iff.mp h⟩
theorem normal_strategy_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB normal_strategy_succeeds
  have hc : (before false).thisAddress = cdo := by decide +kernel
  have hs : strategyOf (before false) = strat := by decide +kernel
  exact ⟨before false,t,v,before_CandidateInvD false,by simpa only [hc,hs] using run_success_iff.mp h⟩
theorem instant_strategy_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.claimInstantWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB instant_strategy_succeeds
  have hc : (before true).thisAddress = cdo := by decide +kernel
  have hs : strategyOf (before true) = strat := by decide +kernel
  exact ⟨before true,t,v,before_CandidateInvD true,by simpa only [hc,hs] using run_success_iff.mp h⟩
theorem nonzero_receipts :
    (before false).storageWords (.scoped strat.toNat (.map 209 user)) = 200 ∧
    (before true).storageWords (.scoped strat.toNat (.map 210 user)) = 200 := by decide +kernel

end ClaimNonvacuity

namespace FundingNonvacuity
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := Links.writeKey CE4Deployed.before (.scoped tok.toNat (.map 0 user)) 0
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 cdo)) 100000000
  let s := s.writeContractSlot strat.toNat 211 1
  s.writeContractSlot strat.toNat 212 1

theorem underlying_consistent : TokenConsistency before tok 0 2 := by
  apply tokenConsistency_of_single_balance CE4Deployed.cdoIndex 100000000
  · intro u
    have hi := CE4Deployed.address_cdo_index u
    have hu := RequestResetCE.address_index u
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hb : bb.toNat = 2 := by decide +kernel
    have hv : (100000000 : Uint256).val = 100000000 := by decide +kernel
    simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
      Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,hs,ht,hc,ha,hb,hi,hu,hv]
    split_ifs <;> simp_all
  · decide +kernel

theorem strategy_words (k : StorageKey) :
    before.storageWords (.scoped strat.toNat k) = CE4Deployed.before.storageWords (.scoped strat.toNat k) := by
  have ha : aa.toNat = 1 := by decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  simp [before, Links.writeKey, ContractState.writeContractSlot, ContractState.writeSlot, hs, ht]

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := by decide +kernel
  simpa only [ReceiptWordsZero, hn, ho, strategy_words] using CE4Deployed.before_receipts_zero

theorem before_deployState : DeployState before := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tok := by decide +kernel
    rw [hn]; exact underlying_consistent
  · have hn : strategyOf before = strat := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot strat.toNat 103) =
          CE4Deployed.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
      simpa only [ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply, strategy_words, hSupply]
        using CE4Deployed.strategy_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel



def depositRun := (IdleCreditVault.deposit ctx 1).run (before.enterHop cdo strat)
def instantRun := (IdleCreditVault.collectInstantWithdrawFunds ctx 1).run (before.enterHop cdo strat)
def normalRun := (IdleCreditVault.collectWithdrawFunds ctx 1).run (before.enterHop cdo strat)
theorem deposit_succeeds : okB depositRun = true := by decide +kernel
theorem instant_succeeds : okB instantRun = true := by decide +kernel
theorem normal_succeeds : okB normalRun = true := by decide +kernel

theorem deposit_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.deposit ctx 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB deposit_succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  exact ⟨before,t,v,before_CandidateInvD,by simpa only [hc,hs] using run_success_iff.mp h⟩

theorem instant_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.collectInstantWithdrawFunds ctx 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB instant_succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  exact ⟨before,t,v,before_CandidateInvD,by simpa only [hc,hs] using run_success_iff.mp h⟩

theorem normal_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.collectWithdrawFunds ctx 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB normal_succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  exact ⟨before,t,v,before_CandidateInvD,by simpa only [hc,hs] using run_success_iff.mp h⟩
end FundingNonvacuity

namespace EpochAdvanceCE
open Steps Steps.Witness
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
abbrev before := AprPrepareCE.before
def result := (IdleCreditVault.deposit ctx 0).run (before.enterHop cdo strat)
def activeAfter := match result with | .success _ t => t | .revert _ t => t
def after := before.exitHop activeAfter cdo strat

theorem succeeds : okB result = true := by decide +kernel
theorem actual_success : ∃ v, IdleCreditVault.deposit ctx 0
    (before.enterHop before.thisAddress (strategyOf before)) = .success v activeAfter := by
  obtain ⟨v,t,h⟩ := ok_of_okB succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  have ht : activeAfter = t := by simp [activeAfter,h]
  exact ⟨v,by simpa only [hc,hs,ht] using run_success_iff.mp h⟩

theorem active_storage : activeAfter.storageWords =
    (strategyDepositState (before.enterHop cdo strat) 0).storageWords := by
  obtain ⟨v,h⟩ := actual_success
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  rw [hc,hs] at h
  have hj := (strategy_deposit_success (pareto_refines cdo strat tok)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h).2.2
  unfold Jrnl at hj
  have hw := congrArg ContractState.storageWords hj
  exact hw

theorem principal_epoch_zero (u : Address) :
    after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 := by
  have hne : cdo.toNat ≠ strat.toNat := by decide +kernel
  rw [show after = before.exitHop activeAfter cdo strat from rfl,
    ClaimCore.exitHop_scoped_callee before activeAfter cdo strat hne (.mapChain 219 [u.toNat] 1) rfl]
  rw [active_storage]
  rw [strategyDepositState_sw _ _ _ (by simp [OwnAlias]) (by constructor <;> simp [WfKey])
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
  rw [ClaimCore.enterHop_plainNonSlot before cdo strat (.mapChain 219 [u.toNat] 1) rfl]
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  simp [before,AprPrepareCE.before,LegacyReset.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
    ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hs,ht,hc,ha,hb]

theorem open_principal_zero (u : Address) : openAPR0Principal after u = 0 := by
  have hn : strategyOf after = strat := by decide +kernel
  have he : after.storageWords (.contractSlot strat.toNat IdleCreditVault.epochNumber.slot) = 1 := by decide +kernel
  unfold openAPR0Principal
  rw [hn,principal_epoch_zero,he]
  simp [show (0 : Uint256) ≠ 1 from by decide +kernel]

theorem after_not_apr0 : ¬ OpenAPR0Accounting after := by
  intro h
  unfold OpenAPR0Accounting at h
  have ht : (after.storageWords (.contractSlot (strategyOf after).toNat IdleCreditVault.apr0TotalPrincipal.slot)).val = 200 := by decide +kernel
  rw [ht] at h
  simp_rw [open_principal_zero] at h
  simp at h

theorem after_deploy : DeployState after := by
  obtain ⟨v,h⟩ := actual_success
  have ht := strategy_deposit_preserves_DeployState AprPrepareCE.before_deploy h
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  simpa only [after,hc,hs] using ht

theorem internal_boundary_accounting_fact : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.deposit ctx 0 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) ∧
    ¬ CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,h⟩ := actual_success
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  refine ⟨before,activeAfter,v,AprPrepareCE.before_CandidateInvD,h,?_,?_⟩
  · simpa only [after,hc,hs] using after_deploy
  · intro hi
    apply after_not_apr0
    simpa only [after,hc,hs] using hi.2.apr0

end EpochAdvanceCE

theorem cdo_depositDuringEpoch_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t := by
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB CE4Deployed.succeeds_true
  exact ⟨CE4Deployed.before,t,v,CE4Deployed.before_CandidateInvD,run_success_iff.mp h⟩

end DeploymentClosure

end ParetoCreditVault.Audit.Verity.Source.Invariant

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
open Steps
open ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FundedDurationNonvacuity
abbrev borrowerAddr : Address := (10 : Address)
abbrev ctx := Links.paretoCtx cdoAddr stratAddr tokAddr

def before : ContractState :=
  let s := (StopFundedWitness.fundedState.writeSlot IdleCDOEpochVariant.epochDuration.slot 1).writeContractSlot tokAddr.toNat 2 1000
  let s := Links.writeScopedAddr s aaAddr Tokens.IdleCDOTranche.minter.slot cdoAddr
  let s := Links.writeScopedAddr s bbAddr Tokens.IdleCDOTranche.minter.slot cdoAddr
  let s := Links.writeKey s (.scoped tokAddr.toNat (.map2 1 cdoAddr stratAddr)) Tokens.ERC20.MAX_UINT256
  Links.writeKey s (.scoped stratAddr.toNat (.map2 102 cdoAddr stratAddr)) ERC20Upgradeable.MAX_UINT256


theorem underlying_consistent : TokenConsistency before tokAddr 0 2 := by
  apply tokenConsistency_of_single_balance (addressIndex borrowerAddr) 1000
  · intro u
    have hi := address_eq_index u borrowerAddr
    have hv : (1000 : Uint256).val = 1000 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, hi, hv, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · decide +kernel

theorem strategy_consistent : TokenConsistency before stratAddr 101 103 := by
  apply tokenConsistency_of_single_balance (addressIndex cdoAddr) 100
  · intro u
    have hi := address_eq_index u cdoAddr
    have hv : (100 : Uint256).val = 100 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, hi, hv, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · decide +kernel

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = stratAddr := by decide +kernel
  unfold ReceiptWordsZero
  rw [hn]
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · intro u e
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · intro e
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]

theorem before_deployState : DeployState before := by
  refine ⟨?_, underlying_consistent, strategy_consistent, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · left; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel

def entry := runStagePost stopNormalEntry before
def preparation := runStagePost (stopNormalPreparation ctx stratAddr) entry
def accrual := runStagePost (stopNormalAccrual ctx stratAddr 100 10) preparation
def pulled := runStagePost (stopNormalPull ctx 100 20) accrual
def settlement := runStagePost (stopCashSettlement ctx stratAddr 20 10 100) pulled
def net := runStagePost (stopCashNet 100 10 9) settlement
def finished := runStagePost (stopCashFinish ctx 7 stratAddr 100 0 19 81) net

theorem entry_check : runStageCheck stopNormalEntry stratAddr before = true := by decide +kernel
theorem preparation_check : runStageCheck (stopNormalPreparation ctx stratAddr)
    (⟨0, 100, 10, 20, false⟩ : StopPreparationPacket) entry = true := by decide +kernel
theorem accrual_check : runStageCheck (stopNormalAccrual ctx stratAddr 100 10) (20, 0) preparation = true := by decide +kernel
theorem pull_check : runStageCheck (stopNormalPull ctx 100 20) () accrual = true := by decide +kernel
theorem settlement_check : runStageCheck (stopCashSettlement ctx stratAddr 20 10 100) 9 pulled = true := by decide +kernel
theorem net_check : runStageCheck (stopCashNet 100 10 9) (19, 81) settlement = true := by decide +kernel
theorem finish_check : runStageCheck (stopCashFinish ctx 7 stratAddr 100 0 19 81) () net = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem internal_success : IdleCDOEpochVariant._stopEpoch ctx 7 0 0 before = .success () finished := by
  rw [stopEpoch_segments, stopS0_normal_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_normal_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 100, 10, 20, false⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_cash_factor]
  apply bindM_success.mpr
  refine ⟨(20, 0), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_pb0_of_pull accrual_pb0 (runStage_success pull_check)
  rw [stopS5_cash_settlement_factor]
  apply bindM_success.mpr
  refine ⟨9, settlement, runStage_success settlement_check, ?_⟩
  rw [stopS7_cash_factor]
  apply bindM_success.mpr
  exact ⟨(19, 81), net, runStage_success net_check, runStage_success finish_check⟩

theorem stop_success : IdleCDOEpochVariant.stopEpoch ctx 7 0 before = .success () finished := by
  simpa only [IdleCDOEpochVariant.stopEpoch] using internal_success
theorem stop_nonvacuous : ∃ s t, CandidateInvD s ∧
    IdleCDOEpochVariant.stopEpoch ctx 7 0 s = .success () t :=
  ⟨before, finished, before_CandidateInvD, stop_success⟩

/-- Empty tranche supplies are explicitly permitted by CandidateInvD. This witness
still has real token supply, nonzero active strategy shares and cash funding. -/
theorem nonzero_funding_inputs :
    (before.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val = 100 ∧
    (before.storageWords (.contractSlot stratAddr.toNat 211)).val = 20 ∧
    (before.storageWords (.scoped stratAddr.toNat (.map 101 cdoAddr))).val = 100 ∧
    (before.storageWords (.scoped tokAddr.toNat (.map 0 borrowerAddr))).val = 1000 := by decide +kernel


theorem finish_fields :
 finished.readSlot IdleCDOEpochVariant.epochDuration.slot = 1 ∧
 finished.readSlot IdleCDOEpochVariant.defaulted.slot = 0 ∧
 finished.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 ∧
 finished.readSlot IdleCDOEpochVariant.bufferPeriod.slot = 0 ∧
 finished.readAddrSlot IdleCDOEpochVariant._owner.slot = ownerAddr ∧
 finished.readAddrSlot IdleCDOEpochVariant.strategy.slot = stratAddr ∧
 finished.sender = ownerAddr ∧ finished.thisAddress = cdoAddr ∧
 finished.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.maxApr.slot) = 0 := by decide +kernel
theorem params_success {s : ContractState}
    (ho : s.sender = s.readAddrSlot IdleCDOEpochVariant._owner.slot)
    (hd : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hr : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0)
    (ht : s.readSlot IdleCDOEpochVariant.epochDuration.slot = 1) :
    IdleCDOEpochVariant.setEpochParams 1 0 s =
      .success () ((s.writeSlot IdleCDOEpochVariant.epochDuration.slot 1).writeSlot IdleCDOEpochVariant.bufferPeriod.slot 0) := by
  simp only [ContractState.readSlot, ContractState.readAddrSlot] at ho hd hr ht
  simp [IdleCDOEpochVariant.setEpochParams, IdleCDOEpochVariant._checkOnlyOwnerOrManager,
    IdleCDOEpochVariant.owner, IdleCDOEpochVariant._checkNotAllowed,
    getStorage, getStorageAddr, setStorage, msgSender, _root_.Verity.bind, _root_.Verity.pure, Pure.pure, Bind.bind, SeqRight.seqRight,
    ho,hd,hr,ht, ContractState.readSlot, ContractState.readAddrSlot, ContractState.writeSlot, show (1 : Uint256) ≠ 0 from by decide +kernel]

theorem apr_success {s : ContractState}
    (hc : s.sender = s.readAddrSlot IdleCreditVault.idleCDO.slot)
    (hm : s.readSlot IdleCreditVault.maxApr.slot = 0) :
    IdleCreditVault.setAprsWithBuffer ctx 7 1 0 s =
      .success () ((s.writeSlot IdleCreditVault.unscaledApr.slot 7).writeSlot IdleCreditVault.lastApr.slot 7) := by
  simp only [ContractState.readSlot,ContractState.readAddrSlot,ContractState.storage,ContractState.storageAddr,
    IdleCreditVault.idleCDO,IdleCreditVault.maxApr] at hc hm
  have hAdd : Verity.Stdlib.Math.AddPanic.addPanic (1 : Uint256) 0 = Verity.pure 1 := by rfl
  have hMul : Verity.Stdlib.Math.MulPanic.mulPanic (7 : Uint256) 1 = Verity.pure 7 := by rfl
  have hDiv : Verity.Stdlib.Math.DivPanic.divPanic (7 : Uint256) 1 = Verity.pure 7 := by rfl
  simp [IdleCreditVault.setAprsWithBuffer,IdleCreditVault._setApr,
    getStorage,getStorageAddr,setStorage,msgSender,_root_.Verity.bind,_root_.Verity.pure,
    Pure.pure,Bind.bind,ContractState.writeSlot,ContractState.readSlot,ContractState.readAddrSlot,
    ContractState.storage,ContractState.storageAddr,hc,hm,
    hAdd,hMul,hDiv, show (1 : Uint256) ≠ 0 from by decide +kernel,
    IdleCreditVault.idleCDO,IdleCreditVault.maxApr,IdleCreditVault.unscaledApr,IdleCreditVault.lastApr,wordToAddress]
  all_goals split_ifs <;> simp_all [getStorage,getStorageAddr,setStorage,msgSender,
    _root_.Verity.bind,_root_.Verity.pure,Pure.pure,Bind.bind,ContractState.readSlot,
    ContractState.readAddrSlot,ContractState.storage,ContractState.storageAddr,ContractState.writeSlot,
    wordToAddress,IdleCreditVault.idleCDO,IdleCreditVault.maxApr,IdleCreditVault.unscaledApr,IdleCreditVault.lastApr]

def paramsAfter := (finished.writeSlot IdleCDOEpochVariant.epochDuration.slot 1).writeSlot IdleCDOEpochVariant.bufferPeriod.slot 0
def aprActive := paramsAfter.enterHop paramsAfter.thisAddress stratAddr
def aprAfter := (aprActive.writeSlot IdleCreditVault.unscaledApr.slot 7).writeSlot IdleCreditVault.lastApr.slot 7
def durationAfter := paramsAfter.exitHop aprAfter paramsAfter.thisAddress stratAddr

attribute [local irreducible] finished paramsAfter aprActive aprAfter durationAfter

theorem scaled_success : IdleCDOEpochVariant._setScaledApr ctx 7 paramsAfter = .success () durationAfter := by
  have hstr : paramsAfter.readAddrSlot IdleCDOEpochVariant.strategy.slot = stratAddr := by
    simpa [paramsAfter,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeSlot] using finish_fields.2.2.2.2.2.1
  have hdu : paramsAfter.readSlot IdleCDOEpochVariant.epochDuration.slot = 1 := by simp [paramsAfter,ContractState.readSlot,ContractState.storage,ContractState.writeSlot,IdleCDOEpochVariant.epochDuration,IdleCDOEpochVariant.bufferPeriod]
  have hbu : paramsAfter.readSlot IdleCDOEpochVariant.bufferPeriod.slot = 0 := by simp [paramsAfter,ContractState.readSlot,ContractState.storage,ContractState.writeSlot,IdleCDOEpochVariant.epochDuration,IdleCDOEpochVariant.bufferPeriod]
  have hx : paramsAfter.thisAddress = cdoAddr := by
    simpa [paramsAfter,ContractState.writeSlot] using finish_fields.2.2.2.2.2.2.2.1
  have hne : paramsAfter.thisAddress ≠ stratAddr := by
    rw [hx]
    decide +kernel
  have hw := (cdo_stopEpoch_preserves_DeployState before_deployState stop_success).deployment.cdo.strat_cdo
  have hst : strategyOf finished = stratAddr := finish_fields.2.2.2.2.2.1
  rw [hst] at hw
  have hq : wordToAddress (paramsAfter.storageWords (.scoped stratAddr.toNat (.addr 205))) = paramsAfter.thisAddress := by
    simpa [paramsAfter,ContractState.writeSlot] using hw
  have hc : aprActive.sender = aprActive.readAddrSlot IdleCreditVault.idleCDO.slot := by
    unfold aprActive
    change paramsAfter.thisAddress = wordToAddress ((paramsAfter.enterHop paramsAfter.thisAddress stratAddr).storageWords (.addr 205))
    rw [ClaimCore.enterHop_plainNonSlot paramsAfter paramsAfter.thisAddress stratAddr (.addr 205) rfl]
    exact hq.symm
  have hm : aprActive.readSlot IdleCreditVault.maxApr.slot = 0 := by
    unfold aprActive
    change (paramsAfter.enterHop paramsAfter.thisAddress stratAddr).storageWords (.slot 221) = 0
    rw [ClaimCore.enterHop_slot]
    simpa [paramsAfter,ContractState.writeSlot,IdleCreditVault.maxApr] using finish_fields.2.2.2.2.2.2.2.2
  try dsimp only [aprActive] at hc hm
  have hop : Contract.hopCall stratAddr (IdleCreditVault.setAprsWithBuffer ctx 7 1 0) paramsAfter = .success () durationAfter := by
    apply (hopCall_success hne).mpr
    refine ⟨aprAfter, ?_, ?_⟩
    · simpa only [aprAfter, aprActive] using (apr_success (s := aprActive) hc hm)
    · unfold durationAfter
      rfl
  simpa only [IdleCDOEpochVariant._setScaledApr,IdleCDOEpochVariant._strategySetAprsWithBuffer,
    getStorage,getStorageAddr,Bind.bind,_root_.Verity.bind,_root_.Verity.pure,hstr,hdu,hbu] using hop

theorem duration_success : IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 0 before = .success () durationAfter := by
  have hp : IdleCDOEpochVariant.setEpochParams 1 0 finished = .success () paramsAfter := by
    unfold paramsAfter
    exact params_success (s := finished)
      (finish_fields.2.2.2.2.2.2.1.trans finish_fields.2.2.2.2.1.symm)
      finish_fields.2.1 finish_fields.2.2.1 finish_fields.1
  have hd := finish_fields.2.1
  have hb := finish_fields.2.2.2.1
  unfold IdleCDOEpochVariant.stopEpochWithDuration
  apply bindM_success.mpr
  refine ⟨(),finished,internal_success,?_⟩
  simp only [getStorage,Bind.bind,_root_.Verity.bind,_root_.Verity.pure,
    hd,hb,bne_self_eq_false,beq_self_eq_true,Bool.false_eq_true,if_true,
    show ((0 : Uint256) != 1) = true from by decide +kernel,
    Bool.true_and,Pure.pure,IdleCDOEpochVariant._afterStopEpochWithDuration]
  rw [hp]
  dsimp only
  rw [scaled_success]

theorem duration_nonvacuous : ∃ s t, CandidateInvD s ∧ IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 0 s = .success () t :=
  ⟨before,durationAfter,before_CandidateInvD,duration_success⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.FundedDurationNonvacuity

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps Steps.Witness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.ClaimPhaseCE
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before : ContractState :=
 let s := AprPrepareCE.before.writeSlot IdleCDOEpochVariant.epochEndDate.slot 0
 let s := Links.writeKey s (.scoped tok.toNat (.map 0 user)) 0
 Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 100000000

theorem strategy_words (k : StorageKey) : before.storageWords (.scoped strat.toNat k) = AprPrepareCE.before.storageWords (.scoped strat.toNat k) := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 simp [before, Links.writeKey, ContractState.writeSlot, hs, ht]
theorem strategy_slots (n : Nat) : before.storageWords (.contractSlot strat.toNat n) = AprPrepareCE.before.storageWords (.contractSlot strat.toNat n) := by
 simp [before, Links.writeKey, ContractState.writeSlot]

theorem before_inv : CandidateInv' before := by
 have hn : strategyOf before = strat := by decide +kernel
 have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
 have hc : before.thisAddress = AprPrepareCE.before.thisAddress := by decide +kernel
 refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
 · right; unfold Checkpoint; decide +kernel
 · left; decide +kernel
 · unfold FeeBound; decide +kernel
 · simpa only [OpenAPR0Accounting, openAPR0Principal, hn, ho, strategy_words, strategy_slots] using AprPrepareCE.before_inv.apr0
 · simpa only [NoOrphanReceipts,receiptShareBasis,hn,ho,strategy_words] using AprPrepareCE.before_inv.no_orphans
 · intro e
   simpa only [instantEpochBucket,instantReceipt,hn,ho,strategy_words] using AprPrepareCE.before_inv.instant_epochs e
 · unfold ReserveBound; decide +kernel
 · simpa only [CdoNoReceipts,receiptShareBasis,hn,ho,hc,strategy_words] using AprPrepareCE.before_inv.cdo_no_receipts

theorem underlying_words (k : StorageKey) : before.storageWords (.scoped tok.toNat k) = (ClaimNonvacuity.before false).storageWords (.scoped tok.toNat k) := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 simp [before,ClaimNonvacuity.before,AprPrepareCE.before,LegacyReset.before, Links.writeKey,ContractState.writeContractSlot,ContractState.writeSlot,hs,ht]

theorem before_deploy : DeployState before := by
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 · constructor
   · constructor <;> decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
 · have ht : tokenOf before = tok := by decide +kernel
   rw [ht]
   constructor
   · have hh : before.storageWords (.contractSlot tok.toNat 2) = (ClaimNonvacuity.before false).storageWords (.contractSlot tok.toNat 2) := by decide +kernel
     simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,underlying_words,hh] using (ClaimNonvacuity.underlying_consistent false).balances_le_supply
   · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
 · have ht : strategyOf before = strat := by decide +kernel
   have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
   rw [ht]
   constructor
   · simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,strategy_words,strategy_slots,ho] using AprPrepareCE.before_deploy.strategy.balances_le_supply
   · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
 · unfold RecoveryInitialized; decide +kernel
 · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := ⟨before_deploy,before_inv⟩

def result := (IdleCreditVault.claimWithdrawRequest ctx user).run (before.enterHop cdo strat)
def activeAfter := match result with | .success _ t => t | .revert _ t => t
def after := before.exitHop activeAfter cdo strat
attribute [local irreducible] after activeAfter

theorem succeeds : okB result = true := by decide +kernel

theorem nonzero_payout : (match result with | .success v _ => v.val | .revert _ _ => 0) = 200 := by decide +kernel

theorem principal_cleared : openAPR0Principal after user = 0 := by decide +kernel

theorem aggregate_kept : after.storageWords (.contractSlot strat.toNat 218) = 200 := by decide +kernel
theorem actual_success : ∃ v, IdleCreditVault.claimWithdrawRequest ctx user (before.enterHop before.thisAddress (strategyOf before)) = .success v activeAfter := by
 obtain ⟨v,t,h⟩ := ok_of_okB succeeds
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 have ht : activeAfter = t := by simp [activeAfter,h]
 exact ⟨v,by simpa only [hc,hs,ht] using run_success_iff.mp h⟩

theorem principal_other_zero (u : Address) (hu : u ≠ user) : after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
 obtain ⟨v,h⟩ := actual_success
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 rw [hc,hs] at h
 have hne : cdo.toNat ≠ strat.toNat := by decide +kernel
 have hsu : (before.enterHop cdo strat).thisAddress.toNat ≠ ((before.enterHop cdo strat).readAddrSlot 204).toNat := by decide +kernel
 have hun : u.toNat ≠ user.toNat := fun he => hu (Core.Address.toNat_injective _ _ he)
 have hf := Steps.claimWithdrawRequest_frame hsu h (.mapChain 219 [u.toNat] 0) (Or.inr rfl)
   (by simp [Steps.FundedKey,hun]) (by simp [Steps.PostDefaultKey])
   (fun e => by simp [Steps.DefaultedKey,hun]) (fun e => by simp [Steps.LossAdjustedKey,hun])
 rw [show after = before.exitHop activeAfter cdo strat from by unfold after; rfl,
   ClaimCore.exitHop_scoped_callee before activeAfter cdo strat hne _ rfl,hf,
   ClaimCore.enterHop_plainNonSlot before cdo strat _ rfl,strategy_words]
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 have ha : aa.toNat = 1 := by decide +kernel
 have hb : bb.toNat = 2 := by decide +kernel
 have hc : cdo.toNat = 7 := by decide +kernel
 simp [AprPrepareCE.before,LegacyReset.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
   Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
   ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hs,ht,ha,hb,hc,hun]

theorem open_principal_zero (u : Address) : openAPR0Principal after u = 0 := by
 by_cases hu : u = user
 · subst u; exact principal_cleared
 · have hs : strategyOf after = strat := by decide +kernel
   unfold openAPR0Principal
   rw [hs,principal_other_zero u hu]
   split_ifs <;> rfl

theorem after_not_apr0 : ¬ OpenAPR0Accounting after := by
 intro hh
 have hs : strategyOf after = strat := by decide +kernel
 unfold OpenAPR0Accounting at hh
 simp_rw [open_principal_zero] at hh
 rw [Finset.sum_const_zero,hs] at hh
 have ht : (after.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot)).val = 200 := by decide +kernel
 rw [ht] at hh
 contradiction

theorem after_deploy : DeployState after := by
 obtain ⟨v,h⟩ := actual_success
 have ht := strategy_claimWithdrawRequest_preserves_DeployState before_deploy h
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 simpa only [after,hc,hs] using ht



theorem cdo_success : IdleCDOEpochVariant.claimWithdrawRequest ctx before = .success () after := by
 obtain ⟨v,h⟩ := actual_success
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 have hu : before.sender = user := by decide +kernel
 have hne : before.thisAddress ≠ strat := by decide +kernel
 have hop : Contract.hopCall strat (IdleCreditVault.claimWithdrawRequest ctx user) before = .success v after := by
   apply (hopCall_success hne).mpr
   refine ⟨activeAfter, ?_, ?_⟩
   · simpa only [hc,hs] using h
   · simp only [after,hc]
 unfold IdleCDOEpochVariant.claimWithdrawRequest IdleCDOEpochVariant._strategyClaimWithdrawRequest
 simp only [getStorageAddr,msgSender,Bind.bind,_root_.Verity.bind,_root_.Verity.pure]
 have hstr : before.readAddrSlot IdleCDOEpochVariant.strategy.slot = strat := by decide +kernel
 rw [hstr,hu,hop]
 rfl

end ParetoCreditVault.Audit.Verity.Source.Invariant.ClaimPhaseCE

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps Steps.Witness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.StopPhaseCE
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before := (AprPrepareCE.before.writeAddrSlot IdleCDOEpochVariant._owner.slot user).writeSlot IdleCDOEpochVariant.epochEndDate.slot 1000

theorem scoped_words (a : Address) (k : StorageKey) : before.storageWords (.scoped a.toNat k) = AprPrepareCE.before.storageWords (.scoped a.toNat k) := by
 simp [before,ContractState.writeAddrSlot,ContractState.writeSlot]
theorem contract_slots (a : Address) (n : Nat) : before.storageWords (.contractSlot a.toNat n) = AprPrepareCE.before.storageWords (.contractSlot a.toNat n) := by
 simp [before,ContractState.writeAddrSlot,ContractState.writeSlot]

theorem before_inv : CandidateInv' before := by
 have hn : strategyOf before = strat := by decide +kernel
 have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
 have hc : before.thisAddress = AprPrepareCE.before.thisAddress := by decide +kernel
 refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
 · right; unfold Checkpoint; decide +kernel
 · left; decide +kernel
 · unfold FeeBound; decide +kernel
 · simpa only [OpenAPR0Accounting,openAPR0Principal,hn,ho,scoped_words,contract_slots] using AprPrepareCE.before_inv.apr0
 · simpa only [NoOrphanReceipts,receiptShareBasis,hn,ho,scoped_words] using AprPrepareCE.before_inv.no_orphans
 · intro e
   simpa only [instantEpochBucket,instantReceipt,hn,ho,scoped_words] using AprPrepareCE.before_inv.instant_epochs e
 · unfold ReserveBound; decide +kernel
 · simpa only [CdoNoReceipts,receiptShareBasis,hn,ho,hc,scoped_words] using AprPrepareCE.before_inv.cdo_no_receipts

theorem before_deploy : DeployState before := by
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 · constructor
   · constructor <;> decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
 · have ht : tokenOf before = tok := by decide +kernel
   have ho : tokenOf AprPrepareCE.before = tok := by decide +kernel
   rw [ht]
   constructor
   · simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,scoped_words,contract_slots,ho] using AprPrepareCE.before_deploy.underlying.balances_le_supply
   · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
 · have ht : strategyOf before = strat := by decide +kernel
   have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
   rw [ht]
   constructor
   · simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,scoped_words,contract_slots,ho] using AprPrepareCE.before_deploy.strategy.balances_le_supply
   · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
 · unfold RecoveryInitialized; decide +kernel
 · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := ⟨before_deploy,before_inv⟩

theorem entry_fields : before.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 1 ∧
 before.readSlot IdleCDOEpochVariant.epochEndDate.slot = 1000 ∧ before.blockTimestamp = 1000 ∧
 before.storageWords (.contractSlot strat.toNat 218) = 200 := by decide +kernel
def result := (IdleCDOEpochVariant.stopEpoch ctx 7 0).run before
def after := match result with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem succeeds : okB result = true := by decide +kernel

theorem actual_success : ∃ v, IdleCDOEpochVariant.stopEpoch ctx 7 0 before = .success v after := by
 obtain ⟨v,t,h⟩ := ok_of_okB succeeds
 have ht : after = t := by simp [after,h]
 exact ⟨v,by simpa only [ht] using run_success_iff.mp h⟩

theorem accounting_fields :
 (after.storageWords (.contractSlot (strategyOf after).toNat IdleCreditVault.apr0TotalPrincipal.slot)).val = 0 ∧
 openAPR0Principal after (Core.Address.ofNat RequestResetCE.requester.val) = 200 ∧
 after.readSlot IdleCDOEpochVariant.defaulted.slot = 1 := by decide +kernel

theorem after_not_apr0 : ¬ OpenAPR0Accounting after := by
 intro hh
 have hs : openAPR0Principal after (Core.Address.ofNat RequestResetCE.requester.val) ≤
   ∑ u : Fin (2 ^ 160), openAPR0Principal after (Core.Address.ofNat u.val) :=
   Finset.single_le_sum (s := Finset.univ) (f := fun u : Fin (2 ^ 160) => openAPR0Principal after (Core.Address.ofNat u.val))
     (a := RequestResetCE.requester) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
 unfold OpenAPR0Accounting at hh
 rw [← hh,accounting_fields.1,accounting_fields.2.1] at hs
 omega

theorem after_deploy : DeployState after := by
 obtain ⟨v,h⟩ := actual_success
 exact cdo_stopEpoch_preserves_DeployState before_deploy h


theorem duration_success : IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 0 before = .success () after := by
 obtain ⟨v,h⟩ := actual_success
 have hi : IdleCDOEpochVariant._stopEpoch ctx 7 0 0 before = .success () after := by
   cases v
   simpa only [IdleCDOEpochVariant.stopEpoch] using h
 unfold IdleCDOEpochVariant.stopEpochWithDuration
 apply bindM_success.mpr
 refine ⟨(),after,hi,?_⟩
 have hd := accounting_fields.2.2
 simp only [getStorage,Bind.bind,_root_.Verity.bind,_root_.Verity.pure,hd]
 have hb : ((0 : Uint256) != 1 && (1 : Uint256) == 0) = false := by decide +kernel
 rw [hb]
 rfl

end ParetoCreditVault.Audit.Verity.Source.Invariant.StopPhaseCE

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
/- Full instant-request closure. Checked execution supplies the aggregate
addition and burn bounds; full-domain token consistency prevents recipient
balance wrap. No receipt or phase condition is added to the entry premise. -/
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InstantRequestClosure
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
set_option hygiene false in
macro "instant_keep_prim " hs:ident : tactic => `(tactic| first
 | with_reducible (obtain ⟨ha, rfl⟩ := addU_success.mp $hs; have hbound := (safeAddU_some ha).2; obtain rfl := request_add_value ha; clear ha; try clear $hs)
 | request_prim $hs)
set_option hygiene false in
macro "instant_keep_run" : tactic => `(tactic| repeat' (first
 | with_reducible (exact absurd h revertCustomError_not_success)
 | with_reducible (exact absurd hs revertCustomError_not_success)
 | (exfalso; contradiction)
 | (split at hs; instant_keep_prim hs)
 | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h; try instant_keep_prim hs)
 | (split at h)
 | instant_keep_prim h))

@[simp] theorem initialized_mapUint (s : ContractState) (n : Nat) (e : Uint256) :
 (requestInitializedState s).storageWords (.mapUint n e) = s.storageWords (.mapUint n e) :=
 requestInitializedState_frame s _ (by simp) (by simp) (by simp) (by simp)
@[simp] theorem initialized_epoch (s : ContractState) :
 (requestInitializedState s).storageWords (.slot 216) = s.storageWords (.slot 216) :=
 requestInitializedState_frame s _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem instant_claims_checked {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {s t : ContractState} {v : Unit}
 (h : IdleCreditVault.requestInstantWithdraw ctx amount user s = .success v t) :
 (s.readMapUint 229 (s.readSlot 216)).val + amount.val < Core.Uint256.modulus := by
 simp only [IdleCreditVault.requestInstantWithdraw,IdleCreditVault._onlyIdleCDO,
  IdleCreditVault._burn,IdleCreditVault._mint,IdleCreditVault._beforeTokenTransfer,
  IdleCreditVault._afterTokenTransfer,Contracts.emit,bind_assoc_c,pure_bind_c,ite_bind_c] at h
 instant_keep_run
 all_goals obtain ⟨cs,rd,rfl⟩ := requestInitialized_success ctx (by assumption)
 all_goals have hmax : Core.MAX_UINT256 + 1 = Core.Uint256.modulus := Core.Uint256.max_uint256_succ_eq_modulus
 all_goals try clear h
 all_goals run_tac Lean.Elab.Tactic.withMainContext do
   let ctx ← Lean.getLCtx
   let ds := ctx.foldl (fun acc d => acc.push d) (#[] : Array Lean.LocalDecl)
   let bs := ds.filter (fun d => d.userName.toString.startsWith "hbound")
   if bs.size < 2 then throwError "not enough retained addition bounds"
   let keep := bs[bs.size - 2]!.fvarId
   let clear := ds.filterMap (fun d => if d.fvarId == keep || d.userName == `hmax then none else some d.fvarId)
   let g ← (← Lean.Elab.Tactic.getMainGoal).tryClearMany clear
   let g ← g.rename keep `hclaims
   Lean.Elab.Tactic.replaceMainGoal [g]
 all_goals simp (config := { maxSteps := 1000000 }) [IdleCreditVault.instantWithdrawClaimsByEpoch,IdleCreditVault.epochNumber,
  IdleCreditVault._balances,IdleCreditVault._totalSupply,IdleCreditVault.instantWithdrawsRequests,
  IdleCreditVault.instantWithdrawsRequestsByEpoch,IdleCreditVault.pendingInstantWithdraws,
  mapState,ContractState.readMapUint,ContractState.storageMapUint,
  ContractState.readSlot,ContractState.storage,ContractState.writeSlot,ContractState.writeMap,
  ContractState.writeMapChain,ContractState.writeMapUint,withEvent,withCallsRd] at hclaims
 all_goals dsimp only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readSlot,ContractState.storage]
 all_goals omega
@[simp] theorem initialized_map (s : ContractState) (n : Nat) (a : Address) :
 (requestInitializedState s).storageWords (.map n a) = s.storageWords (.map n a) :=
 requestInitializedState_frame s _ (by simp) (by simp) (by simp) (by simp)
theorem instant_burn_checked {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {s t : ContractState} {v : Unit}
 (h : IdleCreditVault.requestInstantWithdraw ctx amount user s = .success v t) :
 amount.val ≤ (s.readMap 101 s.sender).val := by
 simp only [IdleCreditVault.requestInstantWithdraw,bind_assoc_c,pure_bind_c] at h
 peel auth e0 hAuth
 obtain ⟨rfl,hgate⟩ := request_onlyCDO_state hAuth
 peel init e1 hInit
 obtain ⟨cs,rd,rfl⟩ := requestInitialized_success ctx hInit
 peel sender e2 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 peel burned e3 hBurn
 have hb := (Steps.strategyBurn_success hBurn).2.1
 simpa [withCallsRd,Core.Uint256.le_def,ContractState.readMap,ContractState.storageMap] using hb

open scoped BigOperators

def activeInstantBucket (s : ContractState) (e : Uint256) : Nat :=
 ∑ u : Fin (2 ^ 160), (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,e.val] 0).val

def ActiveInstantAccounting (s : ContractState) : Prop :=
 ∀ e, (s.readMapUint 229 e).val = activeInstantBucket s e

@[simp] theorem initialized_chain (s : ContractState) (n : Nat) (ks : List Nat) (o : Nat) :
 (requestInitializedState s).storageWords (.mapChain n ks o) = s.storageWords (.mapChain n ks o) :=
 requestInitializedState_frame s _ (by simp) (by simp) (by simp) (by simp)

theorem instant_receipt_post (s : ContractState) (amount : Uint256) (user u : Address) (e : Uint256) :
 (instantRequestState s amount user).readMapChain 228 [u.toNat,e.val] 0 =
 if e = s.readSlot 216 ∧ u = user then EVM.Uint256.add (s.readMapChain 228 [u.toNat,e.val] 0) amount
 else s.readMapChain 228 [u.toNat,e.val] 0 := by
 have hu : u.toNat = user.toNat ↔ u = user := ⟨fun h => Core.Address.toNat_injective _ _ h, fun h => congrArg Core.Address.toNat h⟩
 have he : e.val = (s.readSlot 216).val ↔ e = s.readSlot 216 := ⟨fun h => Core.Uint256.ext h,fun h => congrArg Core.Uint256.val h⟩
 simp [instantRequestState,ContractState.readMapChain,ContractState.storageMapChain,
  ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapChain,ContractState.writeMapUint,
  mapState,hu,he, and_comm]
 split_ifs <;> simp_all

theorem instant_total_post (s : ContractState) (amount : Uint256) (user : Address) (e : Uint256) :
 (instantRequestState s amount user).readMapUint 229 e =
 if e = s.readSlot 216 then EVM.Uint256.add (s.readMapUint 229 e) amount else s.readMapUint 229 e := by
 simp [instantRequestState,ContractState.readMapUint,ContractState.storageMapUint,
  ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapChain,ContractState.writeMapUint,
  mapState]
 split_ifs <;> simp_all

theorem instant_state_preserves_accounting (s : ContractState) (amount : Uint256) (user : Address)
 (hi : ActiveInstantAccounting s)
 (hb : (s.readMapUint 229 (s.readSlot 216)).val + amount.val < Core.Uint256.modulus) :
 ActiveInstantAccounting (instantRequestState s amount user) := by
 classical
 intro e
 by_cases he : e = s.readSlot 216
 · subst e
   have hu : (s.readMapChain 228 [user.toNat,(s.readSlot 216).val] 0).val ≤ activeInstantBucket s (s.readSlot 216) := by
     have hh := Finset.single_le_sum (s := Finset.univ)
       (f := fun u : Fin (2 ^ 160) => (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 216).val] 0).val)
       (a := addressIndex user) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
     simpa only [address_of_index,activeInstantBucket] using hh
   have hrb : (s.readMapChain 228 [user.toNat,(s.readSlot 216).val] 0).val + amount.val < Core.Uint256.modulus := by
     rw [← hi (s.readSlot 216)] at hu
     omega
   have hv : ∀ u : Fin (2 ^ 160),
     ((instantRequestState s amount user).readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 216).val] 0).val =
     Function.update (fun u : Fin (2 ^ 160) => (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 216).val] 0).val)
       (addressIndex user) ((s.readMapChain 228 [user.toNat,(s.readSlot 216).val] 0).val + amount.val) u := by
     intro u
     rw [instant_receipt_post]
     by_cases hn : u = addressIndex user
     · subst u
       simp only [address_of_index, true_and, and_self, if_true]
       simpa [Function.update] using Core.Uint256.addNoWrap hrb
     · have hnu : Core.Address.ofNat u.val ≠ user := fun h => hn ((address_eq_index u user).mp h)
       simp [hnu,Function.update_of_ne hn]
   rw [instant_total_post,if_pos rfl,Core.Uint256.addNoWrap hb]
   unfold activeInstantBucket
   simp_rw [hv]
   have hd := balanceSum_update_delta
     (fun u : Fin (2 ^ 160) => (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 216).val] 0).val)
     (addressIndex user) ((s.readMapChain 228 [user.toNat,(s.readSlot 216).val] 0).val + amount.val)
   simp only [address_of_index] at hd
   have hh := hi (s.readSlot 216)
   unfold activeInstantBucket at hh
   omega
 · rw [instant_total_post,if_neg he]
   unfold activeInstantBucket
   simp_rw [instant_receipt_post]
   simp only [he,false_and,if_false]
   exact hi e

theorem instant_success_preserves_accounting {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {s t : ContractState} {v : Unit}
 (hi : ActiveInstantAccounting s) (h : IdleCreditVault.requestInstantWithdraw ctx amount user s = .success v t) : ActiveInstantAccounting t := by
 have hb := instant_claims_checked h
 have hs := Steps.requestInstantWithdraw_success ctx amount user (run_success_iff.mpr h)
 rw [hs]
 simpa [ActiveInstantAccounting,activeInstantBucket,ContractState.readMapUint,ContractState.storageMapUint,
  ContractState.readMapChain,ContractState.storageMapChain] using instant_state_preserves_accounting s amount user hi hb

theorem two_balances_le_supply {s : ContractState} (hi : ActiveTokenConsistency s 101 103)
 (a b : Address) (hne : a ≠ b) : (s.readMap 101 a).val + (s.readMap 101 b).val ≤ (s.readSlot 103).val := by
 classical
 let f := fun u : Fin (2 ^ 160) => (s.readMap 101 (Core.Address.ofNat u.val)).val
 have hn : addressIndex a ≠ addressIndex b := by
   intro he
   apply hne
   simpa only [address_of_index] using congrArg (fun u : Fin (2 ^ 160) => Core.Address.ofNat u.val) he
 have hsub : ({addressIndex a,addressIndex b} : Finset (Fin (2 ^ 160))) ⊆ Finset.univ := by simp
 have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub (by intro _ _ _; exact Nat.zero_le _)
 have hh' : (s.readMap 101 a).val + (s.readMap 101 b).val ≤ ∑ u : Fin (2 ^ 160), (s.readMap 101 (Core.Address.ofNat u.val)).val := by
   simpa [f,hn,address_of_index] using hh
 exact hh'.trans hi.balances_le_supply

theorem instant_recipient_noWrap {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {s t : ContractState} {v : Unit}
 (hi : ActiveTokenConsistency s 101 103) (hne : user ≠ s.sender)
 (h : IdleCreditVault.requestInstantWithdraw ctx amount user s = .success v t) :
 (s.readMap 101 user).val + amount.val < Core.Uint256.modulus := by
 have hh := two_balances_le_supply hi user s.sender hne
 have hb := instant_burn_checked h
 have hm := hi.supply_lt_word
 change (s.readSlot 103).val < Core.Uint256.modulus at hm
 omega

def activeReceiptBasis (s : ContractState) (u : Address) : Nat :=
 (s.readMap 209 u).val + (s.readMap 210 u).val + (s.readMap 227 u).val +
 (s.readMapChain 219 [u.toNat] 0).val + (s.readMapChain 219 [u.toNat] 2).val

theorem instant_basis_post (s : ContractState) (amount : Uint256) (user u : Address)
 (hb : (s.readMap 210 user).val + amount.val < Core.Uint256.modulus) :
 activeReceiptBasis (instantRequestState s amount user) u =
 if u = user then activeReceiptBasis s u + amount.val else activeReceiptBasis s u := by
 by_cases hu : u = user
 · subst u
   simp [activeReceiptBasis,instantRequestState,ContractState.readMap,ContractState.storageMap,
    ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,
    ContractState.writeMap,ContractState.writeMapChain,ContractState.writeMapUint,mapState]
   have hh := Core.Uint256.addNoWrap hb
   dsimp only [ContractState.readMap,ContractState.storageMap] at hh
   rw [hh]
   omega
 · simp [activeReceiptBasis,instantRequestState,ContractState.readMap,ContractState.storageMap,
    ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,
    ContractState.writeMap,ContractState.writeMapChain,ContractState.writeMapUint,mapState,hu]

theorem instant_balance_post (s : ContractState) (amount : Uint256) (user u : Address) (hne : user ≠ s.sender) :
 (instantRequestState s amount user).readMap 101 u =
 if u = user then EVM.Uint256.add (s.readMap 101 u) amount
 else if u = s.sender then EVM.Uint256.sub (s.readMap 101 u) amount else s.readMap 101 u := by
 by_cases hu : u = user
 · subst u
   simp [instantRequestState,ContractState.readMap,ContractState.storageMap,
    ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapChain,
    ContractState.writeMapUint,mapState,hne]
 · simp [instantRequestState,ContractState.readMap,ContractState.storageMap,
    ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapChain,
    ContractState.writeMapUint,mapState,hu]
   split_ifs <;> simp_all

theorem instant_state_preserves_no_orphans {s : ContractState} {amount : Uint256} {user : Address}
 (hi : ∀ u, activeReceiptBasis s u ≤ (s.readMap 101 u).val)
 (hc : activeReceiptBasis s s.sender = 0) (hne : user ≠ s.sender)
 (hb : (s.readMap 101 user).val + amount.val < Core.Uint256.modulus) :
 ∀ u, activeReceiptBasis (instantRequestState s amount user) u ≤ ((instantRequestState s amount user).readMap 101 u).val := by
 have h210 : (s.readMap 210 user).val ≤ activeReceiptBasis s user := by unfold activeReceiptBasis; omega
 have h210b : (s.readMap 210 user).val + amount.val < Core.Uint256.modulus := by have hh := hi user; omega
 intro u
 rw [instant_basis_post s amount user u h210b,instant_balance_post s amount user u hne]
 by_cases hu : u = user
 · subst u
   simp only [if_true,Core.Uint256.addNoWrap hb]
   have hh := hi user
   omega
 · rw [if_neg hu]
   by_cases hcu : u = s.sender
   · subst u
     simp only [if_neg hu,if_pos rfl,hc]
     exact Nat.zero_le _
   · simpa only [if_neg hu,if_neg hcu] using hi u

theorem instant_success_preserves_no_orphans {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {s t : ContractState} {v : Unit}
 (ht : ActiveTokenConsistency s 101 103)
 (hi : ∀ u, activeReceiptBasis s u ≤ (s.readMap 101 u).val)
 (hc : activeReceiptBasis s s.sender = 0) (hne : user ≠ s.sender)
 (h : IdleCreditVault.requestInstantWithdraw ctx amount user s = .success v t) :
 ∀ u, activeReceiptBasis t u ≤ (t.readMap 101 u).val := by
 have hb := instant_recipient_noWrap ht hne h
 have hs := Steps.requestInstantWithdraw_success ctx amount user (run_success_iff.mpr h)
 rw [hs]
 simpa [activeReceiptBasis,ContractState.readMap,ContractState.storageMap,
  ContractState.readMapChain,ContractState.storageMapChain] using instant_state_preserves_no_orphans hi hc hne hb

theorem initialized_eq_of_flag (s : ContractState) (hi : s.readSlot 231 ≠ 0) : requestInitializedState s = s := by
 simp [requestInitializedState,hi]

theorem instant_slots_post (s : ContractState) (amount : Uint256) (user : Address)
 (hi : s.readSlot 231 ≠ 0) (n : Nat) (hn : n ≠ 212) :
 (instantRequestState s amount user).readSlot n = s.readSlot n := by
 simp [instantRequestState,initialized_eq_of_flag s hi,ContractState.readSlot,ContractState.storage,
  ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapChain,ContractState.writeMapUint,mapState,hn]


theorem strategy_requestInstantWithdraw_preserves_CandidateInvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {v : Unit}
 (hi : CandidateInvD s) (hneUser : user ≠ s.thisAddress)
 (h : IdleCreditVault.requestInstantWithdraw ctx amount user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 have hf := ((strategy_requestInstantWithdraw_protected ctx amount user) a v t trivial h).1
 have hw : ClaimCore.OwnWorld a t := ⟨fun c n => hf.keys _ trivial,fun c k => hf.keys _ trivial⟩
 have ha : Steps.AddrKeep a t := by
   refine ⟨hf.this_eq,hf.sender_eq,?_⟩
   intro k hk
   cases k <;> simp [Steps.IsAddrKey] at hk
   all_goals exact hf.keys _ trivial
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := ClaimCore.exitHop_slot s t _ _ hne hw n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hflag : a.readSlot 231 ≠ 0 := by
   change a.storageWords (.slot 231) ≠ 0
   rw [ClaimCore.enterHop_slot]
   exact hi.1.initialized
 have hj := Steps.requestInstantWithdraw_success ctx amount user (run_success_iff.mpr h)
 have hjsw (k : StorageKey) : t.storageWords k = (instantRequestState a amount user).storageWords k := by rw [hj]
 have hslots (n : Nat) (hn : n ≠ 212) : t.readSlot n = a.readSlot n := by
   change t.storageWords (.slot n) = _
   rw [hjsw]
   exact instant_slots_post a amount user hflag n hn
 have hsp (n : Nat) (hn : n ≠ 212) : out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [hps,← ClaimCore.enterHop_slot s _ _ n]
   exact hslots n hn
 have hapr (u : Address) (o : Nat) : out.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) := by
   rw [hpk _ rfl, Steps.requestInstantWithdraw_frame ctx amount user (run_success_iff.mpr h) _ (by simp [Steps.InstantRequestWrites]),hek _ rfl]
 have hpre (u : Address) : activeReceiptBasis a u = receiptShareBasis s u := by
   unfold activeReceiptBasis receiptShareBasis
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl]
 have hpost (u : Address) : receiptShareBasis out u = activeReceiptBasis t u := by
   unfold receiptShareBasis activeReceiptBasis
   rw [hst]
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl]
 have hpreN : ∀ u, activeReceiptBasis a u ≤ (a.readMap 101 u).val := by
   intro u
   rw [hpre]
   change receiptShareBasis s u ≤ (a.storageWords (.map 101 u)).val
   rw [hek _ rfl]
   exact hi.2.no_orphans u
 have hpreC : activeReceiptBasis a a.sender = 0 := by
   rw [has,hpre]
   exact hi.2.cdo_no_receipts
 have hNo := instant_success_preserves_no_orphans (s := a) (t := t) (tokenConsistency_enterHop hi.1.strategy) hpreN hpreC (by simpa only [has] using hneUser) h
 have hAcct : ActiveInstantAccounting a := by
   intro e
   unfold activeInstantBucket
   dsimp only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl]
   simp_rw [hek (.mapChain 228 _ 0) rfl]
   exact hi.2.instant_epochs e
 have hAcctPost := instant_success_preserves_accounting hAcct h
 have hCpre : ActiveCdoNoReceipts a s.thisAddress := by
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,has] using hpreC
 have hCpost := strategy_requestInstantWithdraw_preserves_ActiveCdoNoReceipts hCpre hneUser h
 have hsupply (tr : Address) (htr : s.thisAddress ≠ tr) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,if_neg htr,Tokens.IdleCDOTranche._totalSupply]
   by_cases ht : tr.toNat = (strategyOf s).toNat
   · rw [ht,hsp 2 (by decide +kernel)]
   · exact ClaimCore.exitHop_contractSlot_other s t _ _ hne hw tr.toNat (Steps.natne htr.symm) ht 2
 refine ⟨strategy_requestInstantWithdraw_preserves_DeployState hi.1 h,⟨?_,?_⟩⟩
 · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
   · unfold EmptyOrCheckpoint Checkpoint
     rw [haa,hsupply _ hi.1.deployment.cdo.ne_aa,hs,hs]
     exact hi.2.aa
   · unfold EmptyOrCheckpoint Checkpoint
     rw [hbb,hsupply _ hi.1.deployment.cdo.ne_bb,hs,hs]
     exact hi.2.bb
   · unfold FeeBound
     rw [hs]
     exact hi.2.fee
   · change (out.storageWords (.contractSlot (strategyOf out).toNat 218)).val =
       ∑ x : Fin (2^160), (if out.storageWords (.scoped (strategyOf out).toNat (.mapChain 219 [(Core.Address.ofNat x.val).toNat] 1)) = out.storageWords (.contractSlot (strategyOf out).toNat 216)
         then (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 219 [(Core.Address.ofNat x.val).toNat] 0))).val else 0)
     simp_rw [hst,hapr,hsp 218 (by decide +kernel),hsp 216 (by decide +kernel)]
     exact hi.2.apr0
   · intro u
     rw [hpost,hst,hpk _ rfl]
     exact hNo u
   · intro e
     change (out.storageWords (.scoped (strategyOf out).toNat (.mapUint 229 e))).val =
       ∑ u : Fin (2^160), (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 228 [(Core.Address.ofNat u.val).toNat,e.val] 0))).val
     simp only [hst]
     rw [hpk (.mapUint 229 e) rfl]
     simp_rw [hpk (.mapChain 228 _ 0) rfl]
     exact hAcctPost e
   · unfold ReserveBound
     rw [hst,htok,hsp _ (by decide +kernel),ClaimCore.exitHop_scoped_other s t _ _ hne hw (tokenOf s).toNat (Steps.natne hi.1.deployment.cdo.ne_tok.symm) (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
     exact hi.2.reserve
 · unfold CdoNoReceipts
   rw [hao.this_eq,hpost]
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] using hCpost

end ParetoCreditVault.Audit.Verity.Source.Invariant.InstantRequestClosure

/- A future APR0 stamp is admitted by CandidateInvD, but new principal then fails
the open-bucket equality. This is a candidate-domain obstruction. Solidity
only stamps the current epoch or zero; the stamp-range exclusion is proved below. -/
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps Steps.Witness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FutureAprRequestCE
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
open scoped BigOperators

def before : ContractState :=
 let s := AprPrepareCE.before.writeSlot IdleCDOEpochVariant.epochEndDate.slot 1000
 let s := s.writeContractSlot strat.toNat 218 0
 Links.writeKey s (.scoped strat.toNat (.mapChain 219 [user.toNat] 1)) 1

def result := (IdleCreditVault.requestWithdraw ctx 1 user 1).run (before.enterHop cdo strat)
def activeAfter := match result with | .success _ t => t | .revert _ t => t
def after := before.exitHop activeAfter cdo strat

theorem succeeds : okB result = true := by decide +kernel

theorem strategy_words (k : StorageKey) (hk : k ≠ .mapChain 219 [user.toNat] 1) :
 before.storageWords (.scoped strat.toNat k) = AprPrepareCE.before.storageWords (.scoped strat.toNat k) := by
 have hs : strat.toNat = 3 := by decide +kernel
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,hs,hk]

theorem strategy_slots (n : Nat) (hn : n ≠ 218) :
 before.storageWords (.contractSlot strat.toNat n) = AprPrepareCE.before.storageWords (.contractSlot strat.toNat n) := by
 have hs : strat.toNat = 3 := by decide +kernel
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,hs,hn,ne_comm]

theorem underlying_words (k : StorageKey) :
 before.storageWords (.scoped tok.toNat k) = AprPrepareCE.before.storageWords (.scoped tok.toNat k) := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,hs,ht]

theorem before_deploy : DeployState before := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · constructor
   · constructor <;> decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
 · have ht : tokenOf before = tok := by decide +kernel
   have ho : tokenOf AprPrepareCE.before = tok := by decide +kernel
   rw [ht]
   constructor
   · have hh : before.storageWords (.contractSlot tok.toNat 2) = AprPrepareCE.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
     simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,underlying_words,ho,hh] using AprPrepareCE.before_deploy.underlying.balances_le_supply
   · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
 · have ht : strategyOf before = strat := by decide +kernel
   have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
   rw [ht]
   constructor
   · have hb (u : Address) := strategy_words (.map 101 u) (by simp)
     have hp := strategy_slots 103 (by decide +kernel)
     simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,hb,hp,ho] using AprPrepareCE.before_deploy.strategy.balances_le_supply
   · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
 · unfold RecoveryInitialized; decide +kernel
 · constructor <;> decide +kernel

theorem before_principal (u : Address) :
 before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = if u = user then 200 else 0 := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 have hc : cdo.toNat = 7 := by decide +kernel
 have ha : aa.toNat = 1 := by decide +kernel
 have hb : bb.toNat = 2 := by decide +kernel
 have hu : u.toNat = user.toNat ↔ u = user := ⟨Core.Address.toNat_injective _ _,fun h => congrArg Core.Address.toNat h⟩
 simp [before,AprPrepareCE.before,LegacyReset.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
   Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
   ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hs,ht,hc,ha,hb,hu]

theorem before_open_zero (u : Address) : openAPR0Principal before u = 0 := by
 have hn : strategyOf before = strat := by decide +kernel
 unfold openAPR0Principal
 rw [hn,before_principal]
 by_cases hu : u = user
 · subst u; decide +kernel
 · simp [hu]

theorem basis_same (u : Address) : receiptShareBasis before u = receiptShareBasis AprPrepareCE.before u := by
 have hn : strategyOf before = strat := by decide +kernel
 have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
 unfold receiptShareBasis
 rw [hn,ho,strategy_words _ (by simp),strategy_words _ (by simp),strategy_words _ (by simp),strategy_words _ (by simp),strategy_words _ (by simp)]

theorem before_inv : CandidateInv' before := by
 have hn : strategyOf before = strat := by decide +kernel
 have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
 refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
 · right; unfold Checkpoint; decide +kernel
 · left; decide +kernel
 · unfold FeeBound; decide +kernel
 · unfold OpenAPR0Accounting
   simp_rw [before_open_zero]
   simp only [Finset.sum_const_zero]
   decide +kernel
 · intro u
   rw [basis_same,hn,strategy_words _ (by simp)]
   simpa only [ho] using AprPrepareCE.before_inv.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   rw [hn,strategy_words _ (by simp)]
   simp_rw [strategy_words (.mapChain 228 _ 0) (by simp)]
   exact AprPrepareCE.before_inv.instant_epochs e
 · unfold ReserveBound; decide +kernel
 · unfold CdoNoReceipts
   have hc : before.thisAddress = AprPrepareCE.before.thisAddress := by decide +kernel
   rw [hc,basis_same]
   exact AprPrepareCE.before_inv.cdo_no_receipts

theorem before_CandidateInvD : CandidateInvD before := ⟨before_deploy,before_inv⟩
attribute [local irreducible] after activeAfter

theorem actual_success : ∃ v, IdleCreditVault.requestWithdraw ctx 1 user 1
 (before.enterHop before.thisAddress (strategyOf before)) = .success v activeAfter := by
 obtain ⟨v,t,h⟩ := ok_of_okB succeeds
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 have ht : activeAfter = t := by simp [activeAfter,h]
 exact ⟨v,by simpa only [hc,hs,ht] using run_success_iff.mp h⟩

theorem user_open_zero : openAPR0Principal after user = 0 := by decide +kernel
theorem aggregate : after.storageWords (.contractSlot strat.toNat 218) = 1 := by decide +kernel

theorem principal_other_zero (u : Address) (hu : u ≠ user) :
 after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
 obtain ⟨v,h⟩ := actual_success
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 rw [hc,hs] at h
 have hne : cdo.toNat ≠ strat.toNat := by decide +kernel
 have hun : u.toNat ≠ user.toNat := fun he => hu (Core.Address.toNat_injective _ _ he)
 have hf := Steps.strategy_requestWithdraw_frame (Steps.pareto_refines cdo strat tok) 1 user 1
   (by rfl : (before.enterHop cdo strat).sender = cdo) (by decide +kernel : (before.enterHop cdo strat).thisAddress ≠ cdo)
   (run_success_iff.mpr h) (.mapChain 219 [u.toNat] 0) (by simp [Steps.StrategyRequestWrites,hun])
 rw [show after = before.exitHop activeAfter cdo strat from by unfold after; rfl,
   ClaimCore.exitHop_scoped_callee before activeAfter cdo strat hne _ rfl,hf,
   ClaimCore.enterHop_plainNonSlot before cdo strat _ rfl,before_principal]
 simp [hu]

theorem open_principal_zero (u : Address) : openAPR0Principal after u = 0 := by
 by_cases hu : u = user
 · subst u; exact user_open_zero
 · have hn : strategyOf after = strat := by decide +kernel
   unfold openAPR0Principal
   rw [hn,principal_other_zero u hu]
   split <;> rfl

theorem after_not_apr0 : ¬ OpenAPR0Accounting after := by
 intro h
 have hn : strategyOf after = strat := by decide +kernel
 simp only [OpenAPR0Accounting,hn,IdleCreditVault.apr0TotalPrincipal] at h
 simp_rw [open_principal_zero] at h
 rw [aggregate] at h
 simp at h

theorem after_deploy : DeployState after := by
 obtain ⟨v,h⟩ := actual_success
 have hd := strategy_requestWithdraw_preserves_DeployState before_deploy h
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 simpa only [after,hc,hs] using hd

end ParetoCreditVault.Audit.Verity.Source.Invariant.FutureAprRequestCE

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CollectionClosure
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem xfer_receiver_increases (m : Address → Uint256) (src dst : Address) (amount : Uint256)
 (supply : Nat) (hi : (∑ u : Fin (2^160), (m (Core.Address.ofNat u.val)).val) ≤ supply)
 (hS : supply < Core.Uint256.modulus) (hb : amount.val ≤ (m src).val) (hd : src ≠ dst) :
 (ClaimCore.xferMap m src dst amount dst).val = (m dst).val + amount.val := by
 let f : Fin (2^160) → Nat := fun u => (m (Core.Address.ofNat u.val)).val
 let debited := Function.update f (addressIndex src) (f (addressIndex src) - amount.val)
 have hb' : amount.val ≤ f (addressIndex src) := by simpa [f,address_of_index] using hb
 have hs := balanceSum_update_delta f (addressIndex src) (f (addressIndex src)-amount.val)
 have hsum : (∑ u, debited u)+amount.val = ∑ u,f u := by
   dsimp only [debited]
   omega
 have hidx : addressIndex dst ≠ addressIndex src := by
   intro he
   have ha := congrArg (fun i : Fin (2^160) => Core.Address.ofNat i.val) he
   exact hd (by simpa only [address_of_index] using ha.symm)
 have hdst := Finset.single_le_sum (s := Finset.univ) (f := debited)
   (fun _ _ => Nat.zero_le _) (Finset.mem_univ (addressIndex dst))
 have hv : debited (addressIndex dst) = (m dst).val := by
   simp [debited,f,Function.update_of_ne hidx,address_of_index]
 rw [hv] at hdst
 have hw : (m dst).val+amount.val < Core.Uint256.modulus := by
   change (∑ u,f u) ≤ supply at hi
   omega
 simp only [ClaimCore.xferMap,if_pos rfl,if_neg hd.symm]
 exact Core.Uint256.addNoWrap hw

/-- A component composition lemma for token inflows which frame strategy
receipt accounting, caller slots and physical tranche supplies. -/
theorem CandidateInvD_of_inflow_frame {s t : ContractState} (hi : CandidateInvD s) (hd : DeployState t)
 (hc : t.thisAddress = s.thisAddress)
 (hst : strategyOf t = strategyOf s) (htok : tokenOf t = tokenOf s)
 (haa : aaOf t = aaOf s) (hbb : bbOf t = bbOf s)
 (hslots : ∀ n, t.readSlot n = s.readSlot n)
 (hsupply : ∀ tr, Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr)
 (hss : ∀ n, n ≠ 211 → n ≠ 212 → t.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n))
 (hsm : ∀ k, k.isPlainNonSlot = true → (∀ e, k ≠ .mapUint 230 e) → t.storageWords (.scoped (strategyOf s).toNat k) = s.storageWords (.scoped (strategyOf s).toNat k))
 (hbal : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val) : CandidateInvD t := by
 have hmc (n : Nat) (ks : List Nat) (o : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) =
     s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
   hsm _ rfl (by intro e; simp)
 have hb (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
   unfold receiptShareBasis
   rw [hst,hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp)]
 refine ⟨hd,⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩⟩
 · unfold EmptyOrCheckpoint Checkpoint
   rw [haa,hsupply,hslots,hslots]
   exact hi.2.aa
 · unfold EmptyOrCheckpoint Checkpoint
   rw [hbb,hsupply,hslots,hslots]
   exact hi.2.bb
 · unfold FeeBound
   rw [hslots]
   exact hi.2.fee
 · change (t.storageWords (.contractSlot (strategyOf t).toNat 218)).val =
     ∑ x : Fin (2^160), (if t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [(Core.Address.ofNat x.val).toNat] 1)) = t.storageWords (.contractSlot (strategyOf t).toNat 216)
       then (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [(Core.Address.ofNat x.val).toNat] 0))).val else 0)
   simp_rw [hst,hmc,hss 218 (by decide +kernel) (by decide +kernel),hss 216 (by decide +kernel) (by decide +kernel)]
   exact hi.2.apr0
 · intro u
   rw [hb,hst,hsm _ rfl (by intro e; simp)]
   exact hi.2.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   simp only [hst]
   rw [hsm _ rfl (by intro e; simp)]
   simp_rw [hmc]
   exact hi.2.instant_epochs e
 · unfold ReserveBound
   simp only [IdleCreditVault.defaultRecoveryReserve,Tokens.ERC20._balances]
   rw [hst,htok,hss 222 (by decide +kernel) (by decide +kernel)]
   exact Nat.le_trans hi.2.reserve hbal
 · unfold CdoNoReceipts
   rw [hc,hb]
   exact hi.2.cdo_no_receipts
theorem instant_collect_transfer {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} {v : Unit} (hz : amount ≠ 0)
 (hne : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount s = .success v t) :
 ∃ b : ContractState, b = s.writeSlot 212 (s.readSlot 212 - amount) ∧
 amount ≤ ClaimCore.ubal b (b.readAddrSlot 204) (b.readAddrSlot 205) ∧
 ClaimCore.TokenHop b t (b.readAddrSlot 204)
   (ClaimCore.xferMap (ClaimCore.ubal b (b.readAddrSlot 204)) (b.readAddrSlot 205) b.thisAddress amount)
   (fun a d => if a = b.readAddrSlot 205 ∧ d = b.thisAddress ∧ ClaimCore.uallow b (b.readAddrSlot 204) (b.readAddrSlot 205) b.thisAddress ≠ Tokens.ERC20.MAX_UINT256
     then EVM.Uint256.sub (ClaimCore.uallow b (b.readAddrSlot 204) (b.readAddrSlot 205) b.thisAddress) amount
     else ClaimCore.uallow b (b.readAddrSlot 204) a d) := by
 simp only [IdleCreditVault.collectInstantWithdrawFunds,bind_assoc_c,pure_bind_c] at h
 peel auth e0 hAuth
 obtain ⟨rfl,_⟩ := request_onlyCDO_state hAuth
 simp only [hz,beq_iff_eq,if_false] at h
 peel pending e1 hPending
 obtain ⟨rfl,rfl⟩ := getStorage_inv hPending
 peel next e2 hSub
 obtain ⟨hs,rfl⟩ := subU_success.mp hSub
 obtain rfl := request_sub_value hs
 peel ignored e3 hWrite
 obtain rfl := setStorage_inv hWrite
 peel tok e4 hTok
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hTok
 peel cdo e5 hCdo
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hCdo
 peel self e6 hSelf
 obtain ⟨rfl,rfl⟩ := contractAddress_inv hSelf
 have ht := ClaimCore.safeTransferFrom_spec (by
   simpa [IdleCreditVault.pendingInstantWithdraws,IdleCreditVault.underlyingToken,
     ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeSlot] using hne) h
 refine ⟨_,rfl,ht.1,ht.2.2.2.2⟩
theorem exitHop_slot_of_caller_frame (s t : ContractState) (A B : Address)
 (hne : A.toNat ≠ B.toNat)
 (hc : ∀ n, t.storageWords (.contractSlot A.toNat n) = (s.enterHop A B).storageWords (.contractSlot A.toNat n))
 (n : Nat) : (s.exitHop t A B).readSlot n = s.readSlot n := by
 have hh := hc n
 change (s.exitHop t A B).storageWords (.slot n) = s.storageWords (.slot n)
 simp only [ContractState.exitHop,ContractState.switchSlotWorld,ContractState.withStorageWords] at hh ⊢
 rw [hh]
 simp [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,hne]

theorem exitHop_scoped_third (s t : ContractState) (A B : Address) (c : Nat)
 (hA : c ≠ A.toNat) (hB : c ≠ B.toNat) (k : StorageKey) :
 (s.exitHop t A B).storageWords (.scoped c k) = t.storageWords (.scoped c k) := by
 simp [ContractState.exitHop,ContractState.switchSlotWorld,ContractState.withStorageWords,hA,hB]

theorem exitHop_contractSlot_third (s t : ContractState) (A B : Address) (c : Nat)
 (hA : c ≠ A.toNat) (hB : c ≠ B.toNat) (n : Nat) :
 (s.exitHop t A B).storageWords (.contractSlot c n) = t.storageWords (.contractSlot c n) := by
 simp [ContractState.exitHop,ContractState.switchSlotWorld,ContractState.withStorageWords,hA,hB]

theorem instant_collection_frames {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} {v : Unit} (hi : CandidateInvD s) (hz : amount ≠ 0)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ∃ b : ContractState, b = (s.enterHop s.thisAddress (strategyOf s)).writeSlot 212
     ((s.enterHop s.thisAddress (strategyOf s)).readSlot 212-amount) ∧
 Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t ∧
 (∀ n, n ≠ 212 → t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n) ∧
 (∀ k, k.isPlainNonSlot = true → t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k) ∧
 (∀ n, t.storageWords (.contractSlot s.thisAddress.toNat n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot s.thisAddress.toNat n)) ∧
 (∀ c n, c ≠ (strategyOf s).toNat → t.storageWords (.contractSlot c n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot c n)) ∧
 (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 have wi := strategyTokenState_enter hi.1
 have hn : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 obtain ⟨b,hbase,hamount,hf⟩ := instant_collect_transfer hz hn h
 have hbs (n : Nat) (h212 : n ≠ 212) : b.readSlot n = a.readSlot n := by
   rw [hbase]
   simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,h212]
 have hbm (k : StorageKey) (hk : k.isPlainNonSlot = true) : b.storageWords k = a.storageWords k := by
   rw [hbase]
   have hh : k ≠ .slot 212 := by intro he; subst k; cases hk
   simp [ContractState.writeSlot,hh]
 have hbc (c n : Nat) : b.storageWords (.contractSlot c n) = a.storageWords (.contractSlot c n) := by
   rw [hbase]; simp [ContractState.writeSlot]
 have hbk (c : Nat) (k : StorageKey) : b.storageWords (.scoped c k) = a.storageWords (.scoped c k) := by
   rw [hbase]; simp [ContractState.writeSlot]
 have hbt : b.thisAddress = strategyOf s := by rw [hbase]; exact wi.this_eq
 have hba (n : Nat) : b.readAddrSlot n = a.readAddrSlot n := by
   rw [hbase]; simp [ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeSlot]
 have htok : b.readAddrSlot 204 = tokenOf s := (hba 204).trans wi.underlying_eq
 have hcdo : b.readAddrSlot 205 = s.thisAddress := (hba 205).trans wi.cdo_eq
 have hbkeep : Steps.AddrKeep a b := by
   refine ⟨?_,?_,?_⟩
   · rw [hbase]; rfl
   · rw [hbase]; rfl
   · intro k hk
     rw [hbase]
     cases k <;> simp [Steps.IsAddrKey] at hk
     all_goals simp [ContractState.writeSlot]
 have htkeep := hbkeep.trans (tokenHop_addrKeep hf)
 have hu : TokenConsistency b (tokenOf s) 0 2 := by
   constructor
   · simpa only [hbc,hbk,wi.underlying_eq] using wi.underlying.balances_le_supply
   · exact (b.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
 have hab : amount.val ≤ (ClaimCore.ubal b (tokenOf s) s.thisAddress).val := by
   simpa only [htok,hcdo,Core.Uint256.le_def] using hamount
 have hp := xfer_receiver_increases (ClaimCore.ubal b (tokenOf s)) s.thisAddress (strategyOf s)
   amount (b.storageWords (.contractSlot (tokenOf s).toNat 2)).val hu.balances_le_supply
   hu.supply_lt_word hab hi.1.deployment.cdo.ne_strat
 refine ⟨b,hbase,htkeep,?_,?_,?_,?_,?_⟩
 · intro n hh
   change t.storageWords (.slot n) = _
   rw [hf.hslot]
   exact hbs n hh
 · intro k hk
   rw [hf.hplain k hk,hbm k hk]
 · intro n
   rw [hf.hoc _ _ (by rw [hbt]; exact Steps.natne hi.1.deployment.cdo.ne_strat)
     (by rw [htok]; exact Steps.natne hi.1.deployment.cdo.ne_tok),hbc]
 · intro c n hc
   by_cases he : c = (tokenOf s).toNat
   · rw [he,← htok,hf.htc,hbc]
   · rw [hf.hoc _ _ (by simpa only [hbt] using hc) (by simpa only [htok] using he),hbc]
 · have he := hf.hbal (strategyOf s)
   rw [htok,hcdo,hbt] at he
   change _ ≤ (ClaimCore.ubal t (tokenOf s) (strategyOf s)).val
   rw [he,hp]
   have hold : ClaimCore.ubal b (tokenOf s) (strategyOf s) = s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) := by
     unfold ClaimCore.ubal
     rw [hbk]
     simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot]
   rw [hold]
   omega
theorem CandidateInvD_of_collection_effect {s t : ContractState} (hi : CandidateInvD s)
 (hd : DeployState (s.exitHop t s.thisAddress (strategyOf s)))
 (ha : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t)
 (hs : ∀ n,n ≠ 211 → n ≠ 212 → t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n)
 (hm : ∀ k,k.isPlainNonSlot = true → (∀ e,k ≠ .mapUint 230 e) → t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k)
 (hc : ∀ n,t.storageWords (.contractSlot s.thisAddress.toNat n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot s.thisAddress.toNat n))
 (hother : ∀ c n,c ≠ (strategyOf s).toNat → t.storageWords (.contractSlot c n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot c n))
 (hbal : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
     (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val) :
 CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hslots (n : Nat) : out.readSlot n = s.readSlot n := exitHop_slot_of_caller_frame s t _ _ hne hc n
 have hss (n : Nat) (h211 : n ≠ 211) (hn : n ≠ 212) :
   out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [ClaimCore.exitHop_contractSlot_callee s t _ _ hne n,← ClaimCore.enterHop_slot s _ _ n]
   exact hs n h211 hn
 have hsm (k : StorageKey) (hk : k.isPlainNonSlot = true) (h230 : ∀ e,k ≠ .mapUint 230 e) :
   out.storageWords (.scoped (strategyOf s).toNat k) = s.storageWords (.scoped (strategyOf s).toNat k) := by
   rw [ClaimCore.exitHop_scoped_callee s t _ _ hne k hk,hm k hk h230,ClaimCore.enterHop_plainNonSlot s _ _ k hk]
 have hsupply (tr : Address) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,Tokens.IdleCDOTranche._totalSupply]
   by_cases hct : s.thisAddress = tr
   · subst tr
     simp only [if_pos rfl]
     exact hslots 2
   · rw [if_neg hct,if_neg hct]
     by_cases htr : tr.toNat = (strategyOf s).toNat
     · rw [htr,hss 2 (by decide +kernel) (by decide +kernel)]
     · rw [exitHop_contractSlot_third s t _ _ tr.toNat (Steps.natne (Ne.symm hct)) htr 2,hother _ _ htr]
       simp [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
         Steps.natne (Ne.symm hct),htr]
 have hback : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (out.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
   rw [exitHop_scoped_third s t _ _ (tokenOf s).toNat (Steps.natne hi.1.deployment.cdo.ne_tok.symm)
     (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
   exact hbal
 exact CandidateInvD_of_inflow_frame hi hd
   hao.this_eq hst htok haa hbb hslots hsupply hss hsm hback
theorem strategy_collectInstantWithdrawFunds_preserves_CandidateInvD_nonzero {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
 (hi : CandidateInvD s) (hz : amount ≠ 0)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ := instant_collection_frames hi hz h
 exact CandidateInvD_of_collection_effect hi (strategy_collectInstantWithdrawFunds_preserves_DeployState hi.1 h)
   ha (fun n _ hn => hs n hn) (fun k hk _ => hm k hk) hc hother hbal

theorem instant_collect_zero {s t : ContractState} {ctx : Contracts.ExecutableCallContext} {v : Unit}
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx 0 s = .success v t) : t = s := by
 simp only [IdleCreditVault.collectInstantWithdrawFunds,bind_assoc_c,pure_bind_c] at h
 peel auth e0 hAuth
 obtain ⟨rfl,_⟩ := request_onlyCDO_state hAuth
 simp only [beq_self_eq_true,if_true] at h
 obtain ⟨_,rfl⟩ := pure_success.mp h
 rfl

theorem strategy_collectInstantWithdrawFunds_preserves_CandidateInvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
 (hi : CandidateInvD s)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 by_cases hz : amount = 0
 · subst amount
   rw [instant_collect_zero h]
   apply CandidateInvD_of_collection_effect hi
   · simpa only [instant_collect_zero h] using strategy_collectInstantWithdrawFunds_preserves_DeployState hi.1 h
   · exact Steps.AddrKeep.refl _
   · intro n _ _; rfl
   · intro k _ _; rfl
   · intro n; rfl
   · intro c n _; rfl
   · simp [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot]
 · exact strategy_collectInstantWithdrawFunds_preserves_CandidateInvD_nonzero hi hz h
theorem tokenHop_zero (s : ContractState) (tok src dst : Address) :
 ClaimCore.TokenHop s s tok (ClaimCore.xferMap (ClaimCore.ubal s tok) src dst 0)
   (fun a d => if a = src ∧ d = s.thisAddress ∧ ClaimCore.uallow s tok src s.thisAddress ≠ Tokens.ERC20.MAX_UINT256
     then EVM.Uint256.sub (ClaimCore.uallow s tok src s.thisAddress) 0 else ClaimCore.uallow s tok a d) := by
 have hsub : ∀ x : Uint256,EVM.Uint256.sub x 0 = x := fun x => Core.Uint256.sub_zero x
 have hadd : ∀ x : Uint256,EVM.Uint256.add x 0 = x := fun x => Core.Uint256.add_zero x
 refine ⟨fun _ => rfl,fun _ _ => rfl,rfl,rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,
   fun _ => rfl,fun _ _ _ => rfl,?_,?_⟩
 · intro a
   simp only [ClaimCore.xferMap,hsub,hadd]
   split_ifs <;> simp_all
 · intro a d
   simp only [hsub]
   split_ifs <;> simp_all

theorem loss_collect_transfer_spec {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} (hne : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (h : Steps.lossCollectTransfer ctx amount s = .success () t) :
 amount ≤ ClaimCore.ubal s (s.readAddrSlot 204) (s.readAddrSlot 205) ∧
 ClaimCore.TokenHop s t (s.readAddrSlot 204)
   (ClaimCore.xferMap (ClaimCore.ubal s (s.readAddrSlot 204)) (s.readAddrSlot 205) s.thisAddress amount)
   (fun a d => if a = s.readAddrSlot 205 ∧ d = s.thisAddress ∧ ClaimCore.uallow s (s.readAddrSlot 204) (s.readAddrSlot 205) s.thisAddress ≠ Tokens.ERC20.MAX_UINT256
     then EVM.Uint256.sub (ClaimCore.uallow s (s.readAddrSlot 204) (s.readAddrSlot 205) s.thisAddress) amount
     else ClaimCore.uallow s (s.readAddrSlot 204) a d) := by
 by_cases hz : amount = 0
 · subst amount
   unfold Steps.lossCollectTransfer at h
   simp only [bne_self_eq_false,Bool.false_eq_true,if_false] at h
   obtain ⟨_,rfl⟩ := pure_success.mp h
   refine ⟨?_,tokenHop_zero _ _ _ _⟩
   change (0 : Uint256).val ≤ _
   exact Nat.zero_le _
 ·
   unfold Steps.lossCollectTransfer at h
   simp only [bne_iff_ne] at h
   rw [if_pos hz] at h
   peel tok e1 hTok
   obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hTok
   peel cdo e2 hCdo
   obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hCdo
   peel self e3 hSelf
   obtain ⟨rfl,rfl⟩ := contractAddress_inv hSelf
   have ht := ClaimCore.safeTransferFrom_spec hne h
   exact ⟨ht.1,ht.2.2.2.2⟩

theorem normal_collect_transfer {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} {v : Unit}
 (hne : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success v t) :
 ∃ b : ContractState,b = Steps.lossCollectBasisState s amount ∧
 amount ≤ ClaimCore.ubal b (b.readAddrSlot 204) (b.readAddrSlot 205) ∧
 ClaimCore.TokenHop b t (b.readAddrSlot 204)
   (ClaimCore.xferMap (ClaimCore.ubal b (b.readAddrSlot 204)) (b.readAddrSlot 205) b.thisAddress amount)
   (fun a d => if a = b.readAddrSlot 205 ∧ d = b.thisAddress ∧ ClaimCore.uallow b (b.readAddrSlot 204) (b.readAddrSlot 205) b.thisAddress ≠ Tokens.ERC20.MAX_UINT256
     then EVM.Uint256.sub (ClaimCore.uallow b (b.readAddrSlot 204) (b.readAddrSlot 205) b.thisAddress) amount
     else ClaimCore.uallow b (b.readAddrSlot 204) a d) := by
 cases v
 rw [Steps.lossCollect_cps_segments] at h
 peel auth s1 hAuth
 have he := Steps.stopEpoch_onlyCdo_state _ _ _ hAuth
 subst s1
 peel basis s2 hBasis
 obtain ⟨hb,hs2⟩ := getStorage_inv hBasis
 subst s2
 subst basis
 obtain ⟨b,hb,htransfer⟩ := Steps.lossCollectBasisCps_success h
 have hn : b.thisAddress.toNat ≠ (b.readAddrSlot 204).toNat := by
   rw [hb]
   simp only [Steps.lossCollectBasisState]
   split <;> simpa [Steps.lossRecoveryCommitState,ContractState.readAddrSlot,ContractState.storageAddr,
     ContractState.writeSlot,ContractState.writeMapUint] using hne
 have ht := loss_collect_transfer_spec hn htransfer
 exact ⟨b,hb,ht.1,ht.2⟩
theorem normal_collection_frames {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} {v : Unit} (hi : CandidateInvD s)
 (h : IdleCreditVault.collectWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ∃ b : ContractState,b = Steps.lossCollectBasisState (s.enterHop s.thisAddress (strategyOf s)) amount ∧
 Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t ∧
 (∀ n, n ≠ 211 → t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n) ∧
 (∀ k, k.isPlainNonSlot = true → (∀ e,k ≠ .mapUint 230 e) → t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k) ∧
 (∀ n, t.storageWords (.contractSlot s.thisAddress.toNat n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot s.thisAddress.toNat n)) ∧
 (∀ c n, c ≠ (strategyOf s).toNat → t.storageWords (.contractSlot c n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot c n)) ∧
 (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 have wi := strategyTokenState_enter hi.1
 have hn : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 obtain ⟨b,hbase,hamount,hf⟩ := normal_collect_transfer hn h
 have hbs (n : Nat) (h211 : n ≠ 211) : b.readSlot n = a.readSlot n := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,IdleCreditVault.pendingWithdraws,
     ContractState.readSlot,ContractState.storage,ContractState.writeSlot,ContractState.writeMapUint,h211]
 have hbm (k : StorageKey) (hk : k.isPlainNonSlot = true) (h230 : ∀ e,k ≠ .mapUint 230 e) : b.storageWords k = a.storageWords k := by
   have hh : k ≠ .slot 211 := by intro he; subst k; cases hk
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,IdleCreditVault.pendingWithdraws,
     IdleCreditVault.lossRecoveryPriceByEpoch,ContractState.writeSlot,ContractState.writeMapUint,hh,h230]
 have hbc (c n : Nat) : b.storageWords (.contractSlot c n) = a.storageWords (.contractSlot c n) := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,ContractState.writeSlot,ContractState.writeMapUint]
 have hbk (c : Nat) (k : StorageKey) : b.storageWords (.scoped c k) = a.storageWords (.scoped c k) := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,ContractState.writeSlot,ContractState.writeMapUint]
 have hbt : b.thisAddress = strategyOf s := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simpa [Steps.lossRecoveryCommitState] using wi.this_eq
 have hba (n : Nat) : b.readAddrSlot n = a.readAddrSlot n := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,ContractState.readAddrSlot,ContractState.storageAddr,
     ContractState.writeSlot,ContractState.writeMapUint]
 have htok : b.readAddrSlot 204 = tokenOf s := (hba 204).trans wi.underlying_eq
 have hcdo : b.readAddrSlot 205 = s.thisAddress := (hba 205).trans wi.cdo_eq
 have hbkeep : Steps.AddrKeep a b := by
   refine ⟨?_,?_,?_⟩
   · rw [hbase]; dsimp only [Steps.lossCollectBasisState]; split <;> rfl
   · rw [hbase]; dsimp only [Steps.lossCollectBasisState]; split <;> rfl
   · intro k hk
     rw [hbase]
     cases k <;> simp [Steps.IsAddrKey] at hk
     all_goals dsimp only [Steps.lossCollectBasisState]
     all_goals split <;> simp [Steps.lossRecoveryCommitState,ContractState.writeSlot,ContractState.writeMapUint]
 have htkeep := hbkeep.trans (tokenHop_addrKeep hf)
 have hu : TokenConsistency b (tokenOf s) 0 2 := by
   constructor
   · simpa only [hbc,hbk,wi.underlying_eq] using wi.underlying.balances_le_supply
   · exact (b.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
 have hab : amount.val ≤ (ClaimCore.ubal b (tokenOf s) s.thisAddress).val := by
   simpa only [htok,hcdo,Core.Uint256.le_def] using hamount
 have hp := xfer_receiver_increases (ClaimCore.ubal b (tokenOf s)) s.thisAddress (strategyOf s)
   amount (b.storageWords (.contractSlot (tokenOf s).toNat 2)).val hu.balances_le_supply
   hu.supply_lt_word hab hi.1.deployment.cdo.ne_strat
 refine ⟨b,hbase,htkeep,?_,?_,?_,?_,?_⟩
 · intro n hh
   change t.storageWords (.slot n) = _
   rw [hf.hslot]
   exact hbs n hh
 · intro k hk h230
   rw [hf.hplain k hk,hbm k hk h230]
 · intro n
   rw [hf.hoc _ _ (by rw [hbt]; exact Steps.natne hi.1.deployment.cdo.ne_strat)
     (by rw [htok]; exact Steps.natne hi.1.deployment.cdo.ne_tok),hbc]
 · intro c n hc
   by_cases he : c = (tokenOf s).toNat
   · rw [he,← htok,hf.htc,hbc]
   · rw [hf.hoc _ _ (by simpa only [hbt] using hc) (by simpa only [htok] using he),hbc]
 · have he := hf.hbal (strategyOf s)
   rw [htok,hcdo,hbt] at he
   change _ ≤ (ClaimCore.ubal t (tokenOf s) (strategyOf s)).val
   rw [he,hp]
   have hold : ClaimCore.ubal b (tokenOf s) (strategyOf s) = s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) := by
     unfold ClaimCore.ubal
     rw [hbk]
     simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot]
   rw [hold]
   omega

theorem strategy_collectWithdrawFunds_preserves_CandidateInvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
 (hi : CandidateInvD s)
 (h : IdleCreditVault.collectWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ := normal_collection_frames hi h
 exact CandidateInvD_of_collection_effect hi (strategy_collectWithdrawFunds_preserves_DeployState hi.1 h)
   ha (fun n hn _ => hs n hn) hm hc hother hbal
end ParetoCreditVault.Audit.Verity.Source.Invariant.CollectionClosure

/- Full generated instant-claim closure, including default recovery and funded payment. -/
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InstantClaimClosure
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem default_instant_basis_bound {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {user : Address} {v : Uint256}
 (h : IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user s = .success v t) :
 Steps.defaultInstantBasis s user ≤ s.readMap 210 user := by
 simp only [IdleCreditVault._claimDefaultedInstantWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel epoch q1 hEpoch
 obtain ⟨rfl,rfl⟩ := getStorage_inv hEpoch
 peel basis q2 hBasis
 obtain ⟨rfl,rfl⟩ := request_getMappingN hBasis
 split at h
 · simp_all [Steps.defaultInstantBasis,IdleCreditVault.defaultRecoveryEpoch,
     IdleCreditVault.instantWithdrawsRequestsByEpoch,IdleCreditVault.ZERO,
     ContractState.readMapChain,ContractState.storageMapChain,Core.Uint256.le_def]
 · peel cleared q3 hClear
   obtain rfl := request_setMappingN hClear
   peel aggregate q4 hAggregate
   obtain ⟨rfl,rfl⟩ := getMapping_inv hAggregate
   peel remaining q5 hSub
   obtain ⟨hs,_⟩ := subU_success.mp hSub
   have hb := Steps.checkedSub_bound hs
   simpa [Steps.defaultInstantBasis,IdleCreditVault.defaultRecoveryEpoch,
     IdleCreditVault.instantWithdrawsRequestsByEpoch,IdleCreditVault.instantWithdrawsRequests,
     ContractState.readMapChain,ContractState.storageMapChain,ContractState.readMap,
     ContractState.storageMap,ContractState.writeMapChain] using hb
theorem funded_preserves_no_orphans {s t : ContractState} {user : Address}
 (hf : Steps.InstantFundedPost s t user)
 (hi : ∀ u, InstantRequestClosure.activeReceiptBasis s u ≤ (s.readMap 101 u).val) :
 ∀ u, InstantRequestClosure.activeReceiptBasis t u ≤ (t.readMap 101 u).val := by
 intro u
 have hl (k : StorageKey) (hk : ClaimCore.IsPlain k) := Steps.instantFundedPost_local hf k hk
 have hb : (s.readMap 210 user).val ≤ (s.readMap 101 user).val := by
  have hh := hi user
  unfold InstantRequestClosure.activeReceiptBasis at hh
  omega
 by_cases hu : u = user
 · subst u
   have hn := Core.Uint256.subNoWrap hb
   have hh := hi user
   simp only [InstantRequestClosure.activeReceiptBasis,ContractState.readMap,
    ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hl _ (Or.inr rfl),hl _ (Or.inr rfl),hl _ (Or.inr rfl),
    hl _ (Or.inr rfl),hl _ (Or.inr rfl),hl _ (Or.inr rfl)]
   simp only [Steps.instantFundedWords]
   simp
   simp only [InstantRequestClosure.activeReceiptBasis,ContractState.readMap,
    ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] at hh hn
   dsimp only [ContractState.readMap,ContractState.storageMap,
    ContractState.readMapChain,ContractState.storageMapChain] at *
   change _ ≤ (Core.Uint256.sub (s.storageWords (.map 101 user))
    (s.storageWords (.map 210 user))).val
   rw [hn]
   omega
 · have hh := hi u
   simp only [InstantRequestClosure.activeReceiptBasis,ContractState.readMap,
    ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hl _ (Or.inr rfl),hl _ (Or.inr rfl),hl _ (Or.inr rfl),
    hl _ (Or.inr rfl),hl _ (Or.inr rfl),hl _ (Or.inr rfl)]
   simpa [Steps.instantFundedWords,hu,InstantRequestClosure.activeReceiptBasis,
    ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,
    ContractState.storageMapChain] using hh
theorem default_preserves_no_orphans {s t : ContractState} {user : Address} {basis : Uint256}
 (hf : Steps.DefaultInstantClaimPost s t user basis)
 (hb : (Steps.defaultInstantBasis s user).val ≤ (s.readMap 210 user).val)
 (hi : ∀ u, InstantRequestClosure.activeReceiptBasis s u ≤ (s.readMap 101 u).val) :
 ∀ u, InstantRequestClosure.activeReceiptBasis t u ≤ (t.readMap 101 u).val := by
 intro u
 have hl (k : StorageKey) (hk : ClaimCore.IsPlain k) := Steps.defaultInstantClaimPost_local hf k hk
 have hshare : (Steps.defaultInstantBasis s user).val ≤ (s.readMap 101 user).val := by
  have hh := hi user
  unfold InstantRequestClosure.activeReceiptBasis at hh
  omega
 have hn210 := Core.Uint256.subNoWrap hb
 have hn101 := Core.Uint256.subNoWrap hshare
 have hh := hi u
 simp only [InstantRequestClosure.activeReceiptBasis,ContractState.readMap,
  ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
 rw [hl _ (Or.inr rfl),hl _ (Or.inr rfl),hl _ (Or.inr rfl),
  hl _ (Or.inr rfl),hl _ (Or.inr rfl),hl _ (Or.inr rfl)]
 by_cases hz : Steps.defaultInstantBasis s user = 0
 · simpa [Steps.defaultInstantBurnWords,hz,InstantRequestClosure.activeReceiptBasis,
    ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,
    ContractState.storageMapChain] using hh
 · by_cases hu : u = user
   · subst u
     simp [Steps.defaultInstantBurnWords,hz]
     dsimp only [InstantRequestClosure.activeReceiptBasis,ContractState.readMap,
      ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] at hh hn210 hn101 hb hshare ⊢
     change _ ≤ (Core.Uint256.sub (s.storageWords (.map 101 user))
      (Steps.defaultInstantBasis s user)).val
     rw [hn101]
     have h210 : (s.storageWords (.map 210 user) - Steps.defaultInstantBasis s user).val =
      (s.storageWords (.map 210 user)).val - (Steps.defaultInstantBasis s user).val := hn210
     rw [h210]
     omega
   · simpa [Steps.defaultInstantBurnWords,hz,hu,InstantRequestClosure.activeReceiptBasis,
      ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,
      ContractState.storageMapChain] using hh
theorem instant_claim_bound_success {ctx : Contracts.ExecutableCallContext}
    {user : Address} {u : Unit} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = ContractResult.success u t) :
    ∃ d : ContractState,
      ((∃ basis, DefaultInstantClaimPost s d user basis ∧
        (defaultInstantBasis s user).val ≤ (s.readMap 210 user).val) ∨ d = s) ∧
      InstantFundedPost d t user := by
  simp only [IdleCreditVault.claimInstantWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  claims_run
  all_goals
    have ho := _onlyIdleCDO_success (h := by assumption)
    obtain ⟨hauth,rfl⟩ := ho
    have hb := strategyBurn_success (h := by assumption)
    have wb := strategyBurn_wiring (h := by assumption)
    have hp0 := _transferFundedClaim_post (h := by assumption)
    skip
  · have hd := _claimDefaultedInstantWithdrawRequest_success hSU (h := by assumption)
    have wd := defaultInstantClaimPost_wiring hd
    have wm := WiringFrame.trans wb (mapState_wiring _ IdleCreditVault.instantWithdrawsRequests.slot user 0)
    have wa := WiringFrame.trans wd wm
    have hp := hp0 (by simpa only [wa.1,wa.2.2 204] using hSU)
    have hbound := default_instant_basis_bound (h := by assumption)
    refine ⟨_,Or.inl ⟨_,hd,(Core.Uint256.le_def _ _).mp hbound⟩,?_⟩
    · obtain ⟨hn,hbal,ha,hs,hw⟩ := hb
      have he : ∃ m : ContractState, m = _ ∧ FundedPayment m _ user _ := ⟨_,rfl,hp⟩
      obtain ⟨m,hm,hpay⟩ := he
      refine ⟨m,?_,?_,?_,?_⟩
      all_goals simp [hm,ContractState.writeMap,hw,instantFundedWords,ha,hs,
        ContractState.readMap,ContractState.storageMap,mapState,IdleCreditVault.instantWithdrawsRequests] at *
      all_goals try assumption
      all_goals try (intro k; split_ifs <;> simp_all <;> try rfl)
  · have wa := WiringFrame.trans wb (mapState_wiring _ IdleCreditVault.instantWithdrawsRequests.slot user 0)
    have hp := hp0 (by simpa only [wa.1,wa.2.2 204] using hSU)
    refine ⟨_,Or.inr rfl,?_⟩
    · obtain ⟨hn,hbal,ha,hs,hw⟩ := hb
      have he : ∃ m : ContractState, m = _ ∧ FundedPayment m _ user _ := ⟨_,rfl,hp⟩
      obtain ⟨m,hm,hpay⟩ := he
      refine ⟨m,?_,?_,?_,?_⟩
      all_goals simp [hm,ContractState.writeMap,hw,instantFundedWords,ha,hs,
        ContractState.readMap,ContractState.storageMap,mapState,IdleCreditVault.instantWithdrawsRequests] at *
      all_goals try assumption
      all_goals try (intro k; split_ifs <;> simp_all <;> try rfl)

theorem instant_claim_preserves_no_orphans {ctx : Contracts.ExecutableCallContext}
 {user : Address} {u : Unit} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (hi : ∀ u, InstantRequestClosure.activeReceiptBasis s u ≤ (s.readMap 101 u).val)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t) :
 ∀ u, InstantRequestClosure.activeReceiptBasis t u ≤ (t.readMap 101 u).val := by
 obtain ⟨d,hd,hf⟩ := instant_claim_bound_success hSU h
 apply funded_preserves_no_orphans hf
 rcases hd with ⟨basis,hd,hbound⟩ | rfl
 · exact default_preserves_no_orphans hd hbound hi
 · exact hi
open scoped BigOperators
open InstantRequestClosure

theorem default_receipt_post {s t : ContractState} {user : Address} {basis : Uint256}
 (hf : Steps.DefaultInstantClaimPost s t user basis) (u : Address) (e : Uint256) :
 t.readMapChain 228 [u.toNat,e.val] 0 =
 if e = s.readSlot 224 ∧ u = user then 0 else s.readMapChain 228 [u.toNat,e.val] 0 := by
 have hl := Steps.defaultInstantClaimPost_local hf (.mapChain 228 [u.toNat,e.val] 0) (Or.inr rfl)
 have hu : u.toNat = user.toNat ↔ u = user := ⟨Core.Address.toNat_injective _ _,fun h => congrArg Core.Address.toNat h⟩
 have he : e.val = (s.readSlot 224).val ↔ e = s.readSlot 224 := ⟨Core.Uint256.ext,fun h => congrArg Core.Uint256.val h⟩
 dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
 rw [hl]
 simp only [reduceCtorEq,if_false,Steps.defaultInstantBurnWords]
 by_cases hz : Steps.defaultInstantBasis s user = 0
 · simp only [hz,ite_true]
   by_cases hc : e = s.readSlot 224 ∧ u = user
   · rw [if_pos hc]
     obtain ⟨rfl,rfl⟩ := hc
     simpa only [Steps.defaultInstantBasis] using hz
   · rw [if_neg hc]
 · simp [hz,hu,he,and_comm]

theorem default_total_post {s t : ContractState} {user : Address} {basis : Uint256}
 (hf : Steps.DefaultInstantClaimPost s t user basis) (e : Uint256) :
 t.readMapUint 229 e = if e = s.readSlot 224 then
 s.readMapUint 229 e - Steps.defaultInstantBasis s user else s.readMapUint 229 e := by
 dsimp only [ContractState.readMapUint,ContractState.storageMapUint]
 rw [Steps.defaultInstantClaimPost_local hf _ (Or.inr rfl)]
 by_cases hz : Steps.defaultInstantBasis s user = 0
 · simp [Steps.defaultInstantBurnWords,hz,Core.Uint256.sub_zero]
 · simp [Steps.defaultInstantBurnWords,hz]
   split_ifs with he
   · subst e; rfl
   · rfl

theorem default_preserves_accounting {s t : ContractState} {user : Address} {basis : Uint256}
 (hf : Steps.DefaultInstantClaimPost s t user basis) (hi : ActiveInstantAccounting s) :
 ActiveInstantAccounting t := by
 classical
 intro e
 by_cases he : e = s.readSlot 224
 · subst e
   have hu : (Steps.defaultInstantBasis s user).val ≤ activeInstantBucket s (s.readSlot 224) := by
     have hh := Finset.single_le_sum (s := Finset.univ)
       (f := fun u : Fin (2 ^ 160) => (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 224).val] 0).val)
       (a := addressIndex user) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
     simpa only [address_of_index,activeInstantBucket,Steps.defaultInstantBasis,
       ContractState.readMapChain,ContractState.storageMapChain] using hh
   have hb : (Steps.defaultInstantBasis s user).val ≤ (s.readMapUint 229 (s.readSlot 224)).val := by
     rw [hi]; exact hu
   have hv : ∀ u : Fin (2 ^ 160),
     (t.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 224).val] 0).val =
     Function.update (fun u : Fin (2 ^ 160) => (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 224).val] 0).val)
       (addressIndex user) 0 u := by
     intro u
     rw [default_receipt_post hf]
     by_cases hn : u = addressIndex user
     · subst u
       simp [address_of_index,Function.update]
     · have hnu : Core.Address.ofNat u.val ≠ user := fun h => hn ((address_eq_index u user).mp h)
       simp [hnu,Function.update_of_ne hn]
   rw [default_total_post hf,if_pos rfl]
   change (Core.Uint256.sub _ _).val = _
   rw [Core.Uint256.subNoWrap hb]
   unfold activeInstantBucket
   simp_rw [hv]
   have hd := balanceSum_update_delta
     (fun u : Fin (2 ^ 160) => (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 224).val] 0).val)
     (addressIndex user) 0
   simp only [address_of_index] at hd
   have hh := hi (s.readSlot 224)
   dsimp only [activeInstantBucket,Steps.defaultInstantBasis,ContractState.readMapChain,
    ContractState.storageMapChain] at hh hd ⊢
   omega
 · rw [default_total_post hf,if_neg he]
   unfold activeInstantBucket
   simp_rw [default_receipt_post hf]
   simp only [he,false_and,if_false]
   exact hi e
theorem funded_preserves_accounting {s t : ContractState} {user : Address}
 (hf : Steps.InstantFundedPost s t user) (hi : ActiveInstantAccounting s) :
 ActiveInstantAccounting t := by
 intro e
 have h229 := Steps.instantFundedPost_local hf (.mapUint 229 e) (Or.inr rfl)
 have h228 (u : Address) := Steps.instantFundedPost_local hf (.mapChain 228 [u.toNat,e.val] 0) (Or.inr rfl)
 simp only [Steps.instantFundedWords,reduceCtorEq,ite_false] at h229
 simp only [Steps.instantFundedWords,reduceCtorEq,ite_false] at h228
 dsimp only [ContractState.readMapUint,ContractState.storageMapUint,activeInstantBucket,
  ContractState.readMapChain,ContractState.storageMapChain]
 rw [h229]
 simp_rw [h228]
 exact hi e

theorem instant_claim_preserves_accounting {ctx : Contracts.ExecutableCallContext}
 {user : Address} {u : Unit} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (hi : ActiveInstantAccounting s)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t) :
 ActiveInstantAccounting t := by
 obtain ⟨d,hd,hf⟩ := instant_claim_bound_success hSU h
 apply funded_preserves_accounting hf
 rcases hd with ⟨basis,hd,_⟩ | rfl
 · exact default_preserves_accounting hd hi
 · exact hi

theorem instant_claim_preserves_cdo_receipts {ctx : Contracts.ExecutableCallContext}
 {user cdo : Address} {u : Unit} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (hi : ActiveCdoNoReceipts s cdo)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t) :
 ActiveCdoNoReceipts t cdo := by
 have hn := Steps.claimInstantWithdrawRequest_frame hSU h (.map 209 cdo) (Or.inr rfl) (by intro e; simp [Steps.DefaultInstantKey])
 have hp := Steps.claimInstantWithdrawRequest_frame hSU h (.map 227 cdo) (Or.inr rfl) (by intro e; simp [Steps.DefaultInstantKey])
 have ha := Steps.claimInstantWithdrawRequest_frame hSU h (.mapChain 219 [cdo.toNat] 0) (Or.inr rfl) (by intro e; simp [Steps.DefaultInstantKey])
 have hs := Steps.claimInstantWithdrawRequest_frame hSU h (.mapChain 219 [cdo.toNat] 2) (Or.inr rfl) (by intro e; simp [Steps.DefaultInstantKey])
 unfold ActiveCdoNoReceipts at hi ⊢
 rw [hn,hp,ha,hs]
 by_cases hu : cdo = user
 · subst cdo
   have hr := Steps.claimInstantWithdrawRequest_receipt hSU h
   change t.storageWords (.map 210 user) = 0 at hr
   rw [hr]
   simp only [Core.Uint256.val_zero]
   omega
 · have hr := Steps.claimInstantWithdrawRequest_frame hSU h (.map 210 cdo) (Or.inr rfl) (by intro e; simp [Steps.DefaultInstantKey,hu])
   rw [hr]
   exact hi
def ActiveReserveBound (s : ContractState) : Prop :=
 (s.readSlot 222).val ≤ (ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress).val

theorem xfer_sender_lower (m : Address → Uint256) (src dst : Address) (amount : Uint256)
 (hb : amount.val ≤ (m src).val) :
 (m src).val - amount.val ≤ (ClaimCore.xferMap m src dst amount src).val := by
 simp only [ClaimCore.xferMap,if_pos rfl]
 by_cases hd : src = dst
 · subst dst
   simp only [if_pos rfl]
   have hn := Core.Uint256.subNoWrap hb
   have ha : (Core.Uint256.sub (m src) amount).val + amount.val < Core.Uint256.modulus := by
    rw [hn]
    have hlt := (m src).isLt
    change (m src).val < Core.Uint256.modulus at hlt
    omega
   change _ ≤ (Core.Uint256.add (Core.Uint256.sub (m src) amount) amount).val
   rw [Core.Uint256.addNoWrap ha,hn]
   omega
 · rw [if_neg hd]
   exact le_of_eq (Core.Uint256.subNoWrap hb).symm

theorem funded_payment_preserves_reserve {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : Steps.FundedPayment s t user amount) (hi : ActiveReserveBound s) :
 ActiveReserveBound t := by
 have hw := Steps.fundedPayment_wiring hp
 rcases hp.1 with ⟨hz,rfl⟩ | ⟨hn,hbal,hu,ht⟩
 · exact hi
 · have hg := hp.2 hn
   have hr := (Core.Uint256.le_def _ _).mp hg.1
   have ha := (Core.Uint256.le_def _ _).mp hg.2
   have hnsub := Core.Uint256.subNoWrap hr
   change amount.val ≤ (Core.Uint256.sub _ _).val at ha
   rw [hnsub] at ha
   have hlow := xfer_sender_lower (ClaimCore.ubal s (s.readAddrSlot 204)) s.thisAddress user amount
    ((Core.Uint256.le_def _ _).mp hbal)
   unfold ActiveReserveBound
   rw [hw.1,hw.2.2 204,ht.hbal]
   change (t.storageWords (.slot 222)).val ≤ _
   rw [ht.hslot]
   dsimp only [ContractState.readSlot,ContractState.storage] at ha hr
   have hsum := (Nat.le_sub_iff_add_le hr).mp ha
   rw [Nat.add_comm] at hsum
   exact (Nat.le_sub_of_add_le hsum).trans hlow

theorem recovery_payment_preserves_reserve {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : Steps.RecoveryPayment s t user amount) (hi : ActiveReserveBound s) :
 ActiveReserveBound t := by
 have hw := Steps.recoveryPayment_wiring hp
 rcases hp.1 with ⟨hz,rfl⟩ | ⟨hn,ht⟩
 · exact hi
 · have hg := hp.2 hn
   have hr := (Core.Uint256.le_def _ _).mp hg.1
   change amount.val ≤ (s.readSlot 222).val at hr
   have hb := (Core.Uint256.le_def _ _).mp hg.2.2
   have hnsub := Core.Uint256.subNoWrap hr
   have hlow := xfer_sender_lower (ClaimCore.ubal s (s.readAddrSlot 204)) s.thisAddress user amount hb
   unfold ActiveReserveBound at hi ⊢
   rw [hw.1,hw.2.2 204,ht.hbal]
   change (t.storageWords (.slot 222)).val ≤ _
   rw [ht.hslot]
   simp only [ContractState.writeSlot,ite_true]
   change (Core.Uint256.sub _ _).val ≤ _
   rw [hnsub]
   exact (Nat.sub_le_sub_right hi amount.val).trans hlow
theorem default_preserves_reserve {s t : ContractState} {user : Address} {basis : Uint256}
 (hf : Steps.DefaultInstantClaimPost s t user basis) (hi : ActiveReserveBound s) :
 ActiveReserveBound t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply recovery_payment_preserves_reserve hp
 have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by
  simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,Steps.defaultInstantBurnWords]
 have hr : m.readSlot 222 = s.readSlot 222 := by
  simp [ContractState.readSlot,ContractState.storage,hm,Steps.defaultInstantBurnWords]
 unfold ActiveReserveBound
 rw [ha,hu,hr]
 change (s.readSlot 222).val ≤ (m.storageWords (.scoped (s.readAddrSlot 204).toNat (.map 0 s.thisAddress))).val
 rw [hm]
 simpa [Steps.defaultInstantBurnWords,ActiveReserveBound] using hi

theorem funded_preserves_reserve {s t : ContractState} {user : Address}
 (hf : Steps.InstantFundedPost s t user) (hi : ActiveReserveBound s) :
 ActiveReserveBound t := by
 obtain ⟨m,hm,ha,hs,hp⟩ := hf
 apply funded_payment_preserves_reserve hp
 have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by
  simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,Steps.instantFundedWords]
 have hr : m.readSlot 222 = s.readSlot 222 := by
  simp [ContractState.readSlot,ContractState.storage,hm,Steps.instantFundedWords]
 unfold ActiveReserveBound
 rw [ha,hu,hr]
 change (s.readSlot 222).val ≤ (m.storageWords (.scoped (s.readAddrSlot 204).toNat (.map 0 s.thisAddress))).val
 rw [hm]
 simpa [Steps.instantFundedWords,ActiveReserveBound] using hi

theorem instant_claim_preserves_reserve {ctx : Contracts.ExecutableCallContext}
 {user : Address} {u : Unit} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (hi : ActiveReserveBound s)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t) :
 ActiveReserveBound t := by
 obtain ⟨d,hd,hf⟩ := instant_claim_bound_success hSU h
 apply funded_preserves_reserve hf
 rcases hd with ⟨basis,hd,_⟩ | rfl
 · exact default_preserves_reserve hd hi
 · exact hi
theorem funded_payment_foreign_slots {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : Steps.FundedPayment s t user amount) (c n : Nat) (hc : c ≠ s.thisAddress.toNat) :
 t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
 · rfl
 · by_cases hu : c = (s.readAddrSlot 204).toNat
   · rw [hu]; exact ht.htc n
   · exact ht.hoc c n hc hu

theorem recovery_payment_foreign_slots {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : Steps.RecoveryPayment s t user amount) (c n : Nat) (hc : c ≠ s.thisAddress.toNat) :
 t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,ht⟩
 · rfl
 · have he : t.storageWords (.contractSlot c n) = (s.writeSlot 222 (s.readSlot 222 - amount)).storageWords (.contractSlot c n) := by
     by_cases hu : c = (s.readAddrSlot 204).toNat
     · rw [hu]; exact ht.htc n
     · exact ht.hoc c n hc hu
   simpa [ContractState.writeSlot] using he

theorem default_foreign_slots {s t : ContractState} {user : Address} {basis : Uint256}
 (hf : Steps.DefaultInstantClaimPost s t user basis) (c n : Nat) (hc : c ≠ s.thisAddress.toNat) :
 t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 rw [recovery_payment_foreign_slots hp c n (by simpa [ha] using hc),hm]
 simp [Steps.defaultInstantBurnWords]

theorem funded_foreign_slots {s t : ContractState} {user : Address}
 (hf : Steps.InstantFundedPost s t user) (c n : Nat) (hc : c ≠ s.thisAddress.toNat) :
 t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
 obtain ⟨m,hm,ha,hs,hp⟩ := hf
 rw [funded_payment_foreign_slots hp c n (by simpa [ha] using hc),hm]
 simp [Steps.instantFundedWords]

theorem instant_claim_foreign_slots {ctx : Contracts.ExecutableCallContext}
 {user : Address} {u : Unit} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t)
 (c n : Nat) (hc : c ≠ s.thisAddress.toNat) :
 t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
 obtain ⟨d,hd,hf⟩ := instant_claim_bound_success hSU h
 have hdthis : d.thisAddress = s.thisAddress := by
  rcases hd with ⟨basis,hd,_⟩ | rfl
  · exact (Steps.defaultInstantClaimPost_wiring hd).1
  · rfl
 rw [funded_foreign_slots hf c n (by simpa [hdthis] using hc)]
 rcases hd with ⟨basis,hd,_⟩ | rfl
 · exact default_foreign_slots hd c n hc
 · rfl
theorem strategy_claimInstantWithdrawRequest_preserves_CandidateInvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Unit}
 (hi : CandidateInvD s)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimInstantWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := strategyToken_exit_callerSlot hi.1 hf n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hsp (n : Nat) (h103 : n ≠ 103) (h212 : n ≠ 212) (h222 : n ≠ 222) :
   out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [hps,← ClaimCore.enterHop_slot s _ _ n]
   exact Steps.claimInstantWithdrawRequest_frame hSU h (.slot n) (Or.inl rfl)
     (by intro e; simp [Steps.DefaultInstantKey,h103,h212,h222])
 have hapr (u : Address) (o : Nat) : out.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) := by
   rw [hpk _ rfl, Steps.claimInstantWithdrawRequest_frame hSU h _ (Or.inr rfl)
     (by intro e; simp [Steps.DefaultInstantKey]),hek _ rfl]
 have hpre (u : Address) : activeReceiptBasis a u = receiptShareBasis s u := by
   unfold activeReceiptBasis receiptShareBasis
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl]
 have hpost (u : Address) : receiptShareBasis out u = activeReceiptBasis t u := by
   unfold receiptShareBasis activeReceiptBasis
   rw [hst]
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl]
 have hpreN : ∀ u, activeReceiptBasis a u ≤ (a.readMap 101 u).val := by
   intro u
   rw [hpre]
   change receiptShareBasis s u ≤ (a.storageWords (.map 101 u)).val
   rw [hek _ rfl]
   exact hi.2.no_orphans u
 have hpreC : activeReceiptBasis a a.sender = 0 := by
   rw [has,hpre]
   exact hi.2.cdo_no_receipts
 have hNo := instant_claim_preserves_no_orphans hSU hpreN h
 have hAcct : ActiveInstantAccounting a := by
   intro e
   unfold activeInstantBucket
   dsimp only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl]
   simp_rw [hek (.mapChain 228 _ 0) rfl]
   exact hi.2.instant_epochs e
 have hAcctPost := instant_claim_preserves_accounting hSU hAcct h
 have hCpre : ActiveCdoNoReceipts a s.thisAddress := by
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,has] using hpreC
 have hCpost := instant_claim_preserves_cdo_receipts hSU hCpre h
 have hReservePre : ActiveReserveBound a := by
   have wi := strategyTokenState_enter hi.1
   unfold ActiveReserveBound
   rw [wi.underlying_eq,wi.this_eq]
   change (a.storageWords (.slot 222)).val ≤ (a.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val
   rw [ClaimCore.enterHop_slot]
   simpa [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
    hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot] using (show (s.storageWords (.contractSlot (strategyOf s).toNat 222)).val ≤
      (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val from hi.2.reserve)
 have hReservePost := instant_claim_preserves_reserve hSU hReservePre h
 have hsupply (tr : Address) (htr : s.thisAddress ≠ tr) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,if_neg htr,Tokens.IdleCDOTranche._totalSupply]
   by_cases he : tr.toNat = (strategyOf s).toNat
   · rw [he,hsp 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
   · rw [exitHop_contractSlot_other_word s t s.thisAddress (strategyOf s) tr.toNat 2
       (Steps.natne htr.symm) he,instant_claim_foreign_slots hSU h tr.toNat 2 (by change tr.toNat ≠ (strategyOf s).toNat; exact he)]
     simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       Steps.natne htr.symm,he]
 refine ⟨strategy_claimInstantWithdrawRequest_preserves_DeployState hi.1 h,⟨?_,?_⟩⟩
 · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
   · unfold EmptyOrCheckpoint Checkpoint
     rw [haa,hsupply _ hi.1.deployment.cdo.ne_aa,hs,hs]
     exact hi.2.aa
   · unfold EmptyOrCheckpoint Checkpoint
     rw [hbb,hsupply _ hi.1.deployment.cdo.ne_bb,hs,hs]
     exact hi.2.bb
   · unfold FeeBound
     rw [hs]
     exact hi.2.fee
   · change (out.storageWords (.contractSlot (strategyOf out).toNat 218)).val =
       ∑ x : Fin (2^160), (if out.storageWords (.scoped (strategyOf out).toNat (.mapChain 219 [(Core.Address.ofNat x.val).toNat] 1)) = out.storageWords (.contractSlot (strategyOf out).toNat 216)
         then (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 219 [(Core.Address.ofNat x.val).toNat] 0))).val else 0)
     simp_rw [hst,hapr,hsp 218 (by decide +kernel) (by decide +kernel) (by decide +kernel),hsp 216 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
     exact hi.2.apr0
   · intro u
     rw [hpost,hst,hpk _ rfl]
     exact hNo u
   · intro e
     change (out.storageWords (.scoped (strategyOf out).toNat (.mapUint 229 e))).val =
       ∑ u : Fin (2^160), (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 228 [(Core.Address.ofNat u.val).toNat,e.val] 0))).val
     simp only [hst]
     rw [hpk (.mapUint 229 e) rfl]
     simp_rw [hpk (.mapChain 228 _ 0) rfl]
     exact hAcctPost e
   · change (out.storageWords (.contractSlot (strategyOf out).toNat 222)).val ≤
       (out.storageWords (.scoped (tokenOf out).toNat (.map 0 (strategyOf out)))).val
     rw [hst,htok,hps 222,exitHop_scoped_other_word s t s.thisAddress (strategyOf s) (tokenOf s).toNat
       (.map 0 (strategyOf s)) (Steps.natne hi.1.deployment.cdo.ne_tok.symm)
       (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
     simpa only [ActiveReserveBound,ht.this_eq,ht.underlying_eq,ClaimCore.ubal,
       ContractState.readSlot,ContractState.storage] using hReservePost
 · unfold CdoNoReceipts
   rw [hao.this_eq,hpost]
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] using hCpost

theorem cdo_claimInstantWithdrawRequest_preserves_CandidateInvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : CandidateInvD s)
 (h : Cdo.IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) :
 CandidateInvD t := by
 simp only [Cdo.IdleCDOEpochVariant.claimInstantWithdrawRequest,
  Cdo.IdleCDOEpochVariant._strategyClaimInstantWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel allowed q1 hAllowed
 obtain ⟨rfl,rfl⟩ := getStorage_inv hAllowed
 peel guard q2 hGuard
 cases guard
 obtain ⟨_,rfl⟩ := Steps.stopEpoch_checkNotAllowed_success _ _ _ hGuard
 peel strat q3 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q4 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp h
 exact strategy_claimInstantWithdrawRequest_preserves_CandidateInvD hi hq
end ParetoCreditVault.Audit.Verity.Source.Invariant.InstantClaimClosure

/- Historical witness for missing collected instant reserve backing on the old candidate domain. -/
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps Steps.Witness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeReserveCE
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before : ContractState :=
 let s := (ClaimNonvacuity.before true).writeAddrSlot IdleCDOEpochVariant._owner.slot user
 let s := s.writeSlot IdleCDOEpochVariant.defaulted.slot 1
 let s := Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 0
 s.writeContractSlot strat.toNat 212 1

def strategyRun := (IdleCreditVault.finalizeDefaultRecovery ctx 0 user).run (before.enterHop cdo strat)
def cdoRun := (IdleCDOEpochVariant.finalizeDefault ctx 0 user).run before
theorem strategy_words (k : StorageKey) :
 before.storageWords (.scoped strat.toNat k) = (ClaimNonvacuity.before true).storageWords (.scoped strat.toNat k) := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 simp [before,Links.writeKey,ContractState.writeAddrSlot,ContractState.writeSlot,
  ContractState.writeContractSlot,hs,ht]

theorem underlying_balance_le (u : Address) :
 (before.storageWords (.scoped tok.toNat (.map 0 u))).val ≤
 ((ClaimNonvacuity.before true).storageWords (.scoped tok.toNat (.map 0 u))).val := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 by_cases hu : u = strat
 · subst u
   simp [before,Links.writeKey,ContractState.writeAddrSlot,ContractState.writeSlot,
    ContractState.writeContractSlot,hs,ht]
 · simp [before,Links.writeKey,ContractState.writeAddrSlot,ContractState.writeSlot,
    ContractState.writeContractSlot,hs,ht,hu]

theorem before_deploy : DeployState before := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · constructor
   · constructor <;> decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
 · have hn : tokenOf before = tok := by decide +kernel
   rw [hn]
   constructor
   · have hh := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset (Fin (2^160)))) => underlying_balance_le (Core.Address.ofNat u.val))
     have hb := (ClaimNonvacuity.underlying_consistent true).balances_le_supply
     have he : before.storageWords (.contractSlot tok.toNat 2) =
       (ClaimNonvacuity.before true).storageWords (.contractSlot tok.toNat 2) := by decide +kernel
     simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,he] using hh.trans hb
   · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
 · have hn : strategyOf before = strat := by decide +kernel
   rw [hn]
   constructor
   · have he : before.storageWords (.contractSlot strat.toNat 103) =
       (ClaimNonvacuity.before true).storageWords (.contractSlot strat.toNat 103) := by decide +kernel
     simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,strategy_words,he]
       using (ClaimNonvacuity.strategy_consistent true).balances_le_supply
   · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
 · unfold RecoveryInitialized; decide +kernel
 · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
 have hn : strategyOf before = strat := by decide +kernel
 have ho : strategyOf (ClaimNonvacuity.before true) = strat := by decide +kernel
 have ha : before.storageWords (.contractSlot strat.toNat 218) =
   (ClaimNonvacuity.before true).storageWords (.contractSlot strat.toNat 218) := by decide +kernel
 have he : before.storageWords (.contractSlot strat.toNat 216) =
   (ClaimNonvacuity.before true).storageWords (.contractSlot strat.toNat 216) := by decide +kernel
 have hc : before.thisAddress = (ClaimNonvacuity.before true).thisAddress := rfl
 have hi := (ClaimNonvacuity.before_CandidateInvD true).2
 refine ⟨before_deploy,⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩⟩
 · right; unfold Checkpoint; decide +kernel
 · left; decide +kernel
 · unfold FeeBound; decide +kernel
 · simpa only [OpenAPR0Accounting,openAPR0Principal,hn,ho,strategy_words,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,ha,he] using hi.apr0
 · simpa only [NoOrphanReceipts,receiptShareBasis,hn,ho,strategy_words] using hi.no_orphans
 · intro e
   simpa only [instantEpochBucket,instantReceipt,hn,ho,strategy_words] using hi.instant_epochs e
 · unfold ReserveBound; decide +kernel
 · simpa only [CdoNoReceipts,receiptShareBasis,hn,ho,hc,strategy_words] using hi.cdo_no_receipts

def activeAfter := match strategyRun with | .success _ t => t | .revert _ t => t
 def after := before.exitHop activeAfter cdo strat
 def cdoAfter := match cdoRun with | .success _ t => t | .revert _ t => t
 theorem strategy_succeeds : okB strategyRun = true := by decide +kernel
 theorem cdo_succeeds : okB cdoRun = true := by decide +kernel
 theorem strategy_reserve_fails : ¬ReserveBound after := by unfold ReserveBound; decide +kernel
 theorem cdo_reserve_fails : ¬ReserveBound cdoAfter := by unfold ReserveBound; decide +kernel
theorem strategy_actual_success : ∃ v, IdleCreditVault.finalizeDefaultRecovery ctx 0 user
 (before.enterHop before.thisAddress (strategyOf before)) = .success v activeAfter := by
 obtain ⟨v,t,h⟩ := ok_of_okB strategy_succeeds
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 refine ⟨v,?_⟩
 rw [hc,hs]
 have ha : activeAfter = t := by simp [activeAfter,h]
 rw [ha]
 exact run_success_iff.mp h

theorem cdo_actual_success : ∃ v, IdleCDOEpochVariant.finalizeDefault ctx 0 user before = .success v cdoAfter := by
 obtain ⟨v,t,h⟩ := ok_of_okB cdo_succeeds
 have ha : cdoAfter = t := by simp [cdoAfter,h]
 exact ⟨v,ha ▸ run_success_iff.mp h⟩

theorem strategy_after_deploy : DeployState after := by
 obtain ⟨v,h⟩ := strategy_actual_success
 have hh := strategy_finalizeDefaultRecovery_preserves_DeployState before_deploy h
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 simpa only [after,hc,hs] using hh

theorem cdo_after_deploy : DeployState cdoAfter := by
 obtain ⟨v,h⟩ := cdo_actual_success
 exact cdo_finalizeDefault_preserves_DeployState before_deploy h





theorem bookkeeping_gap :
 before.storageWords (.scoped strat.toNat (.mapUint 229 0)) = 200 ∧
 before.storageWords (.contractSlot strat.toNat 212) = 1 ∧
 before.storageWords (.scoped tok.toNat (.map 0 strat)) = 0 ∧
 after.storageWords (.contractSlot strat.toNat 222) = 199 ∧
 cdoAfter.storageWords (.contractSlot strat.toNat 222) = 199 := by decide +kernel
end ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeReserveCE

/- The no-self-call premise does not exclude future-stamped APR0 principal. -/
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps Steps.Witness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FutureCdoRequestCE
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
 def before := Links.writeKey FutureAprRequestCE.before (.scoped aa.toNat (.map 0 user)) 1000000000000000000

 theorem strategy_words (k : StorageKey) : before.storageWords (.scoped strat.toNat k) = FutureAprRequestCE.before.storageWords (.scoped strat.toNat k) := by
  have hs : strat.toNat = 3 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  simp [before,Links.writeKey,hs,ha]
 theorem underlying_words (k : StorageKey) : before.storageWords (.scoped tok.toNat k) = FutureAprRequestCE.before.storageWords (.scoped tok.toNat k) := by
  have ht : tok.toNat = 4 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  simp [before,Links.writeKey,ht,ha]
 theorem strategy_slots (n : Nat) : before.storageWords (.contractSlot strat.toNat n) = FutureAprRequestCE.before.storageWords (.contractSlot strat.toNat n) := by simp [before,Links.writeKey]
 theorem before_deploy : DeployState before := by
  have old := FutureAprRequestCE.before_deploy
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tok := by decide +kernel
    have ho : tokenOf FutureAprRequestCE.before = tok := by decide +kernel
    rw [hn]
    constructor
    · have hh : before.storageWords (.contractSlot tok.toNat 2) = FutureAprRequestCE.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
      simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,underlying_words,ho,hh] using old.underlying.balances_le_supply
    · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
  · have hn : strategyOf before = strat := by decide +kernel
    have ho : strategyOf FutureAprRequestCE.before = strat := by decide +kernel
    rw [hn]
    constructor
    · simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,strategy_words,strategy_slots,ho] using old.strategy.balances_le_supply
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel
 theorem before_CandidateInvD : CandidateInvD before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf FutureAprRequestCE.before = strat := by decide +kernel
  have hc : before.thisAddress = FutureAprRequestCE.before.thisAddress := rfl
  have hi := FutureAprRequestCE.before_inv
  refine ⟨before_deploy,⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · simpa only [OpenAPR0Accounting,openAPR0Principal,hn,ho,strategy_words,strategy_slots] using hi.apr0
  · simpa only [NoOrphanReceipts,receiptShareBasis,hn,ho,strategy_words] using hi.no_orphans
  · intro e
    simpa only [instantEpochBucket,instantReceipt,hn,ho,strategy_words] using hi.instant_epochs e
  · unfold ReserveBound; decide +kernel
  · simpa only [CdoNoReceipts,receiptShareBasis,hn,ho,hc,strategy_words] using hi.cdo_no_receipts





 def result := (IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa).run before
 theorem call_premise : CdoDoesNotRequestItself before := by unfold CdoDoesNotRequestItself; decide +kernel
 theorem cdo_succeeds : okB result = true := by decide +kernel
 def after := match result with | .success _ s => s | .revert _ s => s
 theorem actual_success : ∃ v, IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa before = .success v after := by
  obtain ⟨v,t,h⟩ := ok_of_okB cdo_succeeds
  have ha : after = t := by simp [after,h]
  rw [ha]
  exact ⟨v,run_success_iff.mp h⟩
 theorem after_deploy : DeployState after := by
  obtain ⟨v,h⟩ := actual_success
  exact cdo_requestWithdraw_preserves_DeployState before_deploy h
 theorem aggregate : after.storageWords (.contractSlot strat.toNat 218) = 1000281 := by decide +kernel
 theorem user_open_zero : openAPR0Principal after user = 0 := by decide +kernel
 theorem before_wired : Steps.CdoWired strat tok aa bb before := by constructor <;> decide +kernel
 theorem principal_other_zero (u : Address) (hu : u ≠ user) :
  after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
  obtain ⟨v,h⟩ := actual_success
  have hc : before.thisAddress = cdo := by decide +kernel
  have hsender : before.sender = user := by decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have haa : aa.toNat = 1 := by decide +kernel
  have hcc : cdo.toNat = 7 := by decide +kernel
  have hun : u.toNat ≠ user.toNat := fun e => hu (Core.Address.toNat_injective _ _ e)
  have hf := Steps.cdo_requestWithdraw_frame (s := before) (strat := strat) (tok := tok) (aa := aa) (bb := bb)
   (by simpa only [hc] using Steps.pareto_refines cdo strat tok) before_wired (by decide +kernel) h
   (.scoped strat.toNat (.mapChain 219 [u.toNat] 0))
   (by simp [Steps.OwnAlias,hc,hs,hcc]) (by rfl)
   (by simp [Steps.RequestW,Steps.AccW,Steps.SkimW,Steps.BurnW,Steps.StratReqW,hc,hsender,hs,ht,haa,hun])
  rw [hf,strategy_words,FutureAprRequestCE.before_principal]
  simp [hu]
 theorem open_principal_zero (u : Address) : openAPR0Principal after u = 0 := by
  by_cases hu : u = user
  · subst u; exact user_open_zero
  · have hn : strategyOf after = strat := by decide +kernel
    unfold openAPR0Principal
    rw [hn,principal_other_zero u hu]
    split <;> rfl
 theorem after_not_apr0 : ¬OpenAPR0Accounting after := by
  intro h
  have hn : strategyOf after = strat := by decide +kernel
  simp only [OpenAPR0Accounting,hn,IdleCreditVault.apr0TotalPrincipal] at h
  simp_rw [open_principal_zero] at h
  rw [aggregate] at h
  simp only [Finset.sum_const_zero] at h
  exact (by decide +kernel : (1000281 : Uint256).val ≠ 0) h

end ParetoCreditVault.Audit.Verity.Source.Invariant.FutureCdoRequestCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Steps.Witness

/-- Controller witness (a) violates the source closed-pool domain. -/
theorem ClaimPhaseCE.excluded_closedPool : ¬ ClosedPoolAPR0 ClaimPhaseCE.before := by
  intro h
  have ht := (h (by decide +kernel) (by decide +kernel)).1
  exact (by decide +kernel :
    ClaimPhaseCE.before.storageWords
      (.contractSlot (strategyOf ClaimPhaseCE.before).toNat 218) ≠ 0) ht

/-- Controller witness (c) has a stamp strictly beyond the current epoch. -/
theorem FutureAprRequestCE.excluded_stampRange : ¬ APR0StampRange FutureAprRequestCE.before := by
  intro h
  have hb := (h user).1
  exact (by decide +kernel : ¬
    (FutureAprRequestCE.before.storageWords (.scoped
      (strategyOf FutureAprRequestCE.before).toNat (.mapChain 219 [user.toNat] 1))).val ≤
    (FutureAprRequestCE.before.storageWords
      (.contractSlot (strategyOf FutureAprRequestCE.before).toNat 216)).val) hb

/-- Controller witness (e) retains the same impossible future stamp. -/
theorem FutureCdoRequestCE.excluded_stampRange : ¬ APR0StampRange FutureCdoRequestCE.before := by
  intro h
  have hb := (h user).1
  exact (by decide +kernel : ¬
    (FutureCdoRequestCE.before.storageWords (.scoped
      (strategyOf FutureCdoRequestCE.before).toNat (.mapChain 219 [user.toNat] 1))).val ≤
    (FutureCdoRequestCE.before.storageWords
      (.contractSlot (strategyOf FutureCdoRequestCE.before).toNat 216)).val) hb

/-- Controller witness (d) has collected instant cash with no token backing. -/
theorem FinalizeReserveCE.excluded_collectedBacking :
    ¬ CollectedInstantReserveBacking FinalizeReserveCE.before := by
  intro h
  have hb := (h (by decide +kernel)).2
  exact (by decide +kernel : ¬
    (FinalizeReserveCE.before.storageWords
      (.contractSlot (strategyOf FinalizeReserveCE.before).toNat 222)).val +
      ((FinalizeReserveCE.before.storageWords (.scoped
        (strategyOf FinalizeReserveCE.before).toNat
        (.mapUint 229 (FinalizeReserveCE.before.storageWords
          (.contractSlot (strategyOf FinalizeReserveCE.before).toNat 216))))).val -
       (FinalizeReserveCE.before.storageWords
         (.contractSlot (strategyOf FinalizeReserveCE.before).toNat 212)).val) ≤
    (FinalizeReserveCE.before.storageWords (.scoped
      (tokenOf FinalizeReserveCE.before).toNat
      (.map 0 (strategyOf FinalizeReserveCE.before)))).val) hb

end ParetoCreditVault.Audit.Verity.Source.Invariant


namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
/-- Public-entry invariant repaired by the M4-5 controller review. Historical
candidate proofs above remain explicitly named CandidateInvD. Cash-ledger
coverage at finalization is supplied by CollectedInstantReserveBacking until
RECOVERY-1/LOSS-1 establishes the full collected and funded-unclaimed ledger. -/
structure Phase4Inv' (s : _root_.Verity.ContractState) : Prop where
  aa : EmptyOrCheckpoint s (aaOf s) Cdo.IdleCDOEpochVariant.priceAA.slot Cdo.IdleCDOEpochVariant.lastNAVAA.slot
  bb : EmptyOrCheckpoint s (bbOf s) Cdo.IdleCDOEpochVariant.priceBB.slot Cdo.IdleCDOEpochVariant.lastNAVBB.slot
  fee : FeeBound s
  apr0 : PhaseAPR0Accounting s
  no_orphans : NoOrphanReceipts s
  instant_epochs : ∀ e : _root_.Verity.Uint256,
    (s.storageWords (.scoped (strategyOf s).toNat (.mapUint 229 e))).val = instantEpochBucket s e
  reserve : ReserveBound s
  cdo_no_receipts : CdoNoReceipts s
  stamp_range : APR0StampRange s
  closed_pool : ClosedPoolAPR0 s

def Phase4InvD (s : _root_.Verity.ContractState) : Prop := DeployState s ∧ Phase4Inv' s

/-- M4-7(v), the public-entry gate used by ordinary deposits. -/
def RunningPaused (s : _root_.Verity.ContractState) : Prop :=
  s.readSlot Cdo.IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 →
    s.readSlot Cdo.IdleCDOEpochVariant._paused.slot ≠ 0

/-- Strengthened public-entry domain. Phase 4 evidence remains explicitly
named Phase4InvD; its running-deposit witnesses are outside this domain. -/
structure Inv' (s : _root_.Verity.ContractState) extends Phase4Inv' s : Prop where
  running_paused : RunningPaused s
  tranches_distinct : aaOf s ≠ bbOf s

/-- Intermediate domain before distinct-tranche wiring was recorded. -/
def RunningInvD (s : _root_.Verity.ContractState) : Prop := Phase4InvD s ∧ RunningPaused s

def InvD (s : _root_.Verity.ContractState) : Prop := DeployState s ∧ Inv' s

theorem InvD.phase4 {s : _root_.Verity.ContractState} (h : InvD s) : Phase4InvD s :=
  ⟨h.1, h.2.toPhase4Inv'⟩


/-- Witness (a) is excluded by the closed-pool clause, not a refutation. -/
theorem ClaimPhaseCE.excluded_Phase4InvD : ¬ Phase4InvD ClaimPhaseCE.before :=
  fun h => ClaimPhaseCE.excluded_closedPool h.2.closed_pool

/-- Witness (c) is excluded by the stamp-range clause. -/
theorem FutureAprRequestCE.excluded_Phase4InvD : ¬ Phase4InvD FutureAprRequestCE.before :=
  fun h => FutureAprRequestCE.excluded_stampRange h.2.stamp_range

/-- Witness (e) is excluded by the stamp-range clause at the public CDO entry. -/
theorem FutureCdoRequestCE.excluded_Phase4InvD : ¬ Phase4InvD FutureCdoRequestCE.before :=
  fun h => FutureCdoRequestCE.excluded_stampRange h.2.stamp_range
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
set_option maxHeartbeats 2400000 in
/-- Witness (b) is expected source behavior. The default aggregate is zero
and therefore bounded by the surviving open user principal. -/
theorem StopPhaseCE.after_phaseAPR0 : PhaseAPR0Accounting StopPhaseCE.after := by
  constructor
  · intro h
    rw [StopPhaseCE.accounting_fields.2.2] at h
    exact False.elim ((by decide +kernel : (1 : _root_.Verity.Uint256) ≠ 0) h)
  · intro _
    change (StopPhaseCE.after.storageWords
      (.contractSlot (strategyOf StopPhaseCE.after).toNat 218)).val ≤ _
    have hz : (StopPhaseCE.after.storageWords
        (.contractSlot (strategyOf StopPhaseCE.after).toNat 218)).val = 0 := by
      simpa only [IdleCreditVault.apr0TotalPrincipal] using StopPhaseCE.accounting_fields.1
    rw [hz]
    exact Nat.zero_le _
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
theorem phase4InvD_of_cdoShareFrame_repaired {s t : ContractState} (hi : Phase4InvD s)
    (hd : DeployState t) (hf : CdoShareFrame s t) : Phase4InvD t := by
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  have haa : aaOf t = aaOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
  have hns := Steps.natne hi.1.deployment.cdo.ne_strat.symm
  have hnu := Steps.natne hi.1.deployment.cdo.ne_tok.symm
  have hsupply (tr : Address) (hne : s.thisAddress ≠ tr) :
      Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    simp only [Price1Proof.supplyOf, hf.addr.this_eq, if_neg hne]
    exact hf.slots tr.toNat 2 (Steps.natne hne.symm) (by decide +kernel)
  have hm (n : Nat) (u : Address) (hn : n ≠ 101) :
      t.storageWords (.scoped (strategyOf s).toNat (.map n u)) =
      s.storageWords (.scoped (strategyOf s).toNat (.map n u)) :=
    hf.maps _ _ hns rfl (by simp [hn])
  have hc (n : Nat) (ks : List Nat) (o : Nat) :
      t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
    hf.maps _ _ hns rfl (by simp)
  have hu (n : Nat) (e : Uint256) :
      t.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) :=
    hf.maps _ _ hns rfl (by simp)
  have hp (n : Nat) (hn : n ≠ 103) :
      t.storageWords (.contractSlot (strategyOf s).toNat n) =
      s.storageWords (.contractSlot (strategyOf s).toNat n) := hf.slots _ _ hns hn
  have hr (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
    unfold receiptShareBasis
    rw [hst, hm 209 u (by decide +kernel), hm 210 u (by decide +kernel),
      hm 227 u (by decide +kernel), hc 219 [u.toNat] 0, hc 219 [u.toNat] 2]
  refine ⟨hd, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold EmptyOrCheckpoint Checkpoint
    rw [haa, hsupply _ hi.1.deployment.cdo.ne_aa, hf.scalar, hf.scalar]
    exact hi.2.aa
  · unfold EmptyOrCheckpoint Checkpoint
    rw [hbb, hsupply _ hi.1.deployment.cdo.ne_bb, hf.scalar, hf.scalar]
    exact hi.2.bb
  · unfold FeeBound
    rw [hf.scalar]
    exact hi.2.fee
  · unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
    simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber]
    simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst, hp 218 (by decide +kernel), hc, hp 216 (by decide +kernel), hf.scalar]
    exact hi.2.apr0
  · intro u
    rw [hr]
    by_cases he : u = s.thisAddress
    · subst u
      rw [hi.2.cdo_no_receipts]
      exact Nat.zero_le _
    · rw [hst, hf.maps _ _ hns rfl (by simp [he])]
      exact hi.2.no_orphans u
  · intro e
    unfold instantEpochBucket instantReceipt
    rw [hst, hu]
    simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hc]
    exact hi.2.instant_epochs e
  · unfold ReserveBound
    simp only [IdleCreditVault.defaultRecoveryReserve, Tokens.ERC20._balances]
    rw [hst, htok, hp 222 (by decide +kernel), hf.maps _ _ hnu rfl (by simp)]
    exact hi.2.reserve
  · unfold CdoNoReceipts
    rw [hf.addr.this_eq, hr]
    exact hi.2.cdo_no_receipts
  · unfold APR0StampRange
    simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst, hc, hp 216 (by decide +kernel)]
    exact hi.2.stamp_range
  · unfold ClosedPoolAPR0 openAPR0Principal
    simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst, hf.scalar, hp 218 (by decide +kernel), hc, hp 216 (by decide +kernel)]
    exact hi.2.closed_pool

theorem mintStrategyTokens_preserves_Phase4InvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : Phase4InvD s)
    (h : IdleCreditVault.mintStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := mintStrategyTokens_preserves_DeployState hi.1 h
  have hj := (Steps.strategy_mintStrategyTokens_success h).2
  have hj' : Steps.Jrnl
      (Steps.strategyMint (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) t := hj
  have ha := (Steps.keep_strategyMint _ _ _).of_jrnl hj'
  apply phase4InvD_of_cdoShareFrame_repaired hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj'.sw]
  simp only [Steps.strategyMint, mapState_storageWords, ContractState.storageWords_writeMap]
  rw [if_neg (by simpa [ContractState.enterHop] using hm)]
  rw [ContractState.storageWords_writeSlot, if_neg (by simpa using hn)]

theorem burnStrategyTokens_preserves_Phase4InvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : Phase4InvD s)
    (h : IdleCreditVault.burnStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := burnStrategyTokens_preserves_DeployState hi.1 h
  have hj := (Steps.strategy_burnStrategyTokens_success h).2
  have ha' : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s))
      (Steps.strategyBurn (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) :=
    (Steps.AddrKeep.mapState _ _ _ _).trans (Steps.AddrKeep.writeSlot _ _ _)
  have ha := ha'.of_jrnl hj
  apply phase4InvD_of_cdoShareFrame_repaired hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj.sw]
  simp only [Steps.strategyBurn, ContractState.storageWords_writeSlot]
  rw [if_neg (by simpa using hn)]
  rw [mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa [ContractState.enterHop] using hm)]

end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
open ParetoCreditVault.Audit.Common.Exec
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Lift checked historical evidence only after proving the two additional
source-domain clauses. The APR0 identity supplies both phase arms. -/
theorem phase4InvD_of_candidate {s : ContractState} (h : CandidateInvD s)
    (hst : APR0StampRange s) (hclosed : ClosedPoolAPR0 s) : Phase4InvD s :=
  ⟨h.1, h.2.aa, h.2.bb, h.2.fee, phaseAPR0Accounting_of_identity h.2.apr0,
    h.2.no_orphans, h.2.instant_epochs, h.2.reserve, h.2.cdo_no_receipts, hst, hclosed⟩

theorem CE4Deployed.before_stampRange : APR0StampRange CE4Deployed.before := by
  apply apr0StampRange_of_zero_stamps
  intro u
  have hn : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
  rw [hn]
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  simp [CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
    Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
    ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
    _root_.Verity.defaultState, hs, ht, hc, ha, hb]

theorem CE4Deployed.before_Phase4InvD : Phase4InvD CE4Deployed.before := by
  apply phase4InvD_of_candidate CE4Deployed.before_CandidateInvD CE4Deployed.before_stampRange
  intro h
  exact False.elim ((by decide +kernel :
    CE4Deployed.before.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0) h)

/-- A nonempty AA checkpoint and actual generated mint success inhabit the
repaired public-entry domain. -/
theorem StrategyShareNonvacuity.mint_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCreditVault.mintStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB StrategyShareNonvacuity.mint_succeeds
  exact ⟨CE4Deployed.before, t, v, CE4Deployed.before_Phase4InvD, run_success_iff.mp h⟩

/-- The same nontrivial domain supports an actual generated burn success. -/
theorem StrategyShareNonvacuity.burn_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCreditVault.burnStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB StrategyShareNonvacuity.burn_succeeds
  exact ⟨CE4Deployed.before, t, v, CE4Deployed.before_Phase4InvD, run_success_iff.mp h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CollectionClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem InvD_of_inflow_frame {s t : ContractState} (hi : Phase4InvD s) (hd : DeployState t)
 (hc : t.thisAddress = s.thisAddress)
 (hst : strategyOf t = strategyOf s) (htok : tokenOf t = tokenOf s)
 (haa : aaOf t = aaOf s) (hbb : bbOf t = bbOf s)
 (hslots : ∀ n, t.readSlot n = s.readSlot n)
 (hsupply : ∀ tr, Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr)
 (hss : ∀ n, n ≠ 211 → n ≠ 212 → t.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n))
 (hsm : ∀ k, k.isPlainNonSlot = true → (∀ e, k ≠ .mapUint 230 e) → t.storageWords (.scoped (strategyOf s).toNat k) = s.storageWords (.scoped (strategyOf s).toNat k))
 (hbal : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val) : Phase4InvD t := by
 have hmc (n : Nat) (ks : List Nat) (o : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) =
     s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
   hsm _ rfl (by intro e; simp)
 have hb (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
   unfold receiptShareBasis
   rw [hst,hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp)]
 refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · unfold EmptyOrCheckpoint Checkpoint
   rw [haa,hsupply,hslots,hslots]
   exact hi.2.aa
 · unfold EmptyOrCheckpoint Checkpoint
   rw [hbb,hsupply,hslots,hslots]
   exact hi.2.bb
 · unfold FeeBound
   rw [hslots]
   exact hi.2.fee
 · unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hslots,hmc,hss 218 (by decide +kernel) (by decide +kernel),hss 216 (by decide +kernel) (by decide +kernel)]
   exact hi.2.apr0
 · intro u
   rw [hb,hst,hsm _ rfl (by intro e; simp)]
   exact hi.2.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   simp only [hst]
   rw [hsm _ rfl (by intro e; simp)]
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hmc]
   exact hi.2.instant_epochs e
 · unfold ReserveBound
   simp only [IdleCreditVault.defaultRecoveryReserve,Tokens.ERC20._balances]
   rw [hst,htok,hss 222 (by decide +kernel) (by decide +kernel)]
   exact Nat.le_trans hi.2.reserve hbal
 · unfold CdoNoReceipts
   rw [hc,hb]
   exact hi.2.cdo_no_receipts
 · unfold APR0StampRange
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hmc,hss 216 (by decide +kernel) (by decide +kernel)]
   exact hi.2.stamp_range
 · unfold ClosedPoolAPR0 openAPR0Principal
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hslots,hmc,hss 218 (by decide +kernel) (by decide +kernel),hss 216 (by decide +kernel) (by decide +kernel)]
   exact hi.2.closed_pool

theorem instant_collection_frames_repaired {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} {v : Unit} (hi : Phase4InvD s) (hz : amount ≠ 0)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ∃ b : ContractState, b = (s.enterHop s.thisAddress (strategyOf s)).writeSlot 212
     ((s.enterHop s.thisAddress (strategyOf s)).readSlot 212-amount) ∧
 Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t ∧
 (∀ n, n ≠ 212 → t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n) ∧
 (∀ k, k.isPlainNonSlot = true → t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k) ∧
 (∀ n, t.storageWords (.contractSlot s.thisAddress.toNat n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot s.thisAddress.toNat n)) ∧
 (∀ c n, c ≠ (strategyOf s).toNat → t.storageWords (.contractSlot c n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot c n)) ∧
 (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 have wi := strategyTokenState_enter hi.1
 have hn : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 obtain ⟨b,hbase,hamount,hf⟩ := instant_collect_transfer hz hn h
 have hbs (n : Nat) (h212 : n ≠ 212) : b.readSlot n = a.readSlot n := by
   rw [hbase]
   simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,h212]
 have hbm (k : StorageKey) (hk : k.isPlainNonSlot = true) : b.storageWords k = a.storageWords k := by
   rw [hbase]
   have hh : k ≠ .slot 212 := by intro he; subst k; cases hk
   simp [ContractState.writeSlot,hh]
 have hbc (c n : Nat) : b.storageWords (.contractSlot c n) = a.storageWords (.contractSlot c n) := by
   rw [hbase]; simp [ContractState.writeSlot]
 have hbk (c : Nat) (k : StorageKey) : b.storageWords (.scoped c k) = a.storageWords (.scoped c k) := by
   rw [hbase]; simp [ContractState.writeSlot]
 have hbt : b.thisAddress = strategyOf s := by rw [hbase]; exact wi.this_eq
 have hba (n : Nat) : b.readAddrSlot n = a.readAddrSlot n := by
   rw [hbase]; simp [ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeSlot]
 have htok : b.readAddrSlot 204 = tokenOf s := (hba 204).trans wi.underlying_eq
 have hcdo : b.readAddrSlot 205 = s.thisAddress := (hba 205).trans wi.cdo_eq
 have hbkeep : Steps.AddrKeep a b := by
   refine ⟨?_,?_,?_⟩
   · rw [hbase]; rfl
   · rw [hbase]; rfl
   · intro k hk
     rw [hbase]
     cases k <;> simp [Steps.IsAddrKey] at hk
     all_goals simp [ContractState.writeSlot]
 have htkeep := hbkeep.trans (tokenHop_addrKeep hf)
 have hu : TokenConsistency b (tokenOf s) 0 2 := by
   constructor
   · simpa only [hbc,hbk,wi.underlying_eq] using wi.underlying.balances_le_supply
   · exact (b.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
 have hab : amount.val ≤ (ClaimCore.ubal b (tokenOf s) s.thisAddress).val := by
   simpa only [htok,hcdo,Core.Uint256.le_def] using hamount
 have hp := xfer_receiver_increases (ClaimCore.ubal b (tokenOf s)) s.thisAddress (strategyOf s)
   amount (b.storageWords (.contractSlot (tokenOf s).toNat 2)).val hu.balances_le_supply
   hu.supply_lt_word hab hi.1.deployment.cdo.ne_strat
 refine ⟨b,hbase,htkeep,?_,?_,?_,?_,?_⟩
 · intro n hh
   change t.storageWords (.slot n) = _
   rw [hf.hslot]
   exact hbs n hh
 · intro k hk
   rw [hf.hplain k hk,hbm k hk]
 · intro n
   rw [hf.hoc _ _ (by rw [hbt]; exact Steps.natne hi.1.deployment.cdo.ne_strat)
     (by rw [htok]; exact Steps.natne hi.1.deployment.cdo.ne_tok),hbc]
 · intro c n hc
   by_cases he : c = (tokenOf s).toNat
   · rw [he,← htok,hf.htc,hbc]
   · rw [hf.hoc _ _ (by simpa only [hbt] using hc) (by simpa only [htok] using he),hbc]
 · have he := hf.hbal (strategyOf s)
   rw [htok,hcdo,hbt] at he
   change _ ≤ (ClaimCore.ubal t (tokenOf s) (strategyOf s)).val
   rw [he,hp]
   have hold : ClaimCore.ubal b (tokenOf s) (strategyOf s) = s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) := by
     unfold ClaimCore.ubal
     rw [hbk]
     simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot]
   rw [hold]
   omega
theorem InvD_of_collection_effect {s t : ContractState} (hi : Phase4InvD s)
 (hd : DeployState (s.exitHop t s.thisAddress (strategyOf s)))
 (ha : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t)
 (hs : ∀ n,n ≠ 211 → n ≠ 212 → t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n)
 (hm : ∀ k,k.isPlainNonSlot = true → (∀ e,k ≠ .mapUint 230 e) → t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k)
 (hc : ∀ n,t.storageWords (.contractSlot s.thisAddress.toNat n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot s.thisAddress.toNat n))
 (hother : ∀ c n,c ≠ (strategyOf s).toNat → t.storageWords (.contractSlot c n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot c n))
 (hbal : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
     (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hslots (n : Nat) : out.readSlot n = s.readSlot n := exitHop_slot_of_caller_frame s t _ _ hne hc n
 have hss (n : Nat) (h211 : n ≠ 211) (hn : n ≠ 212) :
   out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [ClaimCore.exitHop_contractSlot_callee s t _ _ hne n,← ClaimCore.enterHop_slot s _ _ n]
   exact hs n h211 hn
 have hsm (k : StorageKey) (hk : k.isPlainNonSlot = true) (h230 : ∀ e,k ≠ .mapUint 230 e) :
   out.storageWords (.scoped (strategyOf s).toNat k) = s.storageWords (.scoped (strategyOf s).toNat k) := by
   rw [ClaimCore.exitHop_scoped_callee s t _ _ hne k hk,hm k hk h230,ClaimCore.enterHop_plainNonSlot s _ _ k hk]
 have hsupply (tr : Address) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,Tokens.IdleCDOTranche._totalSupply]
   by_cases hct : s.thisAddress = tr
   · subst tr
     simp only [if_pos rfl]
     exact hslots 2
   · rw [if_neg hct,if_neg hct]
     by_cases htr : tr.toNat = (strategyOf s).toNat
     · rw [htr,hss 2 (by decide +kernel) (by decide +kernel)]
     · rw [exitHop_contractSlot_third s t _ _ tr.toNat (Steps.natne (Ne.symm hct)) htr 2,hother _ _ htr]
       simp [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
         Steps.natne (Ne.symm hct),htr]
 have hback : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (out.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
   rw [exitHop_scoped_third s t _ _ (tokenOf s).toNat (Steps.natne hi.1.deployment.cdo.ne_tok.symm)
     (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
   exact hbal
 exact InvD_of_inflow_frame hi hd
   hao.this_eq hst htok haa hbb hslots hsupply hss hsm hback
theorem strategy_collectInstantWithdrawFunds_preserves_Phase4InvD_nonzero {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
 (hi : Phase4InvD s) (hz : amount ≠ 0)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ := instant_collection_frames_repaired hi hz h
 exact InvD_of_collection_effect hi (strategy_collectInstantWithdrawFunds_preserves_DeployState hi.1 h)
   ha (fun n _ hn => hs n hn) (fun k hk _ => hm k hk) hc hother hbal

theorem strategy_collectInstantWithdrawFunds_preserves_Phase4InvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 by_cases hz : amount = 0
 · subst amount
   rw [instant_collect_zero h]
   apply InvD_of_collection_effect hi
   · simpa only [instant_collect_zero h] using strategy_collectInstantWithdrawFunds_preserves_DeployState hi.1 h
   · exact Steps.AddrKeep.refl _
   · intro n _ _; rfl
   · intro k _ _; rfl
   · intro n; rfl
   · intro c n _; rfl
   · simp [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot]
 · exact strategy_collectInstantWithdrawFunds_preserves_Phase4InvD_nonzero hi hz h
theorem normal_collection_frames_repaired {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} {v : Unit} (hi : Phase4InvD s)
 (h : IdleCreditVault.collectWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ∃ b : ContractState,b = Steps.lossCollectBasisState (s.enterHop s.thisAddress (strategyOf s)) amount ∧
 Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t ∧
 (∀ n, n ≠ 211 → t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n) ∧
 (∀ k, k.isPlainNonSlot = true → (∀ e,k ≠ .mapUint 230 e) → t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k) ∧
 (∀ n, t.storageWords (.contractSlot s.thisAddress.toNat n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot s.thisAddress.toNat n)) ∧
 (∀ c n, c ≠ (strategyOf s).toNat → t.storageWords (.contractSlot c n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot c n)) ∧
 (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 have wi := strategyTokenState_enter hi.1
 have hn : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 obtain ⟨b,hbase,hamount,hf⟩ := normal_collect_transfer hn h
 have hbs (n : Nat) (h211 : n ≠ 211) : b.readSlot n = a.readSlot n := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,IdleCreditVault.pendingWithdraws,
     ContractState.readSlot,ContractState.storage,ContractState.writeSlot,ContractState.writeMapUint,h211]
 have hbm (k : StorageKey) (hk : k.isPlainNonSlot = true) (h230 : ∀ e,k ≠ .mapUint 230 e) : b.storageWords k = a.storageWords k := by
   have hh : k ≠ .slot 211 := by intro he; subst k; cases hk
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,IdleCreditVault.pendingWithdraws,
     IdleCreditVault.lossRecoveryPriceByEpoch,ContractState.writeSlot,ContractState.writeMapUint,hh,h230]
 have hbc (c n : Nat) : b.storageWords (.contractSlot c n) = a.storageWords (.contractSlot c n) := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,ContractState.writeSlot,ContractState.writeMapUint]
 have hbk (c : Nat) (k : StorageKey) : b.storageWords (.scoped c k) = a.storageWords (.scoped c k) := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,ContractState.writeSlot,ContractState.writeMapUint]
 have hbt : b.thisAddress = strategyOf s := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simpa [Steps.lossRecoveryCommitState] using wi.this_eq
 have hba (n : Nat) : b.readAddrSlot n = a.readAddrSlot n := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,ContractState.readAddrSlot,ContractState.storageAddr,
     ContractState.writeSlot,ContractState.writeMapUint]
 have htok : b.readAddrSlot 204 = tokenOf s := (hba 204).trans wi.underlying_eq
 have hcdo : b.readAddrSlot 205 = s.thisAddress := (hba 205).trans wi.cdo_eq
 have hbkeep : Steps.AddrKeep a b := by
   refine ⟨?_,?_,?_⟩
   · rw [hbase]; dsimp only [Steps.lossCollectBasisState]; split <;> rfl
   · rw [hbase]; dsimp only [Steps.lossCollectBasisState]; split <;> rfl
   · intro k hk
     rw [hbase]
     cases k <;> simp [Steps.IsAddrKey] at hk
     all_goals dsimp only [Steps.lossCollectBasisState]
     all_goals split <;> simp [Steps.lossRecoveryCommitState,ContractState.writeSlot,ContractState.writeMapUint]
 have htkeep := hbkeep.trans (tokenHop_addrKeep hf)
 have hu : TokenConsistency b (tokenOf s) 0 2 := by
   constructor
   · simpa only [hbc,hbk,wi.underlying_eq] using wi.underlying.balances_le_supply
   · exact (b.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
 have hab : amount.val ≤ (ClaimCore.ubal b (tokenOf s) s.thisAddress).val := by
   simpa only [htok,hcdo,Core.Uint256.le_def] using hamount
 have hp := xfer_receiver_increases (ClaimCore.ubal b (tokenOf s)) s.thisAddress (strategyOf s)
   amount (b.storageWords (.contractSlot (tokenOf s).toNat 2)).val hu.balances_le_supply
   hu.supply_lt_word hab hi.1.deployment.cdo.ne_strat
 refine ⟨b,hbase,htkeep,?_,?_,?_,?_,?_⟩
 · intro n hh
   change t.storageWords (.slot n) = _
   rw [hf.hslot]
   exact hbs n hh
 · intro k hk h230
   rw [hf.hplain k hk,hbm k hk h230]
 · intro n
   rw [hf.hoc _ _ (by rw [hbt]; exact Steps.natne hi.1.deployment.cdo.ne_strat)
     (by rw [htok]; exact Steps.natne hi.1.deployment.cdo.ne_tok),hbc]
 · intro c n hc
   by_cases he : c = (tokenOf s).toNat
   · rw [he,← htok,hf.htc,hbc]
   · rw [hf.hoc _ _ (by simpa only [hbt] using hc) (by simpa only [htok] using he),hbc]
 · have he := hf.hbal (strategyOf s)
   rw [htok,hcdo,hbt] at he
   change _ ≤ (ClaimCore.ubal t (tokenOf s) (strategyOf s)).val
   rw [he,hp]
   have hold : ClaimCore.ubal b (tokenOf s) (strategyOf s) = s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) := by
     unfold ClaimCore.ubal
     rw [hbk]
     simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot]
   rw [hold]
   omega

theorem strategy_collectWithdrawFunds_preserves_Phase4InvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.collectWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ := normal_collection_frames_repaired hi h
 exact InvD_of_collection_effect hi (strategy_collectWithdrawFunds_preserves_DeployState hi.1 h)
   ha (fun n hn _ => hs n hn) hm hc hother hbal

end ParetoCreditVault.Audit.Verity.Source.Invariant.CollectionClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
open ParetoCreditVault.Audit.Common.Exec
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem FundingNonvacuity.before_Phase4InvD : Phase4InvD FundingNonvacuity.before := by
  have hn : strategyOf FundingNonvacuity.before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
  have he : FundingNonvacuity.before.storageWords (.contractSlot strat.toNat 216) =
      CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) := by decide +kernel
  apply phase4InvD_of_candidate FundingNonvacuity.before_CandidateInvD
  · simpa only [APR0StampRange, hn, ho, FundingNonvacuity.strategy_words, he] using
      CE4Deployed.before_stampRange
  · exact closedPoolAPR0_of_zero FundingNonvacuity.before_receipts_zero (by decide +kernel)

/-- Nonzero collected instant funding on a nonempty-tranche repaired state. -/
theorem FundingNonvacuity.instant_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCreditVault.collectInstantWithdrawFunds ctx 1
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB FundingNonvacuity.instant_succeeds
  have hc : FundingNonvacuity.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf FundingNonvacuity.before = strat := by decide +kernel
  exact ⟨FundingNonvacuity.before,t,v,FundingNonvacuity.before_Phase4InvD,
    by simpa only [hc,hs] using run_success_iff.mp h⟩

/-- Nonzero normal funding on the same repaired state. -/
theorem FundingNonvacuity.normal_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCreditVault.collectWithdrawFunds ctx 1
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB FundingNonvacuity.normal_succeeds
  have hc : FundingNonvacuity.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf FundingNonvacuity.before = strat := by decide +kernel
  exact ⟨FundingNonvacuity.before,t,v,FundingNonvacuity.before_Phase4InvD,
    by simpa only [hc,hs] using run_success_iff.mp h⟩

/-- Witness (d) is excluded from the permitted named finalization domain.
This states the missing ledger premise explicitly rather than claiming it
has already been established as an inductive Phase4InvD conjunct. -/
theorem FinalizeReserveCE.excluded_finalization_domain :
    ¬ (Phase4InvD FinalizeReserveCE.before ∧ CollectedInstantReserveBacking FinalizeReserveCE.before) :=
  fun h => FinalizeReserveCE.excluded_collectedBacking h.2

end ParetoCreditVault.Audit.Verity.Source.Invariant


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InstantRequestClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem strategy_requestInstantWithdraw_preserves_Phase4InvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {v : Unit}
 (hi : Phase4InvD s) (hneUser : user ≠ s.thisAddress)
 (h : IdleCreditVault.requestInstantWithdraw ctx amount user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 have hf := ((strategy_requestInstantWithdraw_protected ctx amount user) a v t trivial h).1
 have hw : ClaimCore.OwnWorld a t := ⟨fun c n => hf.keys _ trivial,fun c k => hf.keys _ trivial⟩
 have ha : Steps.AddrKeep a t := by
   refine ⟨hf.this_eq,hf.sender_eq,?_⟩
   intro k hk
   cases k <;> simp [Steps.IsAddrKey] at hk
   all_goals exact hf.keys _ trivial
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := ClaimCore.exitHop_slot s t _ _ hne hw n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hflag : a.readSlot 231 ≠ 0 := by
   change a.storageWords (.slot 231) ≠ 0
   rw [ClaimCore.enterHop_slot]
   exact hi.1.initialized
 have hj := Steps.requestInstantWithdraw_success ctx amount user (run_success_iff.mpr h)
 have hjsw (k : StorageKey) : t.storageWords k = (instantRequestState a amount user).storageWords k := by rw [hj]
 have hslots (n : Nat) (hn : n ≠ 212) : t.readSlot n = a.readSlot n := by
   change t.storageWords (.slot n) = _
   rw [hjsw]
   exact instant_slots_post a amount user hflag n hn
 have hsp (n : Nat) (hn : n ≠ 212) : out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [hps,← ClaimCore.enterHop_slot s _ _ n]
   exact hslots n hn
 have hapr (u : Address) (o : Nat) : out.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) := by
   rw [hpk _ rfl, Steps.requestInstantWithdraw_frame ctx amount user (run_success_iff.mpr h) _ (by simp [Steps.InstantRequestWrites]),hek _ rfl]
 have hpre (u : Address) : activeReceiptBasis a u = receiptShareBasis s u := by
   unfold activeReceiptBasis receiptShareBasis
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl]
 have hpost (u : Address) : receiptShareBasis out u = activeReceiptBasis t u := by
   unfold receiptShareBasis activeReceiptBasis
   rw [hst]
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl]
 have hpreN : ∀ u, activeReceiptBasis a u ≤ (a.readMap 101 u).val := by
   intro u
   rw [hpre]
   change receiptShareBasis s u ≤ (a.storageWords (.map 101 u)).val
   rw [hek _ rfl]
   exact hi.2.no_orphans u
 have hpreC : activeReceiptBasis a a.sender = 0 := by
   rw [has,hpre]
   exact hi.2.cdo_no_receipts
 have hNo := instant_success_preserves_no_orphans (s := a) (t := t) (tokenConsistency_enterHop hi.1.strategy) hpreN hpreC (by simpa only [has] using hneUser) h
 have hAcct : ActiveInstantAccounting a := by
   intro e
   unfold activeInstantBucket
   dsimp only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl]
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hek (.mapChain 228 _ 0) rfl]
   exact hi.2.instant_epochs e
 have hAcctPost := instant_success_preserves_accounting hAcct h
 have hCpre : ActiveCdoNoReceipts a s.thisAddress := by
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,has] using hpreC
 have hCpost := strategy_requestInstantWithdraw_preserves_ActiveCdoNoReceipts hCpre hneUser h
 have hsupply (tr : Address) (htr : s.thisAddress ≠ tr) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,if_neg htr,Tokens.IdleCDOTranche._totalSupply]
   by_cases ht : tr.toNat = (strategyOf s).toNat
   · rw [ht,hsp 2 (by decide +kernel)]
   · exact ClaimCore.exitHop_contractSlot_other s t _ _ hne hw tr.toNat (Steps.natne htr.symm) ht 2
 refine ⟨strategy_requestInstantWithdraw_preserves_DeployState hi.1 h,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · unfold EmptyOrCheckpoint Checkpoint
   rw [haa,hsupply _ hi.1.deployment.cdo.ne_aa,hs,hs]
   exact hi.2.aa
 · unfold EmptyOrCheckpoint Checkpoint
   rw [hbb,hsupply _ hi.1.deployment.cdo.ne_bb,hs,hs]
   exact hi.2.bb
 · unfold FeeBound
   rw [hs]
   exact hi.2.fee
 · change PhaseAPR0Accounting out
   unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hs,hapr,hsp 218 (by decide +kernel),hsp 216 (by decide +kernel)]
   exact hi.2.apr0
 · intro u
   rw [hpost,hst,hpk _ rfl]
   exact hNo u
 · intro e
   change (out.storageWords (.scoped (strategyOf out).toNat (.mapUint 229 e))).val =
     ∑ u : Fin (2^160), (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 228 [(Core.Address.ofNat u.val).toNat,e.val] 0))).val
   simp only [hst]
   rw [hpk (.mapUint 229 e) rfl]
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hpk (.mapChain 228 _ 0) rfl]
   exact hAcctPost e
 · unfold ReserveBound
   rw [hst,htok,hsp _ (by decide +kernel),ClaimCore.exitHop_scoped_other s t _ _ hne hw (tokenOf s).toNat (Steps.natne hi.1.deployment.cdo.ne_tok.symm) (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
   exact hi.2.reserve
 · unfold CdoNoReceipts
   rw [hao.this_eq,hpost]
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] using hCpost


 · change APR0StampRange out
   unfold APR0StampRange
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hapr,hsp 216 (by decide +kernel)]
   exact hi.2.stamp_range
 · change ClosedPoolAPR0 out
   unfold ClosedPoolAPR0 openAPR0Principal
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hs,hapr,hsp 218 (by decide +kernel),hsp 216 (by decide +kernel)]
   exact hi.2.closed_pool

end ParetoCreditVault.Audit.Verity.Source.Invariant.InstantRequestClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InstantClaimClosure
open InstantRequestClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem strategy_claimInstantWithdrawRequest_preserves_Phase4InvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Unit}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimInstantWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := strategyToken_exit_callerSlot hi.1 hf n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hsp (n : Nat) (h103 : n ≠ 103) (h212 : n ≠ 212) (h222 : n ≠ 222) :
   out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [hps,← ClaimCore.enterHop_slot s _ _ n]
   exact Steps.claimInstantWithdrawRequest_frame hSU h (.slot n) (Or.inl rfl)
     (by intro e; simp [Steps.DefaultInstantKey,h103,h212,h222])
 have hapr (u : Address) (o : Nat) : out.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) := by
   rw [hpk _ rfl, Steps.claimInstantWithdrawRequest_frame hSU h _ (Or.inr rfl)
     (by intro e; simp [Steps.DefaultInstantKey]),hek _ rfl]
 have hpre (u : Address) : activeReceiptBasis a u = receiptShareBasis s u := by
   unfold activeReceiptBasis receiptShareBasis
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl]
 have hpost (u : Address) : receiptShareBasis out u = activeReceiptBasis t u := by
   unfold receiptShareBasis activeReceiptBasis
   rw [hst]
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl]
 have hpreN : ∀ u, activeReceiptBasis a u ≤ (a.readMap 101 u).val := by
   intro u
   rw [hpre]
   change receiptShareBasis s u ≤ (a.storageWords (.map 101 u)).val
   rw [hek _ rfl]
   exact hi.2.no_orphans u
 have hpreC : activeReceiptBasis a a.sender = 0 := by
   rw [has,hpre]
   exact hi.2.cdo_no_receipts
 have hNo := instant_claim_preserves_no_orphans hSU hpreN h
 have hAcct : ActiveInstantAccounting a := by
   intro e
   unfold activeInstantBucket
   dsimp only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl]
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hek (.mapChain 228 _ 0) rfl]
   exact hi.2.instant_epochs e
 have hAcctPost := instant_claim_preserves_accounting hSU hAcct h
 have hCpre : ActiveCdoNoReceipts a s.thisAddress := by
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,has] using hpreC
 have hCpost := instant_claim_preserves_cdo_receipts hSU hCpre h
 have hReservePre : ActiveReserveBound a := by
   have wi := strategyTokenState_enter hi.1
   unfold ActiveReserveBound
   rw [wi.underlying_eq,wi.this_eq]
   change (a.storageWords (.slot 222)).val ≤ (a.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val
   rw [ClaimCore.enterHop_slot]
   simpa [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
    hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot] using (show (s.storageWords (.contractSlot (strategyOf s).toNat 222)).val ≤
      (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val from hi.2.reserve)
 have hReservePost := instant_claim_preserves_reserve hSU hReservePre h
 have hsupply (tr : Address) (htr : s.thisAddress ≠ tr) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,if_neg htr,Tokens.IdleCDOTranche._totalSupply]
   by_cases he : tr.toNat = (strategyOf s).toNat
   · rw [he,hsp 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
   · rw [exitHop_contractSlot_other_word s t s.thisAddress (strategyOf s) tr.toNat 2
       (Steps.natne htr.symm) he,instant_claim_foreign_slots hSU h tr.toNat 2 (by change tr.toNat ≠ (strategyOf s).toNat; exact he)]
     simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       Steps.natne htr.symm,he]
 refine ⟨strategy_claimInstantWithdrawRequest_preserves_DeployState hi.1 h,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · unfold EmptyOrCheckpoint Checkpoint
   rw [haa,hsupply _ hi.1.deployment.cdo.ne_aa,hs,hs]
   exact hi.2.aa
 · unfold EmptyOrCheckpoint Checkpoint
   rw [hbb,hsupply _ hi.1.deployment.cdo.ne_bb,hs,hs]
   exact hi.2.bb
 · unfold FeeBound
   rw [hs]
   exact hi.2.fee
 · change PhaseAPR0Accounting out
   unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hs,hapr,hsp 218 (by decide +kernel) (by decide +kernel) (by decide +kernel),hsp 216 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
   exact hi.2.apr0
 · intro u
   rw [hpost,hst,hpk _ rfl]
   exact hNo u
 · intro e
   change (out.storageWords (.scoped (strategyOf out).toNat (.mapUint 229 e))).val =
     ∑ u : Fin (2^160), (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 228 [(Core.Address.ofNat u.val).toNat,e.val] 0))).val
   simp only [hst]
   rw [hpk (.mapUint 229 e) rfl]
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hpk (.mapChain 228 _ 0) rfl]
   exact hAcctPost e
 · change (out.storageWords (.contractSlot (strategyOf out).toNat 222)).val ≤
     (out.storageWords (.scoped (tokenOf out).toNat (.map 0 (strategyOf out)))).val
   rw [hst,htok,hps 222,exitHop_scoped_other_word s t s.thisAddress (strategyOf s) (tokenOf s).toNat
     (.map 0 (strategyOf s)) (Steps.natne hi.1.deployment.cdo.ne_tok.symm)
     (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
   simpa only [ActiveReserveBound,ht.this_eq,ht.underlying_eq,ClaimCore.ubal,
     ContractState.readSlot,ContractState.storage] using hReservePost
 · unfold CdoNoReceipts
   rw [hao.this_eq,hpost]
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] using hCpost


 · change APR0StampRange out
   unfold APR0StampRange
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hapr,hsp 216 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
   exact hi.2.stamp_range
 · change ClosedPoolAPR0 out
   unfold ClosedPoolAPR0 openAPR0Principal
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hs,hapr,hsp 218 (by decide +kernel) (by decide +kernel) (by decide +kernel),hsp 216 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
   exact hi.2.closed_pool

theorem cdo_claimInstantWithdrawRequest_preserves_Phase4InvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : Phase4InvD s)
 (h : Cdo.IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) :
 Phase4InvD t := by
 simp only [Cdo.IdleCDOEpochVariant.claimInstantWithdrawRequest,
  Cdo.IdleCDOEpochVariant._strategyClaimInstantWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel allowed q1 hAllowed
 obtain ⟨rfl,rfl⟩ := getStorage_inv hAllowed
 peel guard q2 hGuard
 cases guard
 obtain ⟨_,rfl⟩ := Steps.stopEpoch_checkNotAllowed_success _ _ _ hGuard
 peel strat q3 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q4 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp h
 exact strategy_claimInstantWithdrawRequest_preserves_Phase4InvD hi hq

end ParetoCreditVault.Audit.Verity.Source.Invariant.InstantClaimClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem ClaimNonvacuity.apr0_words (instant : Bool) (u : Address) (o : Nat) :
    (ClaimNonvacuity.before instant).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] o)) =
      CE4Deployed.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] o)) := by
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  cases instant <;> simp [ClaimNonvacuity.before, Links.writeKey, ContractState.writeSlot, hs, ht]

theorem ClaimNonvacuity.before_Phase4InvD (instant : Bool) : Phase4InvD (ClaimNonvacuity.before instant) := by
  apply phase4InvD_of_candidate (ClaimNonvacuity.before_CandidateInvD instant)
  · have hn : strategyOf (ClaimNonvacuity.before instant) = strat := by cases instant <;> decide +kernel
    have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
    have he : (ClaimNonvacuity.before instant).storageWords (.contractSlot strat.toNat 216) =
        CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) := by cases instant <;> decide +kernel
    simpa only [APR0StampRange,hn,ho,ClaimNonvacuity.apr0_words,he] using CE4Deployed.before_stampRange
  · intro _ _
    constructor
    · cases instant <;> decide +kernel
    · simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, ClaimNonvacuity.open_principal_zero]
      exact Finset.sum_const_zero

theorem RequestNonvacuity.instant_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    RequestNonvacuity.user ≠ s.thisAddress ∧
    IdleCreditVault.requestInstantWithdraw ctx 1000000000 RequestNonvacuity.user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB RequestNonvacuity.instant_succeeds
  exact ⟨CE4Deployed.before,t,v,CE4Deployed.before_Phase4InvD,by decide +kernel,run_success_iff.mp h⟩

theorem ClaimNonvacuity.instant_cdo_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB ClaimNonvacuity.instant_cdo_succeeds
  exact ⟨ClaimNonvacuity.before true,t,v,ClaimNonvacuity.before_Phase4InvD true,run_success_iff.mp h⟩

theorem ClaimNonvacuity.instant_strategy_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCreditVault.claimInstantWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB ClaimNonvacuity.instant_strategy_succeeds
  have hc : (ClaimNonvacuity.before true).thisAddress = cdo := by decide +kernel
  have hs : strategyOf (ClaimNonvacuity.before true) = strat := by decide +kernel
  exact ⟨ClaimNonvacuity.before true,t,v,ClaimNonvacuity.before_Phase4InvD true,
    by simpa only [hc,hs] using run_success_iff.mp h⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant








namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem RequestNonvacuity.normal_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    RequestNonvacuity.user ≠ s.thisAddress ∧
    IdleCreditVault.requestWithdraw ctx 1000000 RequestNonvacuity.user 1000000
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB RequestNonvacuity.normal_succeeds
  have href : RefinesPareto ctx CE4Deployed.before.thisAddress
      (strategyOf CE4Deployed.before) (tokenOf CE4Deployed.before) := by
    change RefinesPareto ctx cdo strat tok
    exact pareto_refines cdo strat tok
  exact ⟨CE4Deployed.before,t,v,CE4Deployed.before_Phase4InvD,href,by decide +kernel,run_success_iff.mp h⟩

theorem CdoRequestNonvacuity.before_Phase4InvD : Phase4InvD CdoRequestNonvacuity.before := by
  apply phase4InvD_of_candidate CdoRequestNonvacuity.before_CandidateInvD
  · intro u
    have hn : strategyOf CdoRequestNonvacuity.before = strat := by decide +kernel
    have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
    have he : CdoRequestNonvacuity.before.storageWords (.contractSlot strat.toNat 216) =
        CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) := by decide +kernel
    simpa only [hn,ho,CdoRequestNonvacuity.strategy_words,he]
      using CE4Deployed.before_stampRange u
  · exact closedPoolAPR0_of_zero CdoRequestNonvacuity.before_receipts_zero (by decide +kernel)

theorem CdoRequestNonvacuity.repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    CdoDoesNotRequestItself s ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB CdoRequestNonvacuity.succeeds
  exact ⟨CdoRequestNonvacuity.before,t,v,CdoRequestNonvacuity.before_Phase4InvD,
    by unfold CdoDoesNotRequestItself; decide +kernel,run_success_iff.mp h⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
/-- The expected borrower-default witness is inside the repaired entry
domain: its running pool is open and all APR0 stamps are zero. -/
theorem StopPhaseCE.before_Phase4InvD : Phase4InvD StopPhaseCE.before := by
  apply phase4InvD_of_candidate StopPhaseCE.before_CandidateInvD
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hn : strategyOf StopPhaseCE.before = strat := by decide +kernel
    have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
    have hz : StopPhaseCE.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) =
        CE4Deployed.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) := by
      rw [StopPhaseCE.scoped_words]
      have hs : strat.toNat = 3 := by decide +kernel
      simp [AprPrepareCE.before,LegacyReset.before,Links.writeKey,ContractState.writeSlot,
        ContractState.writeContractSlot,ContractState.withStorageWords,hs]
    rw [hn,hz]
    apply Core.Uint256.ext
    have hr := (CE4Deployed.before_stampRange u).1
    have he : CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) = 0 := by decide +kernel
    rw [ho,he] at hr
    exact Nat.eq_zero_of_le_zero hr
  · intro he _
    have hx := StopPhaseCE.entry_fields.2.1
    rw [he] at hx
    exact False.elim ((by decide +kernel : (0 : Uint256) ≠ 1000) hx)

/-- Default preparation is reachable from the repaired entry domain and
leaves the permitted zero-total upper bound against surviving principal. -/
theorem StopPhaseCE.phase_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.stopEpoch ctx 7 0 s = .success v t ∧ PhaseAPR0Accounting t := by
  obtain ⟨v,h⟩ := StopPhaseCE.actual_success
  exact ⟨StopPhaseCE.before,StopPhaseCE.after,v,StopPhaseCE.before_Phase4InvD,h,StopPhaseCE.after_phaseAPR0⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem DepositNonvacuity.before_Phase4InvD : Phase4InvD DepositNonvacuity.before := by
  have hn : strategyOf DepositNonvacuity.before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
  have he : DepositNonvacuity.before.storageWords (.contractSlot strat.toNat 216) =
      CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) := by decide +kernel
  apply phase4InvD_of_candidate DepositNonvacuity.before_CandidateInvD
  · simpa only [APR0StampRange, hn, ho, DepositNonvacuity.strategy_words, he] using
      CE4Deployed.before_stampRange
  · exact closedPoolAPR0_of_zero DepositNonvacuity.before_receipts_zero (by decide +kernel)

theorem DepositNonvacuity.creditAA_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOCreditVault.depositAA ctx 1000000 s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB DepositNonvacuity.creditAA_succeeds
  exact ⟨DepositNonvacuity.before,t,v,DepositNonvacuity.before_Phase4InvD,run_success_iff.mp h⟩

theorem DepositNonvacuity.creditBB_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOCreditVault.depositBB ctx 1000000 s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB DepositNonvacuity.creditBB_succeeds
  exact ⟨DepositNonvacuity.before,t,v,DepositNonvacuity.before_Phase4InvD,run_success_iff.mp h⟩

theorem DepositNonvacuity.epochAA_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositAA ctx 1000000 s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB DepositNonvacuity.epochAA_succeeds
  exact ⟨DepositNonvacuity.before,t,v,DepositNonvacuity.before_Phase4InvD,run_success_iff.mp h⟩

theorem DepositNonvacuity.epochBB_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositBB ctx 1000000 s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB DepositNonvacuity.epochBB_succeeds
  exact ⟨DepositNonvacuity.before,t,v,DepositNonvacuity.before_Phase4InvD,run_success_iff.mp h⟩

theorem cdo_depositDuringEpoch_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositDuringEpoch ctx 1000000 aa s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB CE4Deployed.succeeds_true
  exact ⟨CE4Deployed.before,t,v,CE4Deployed.before_Phase4InvD,run_success_iff.mp h⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem invD_repaired_nonvacuous : ∃ s : ContractState, Phase4InvD s :=
  ⟨CE4Deployed.before, CE4Deployed.before_Phase4InvD⟩

theorem ClaimNonvacuity.normal_cdo_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB ClaimNonvacuity.normal_cdo_succeeds
  exact ⟨ClaimNonvacuity.before false,t,v,ClaimNonvacuity.before_Phase4InvD false,run_success_iff.mp h⟩

theorem ClaimNonvacuity.normal_strategy_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB ClaimNonvacuity.normal_strategy_succeeds
  have hc : (ClaimNonvacuity.before false).thisAddress = cdo := by decide +kernel
  have hs : strategyOf (ClaimNonvacuity.before false) = strat := by decide +kernel
  exact ⟨ClaimNonvacuity.before false,t,v,ClaimNonvacuity.before_Phase4InvD false,
    by simpa only [hc,hs] using run_success_iff.mp h⟩

theorem FinalizationNonvacuity.before_Phase4InvD : Phase4InvD FinalizationNonvacuity.before := by
  have hn : strategyOf FinalizationNonvacuity.before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
  have he : FinalizationNonvacuity.before.storageWords (.contractSlot strat.toNat 216) =
      CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) := by decide +kernel
  apply phase4InvD_of_candidate FinalizationNonvacuity.before_CandidateInvD
  · simpa only [APR0StampRange,hn,ho,FinalizationNonvacuity.strategy_words,he] using
      CE4Deployed.before_stampRange
  · exact closedPoolAPR0_of_zero FinalizationNonvacuity.before_receipts_zero (by decide +kernel)

theorem FinalizationNonvacuity.before_collectedBacking :
    CollectedInstantReserveBacking FinalizationNonvacuity.before :=
  collectedInstantReserveBacking_of_zero_pending (by decide +kernel)

theorem FinalizationNonvacuity.cdo_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    CollectedInstantReserveBacking s ∧
    IdleCDOEpochVariant.finalizeDefault ctx 1000000 user s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB FinalizationNonvacuity.cdo_succeeds
  exact ⟨FinalizationNonvacuity.before,t,v,FinalizationNonvacuity.before_Phase4InvD,
    FinalizationNonvacuity.before_collectedBacking,run_success_iff.mp h⟩

theorem FinalizationNonvacuity.strategy_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    CollectedInstantReserveBacking s ∧
    IdleCreditVault.finalizeDefaultRecovery ctx 1000000 user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB FinalizationNonvacuity.strategy_succeeds
  have hc : FinalizationNonvacuity.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf FinalizationNonvacuity.before = strat := by decide +kernel
  exact ⟨FinalizationNonvacuity.before,t,v,FinalizationNonvacuity.before_Phase4InvD,
    FinalizationNonvacuity.before_collectedBacking,by simpa only [hc,hs] using run_success_iff.mp h⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CreditDepositRunningCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before := StopPhaseCE.before
def entry (bbEntry : Bool) := if bbEntry then IdleCDOCreditVault.depositBB ctx 1 else IdleCDOCreditVault.depositAA ctx 1
def result (bbEntry : Bool) := (entry bbEntry).run before
def after (bbEntry : Bool) := match result bbEntry with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem before_Phase4InvD : Phase4InvD before := StopPhaseCE.before_Phase4InvD

theorem succeeds (bbEntry : Bool) : okB (result bbEntry) = true := by
  cases bbEntry <;> decide +kernel

theorem actual_success (bbEntry : Bool) : ∃ v, entry bbEntry before = .success v (after bbEntry) := by
  obtain ⟨v,t,h⟩ := ok_of_okB (succeeds bbEntry)
  have ht : after bbEntry = t := by simp [after,h]
  exact ⟨v,by simpa only [ht] using run_success_iff.mp h⟩

theorem before_fields : before.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 1 ∧
    before.storageWords (.contractSlot strat.toNat 218) = 200 ∧
    before.storageWords (.contractSlot strat.toNat 216) = 0 := by decide +kernel

theorem after_fields (bbEntry : Bool) : strategyOf (after bbEntry) = strat ∧
    (after bbEntry).storageWords (.contractSlot strat.toNat 218) = 200 ∧
    (after bbEntry).storageWords (.contractSlot strat.toNat 216) = 1 ∧
    (after bbEntry).readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
  cases bbEntry <;> decide +kernel

theorem stamp_kept (bbEntry : Bool) (u : Address) :
    (after bbEntry).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) =
      before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) := by
  obtain ⟨v,h⟩ := actual_success bbEntry
  have hw : CdoWired strat tok aa bb before := by
    simpa only [show strategyOf before = strat from by decide +kernel,
      show tokenOf before = tok from by decide +kernel,
      show aaOf before = aa from by decide +kernel,
      show bbOf before = bb from by decide +kernel] using before_Phase4InvD.1.deployment.cdo
  have hc : before.thisAddress = cdo := by decide +kernel
  have href : RefinesPareto ctx before.thisAddress strat tok := by
    rw [hc]; exact pareto_refines cdo strat tok
  cases bbEntry
  · exact depositAA_frame href hw h _ (by simp [OwnAlias,hc]; decide +kernel) (by rfl)
      (by simp [DepositW,AccW])
  · exact depositBB_frame href hw h _ (by simp [OwnAlias,hc]; decide +kernel) (by rfl)
      (by simp [DepositW,AccW])

theorem open_principal_zero (bbEntry : Bool) (u : Address) : openAPR0Principal (after bbEntry) u = 0 := by
  have hr := (before_Phase4InvD.2.stamp_range u).1
  have hs : strategyOf before = strat := by decide +kernel
  rw [hs,before_fields.2.2] at hr
  have hz : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 :=
    Core.Uint256.ext (Nat.eq_zero_of_le_zero hr)
  have hstamp : (after bbEntry).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 :=
    (stamp_kept bbEntry u).trans hz
  have hepoch : (after bbEntry).storageWords (.contractSlot strat.toNat IdleCreditVault.epochNumber.slot) = 1 := by
    simpa only [IdleCreditVault.epochNumber] using (after_fields bbEntry).2.2.1
  unfold openAPR0Principal
  apply if_neg
  rw [(after_fields bbEntry).1,hstamp,hepoch]
  decide +kernel

theorem after_not_Phase4InvD (bbEntry : Bool) : ¬ Phase4InvD (after bbEntry) := by
  intro hi
  have h := hi.2.apr0.1 (after_fields bbEntry).2.2.2
  unfold OpenAPR0Accounting at h
  simp only [IdleCreditVault.apr0TotalPrincipal] at h
  simp_rw [open_principal_zero] at h
  rw [Finset.sum_const_zero,(after_fields bbEntry).1,(after_fields bbEntry).2.1] at h
  contradiction

theorem credit_depositAA_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
    IdleCDOCreditVault.depositAA ctx 1 s = .success v t ∧ ¬ Phase4InvD t := by
  obtain ⟨v,h⟩ := actual_success false
  exact ⟨before,after false,v,before_Phase4InvD,h,after_not_Phase4InvD false⟩

theorem credit_depositBB_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
    IdleCDOCreditVault.depositBB ctx 1 s = .success v t ∧ ¬ Phase4InvD t := by
  obtain ⟨v,h⟩ := actual_success true
  exact ⟨before,after true,v,before_Phase4InvD,h,after_not_Phase4InvD true⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.CreditDepositRunningCE


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FundedTranchesNonvacuity
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.StopWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := FundedStopNonvacuity.before.writeContractSlot aaAddr.toNat 2 50
  let s := s.writeContractSlot bbAddr.toNat 2 50
  let s := s.writeSlot IdleCDOEpochVariant.lastNAVBB.slot 100
  s.writeSlot IdleCDOEpochVariant.priceBB.slot 1000000000000000000

theorem strategy_words (k : StorageKey) :
    before.storageWords (.scoped stratAddr.toNat k) =
      FundedStopNonvacuity.before.storageWords (.scoped stratAddr.toNat k) := by
  have ha : aaAddr.toNat = 5 := by decide +kernel
  have hb : bbAddr.toNat = 6 := by decide +kernel
  have hs : stratAddr.toNat = 3 := by decide +kernel
  simp [before,ContractState.writeSlot,ContractState.writeContractSlot,
    ContractState.withStorageWords,ha,hb,hs]

theorem underlying_words (k : StorageKey) :
    before.storageWords (.scoped tokAddr.toNat k) =
      FundedStopNonvacuity.before.storageWords (.scoped tokAddr.toNat k) := by
  have ha : aaAddr.toNat = 5 := by decide +kernel
  have hb : bbAddr.toNat = 6 := by decide +kernel
  have ht : tokAddr.toNat = 4 := by decide +kernel
  simp [before,ContractState.writeSlot,ContractState.writeContractSlot,
    ContractState.withStorageWords,ha,hb,ht]

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = stratAddr := by decide +kernel
  have ho : strategyOf FundedStopNonvacuity.before = stratAddr := by decide +kernel
  simpa only [ReceiptWordsZero,hn,ho,strategy_words] using FundedStopNonvacuity.before_receipts_zero

theorem before_deployState : DeployState before := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tokAddr := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot tokAddr.toNat 2) =
          FundedStopNonvacuity.before.storageWords (.contractSlot tokAddr.toNat 2) := by decide +kernel
      simpa only [Tokens.ERC20._balances, Tokens.ERC20._totalSupply,underlying_words,hSupply]
        using FundedStopNonvacuity.underlying_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot tokAddr.toNat 2)).isLt
  · have hn : strategyOf before = stratAddr := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot stratAddr.toNat 103) =
          FundedStopNonvacuity.before.storageWords (.contractSlot stratAddr.toNat 103) := by decide +kernel
      simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,strategy_words,hSupply]
        using FundedStopNonvacuity.strategy_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot stratAddr.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_Phase4InvD : Phase4InvD before := by
  refine ⟨before_deployState,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · right; unfold Checkpoint; decide +kernel
  · right; unfold Checkpoint; decide +kernel
  · unfold FeeBound; decide +kernel
  · exact phaseAPR0Accounting_of_identity (openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel))
  · exact noOrphanReceipts_of_zero before_receipts_zero
  · exact (receiptAccounting_of_zero before_receipts_zero (by decide +kernel)).instant
  · unfold ReserveBound; decide +kernel
  · exact cdoNoReceipts_of_zero before_receipts_zero
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hn : strategyOf before = stratAddr := by decide +kernel
    rw [hn,strategy_words]
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [FundedStopNonvacuity.before,StopFundedWitness.fundedState,StopFundedWitness.word,
      stopState,Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,ha,hb,hs,ht,hc,hbor,
      IdleCreditVault._balances,IdleCreditVault._totalSupply,IdleCreditVault.pendingWithdraws,
      IdleCreditVault.defaultRecoveryInitialized,IdleCreditVault.maxApr]
  · exact closedPoolAPR0_of_zero before_receipts_zero (by decide +kernel)

theorem nonzero_tranches : (Price1Proof.supplyOf before aaAddr).val = 50 ∧
    (Price1Proof.supplyOf before bbAddr).val = 50 := by decide +kernel

def result := (IdleCDOEpochVariant.stopEpoch FundedStopNonvacuity.ctx 7 0).run before

theorem succeeds : ParetoCreditVault.Audit.Verity.Source.Steps.Witness.okB result = true := by decide +kernel

theorem stop_nonvacuous : ∃ s t, Phase4InvD s ∧
    (Price1Proof.supplyOf s (aaOf s)).val ≠ 0 ∧
    (Price1Proof.supplyOf s (bbOf s)).val ≠ 0 ∧
    IdleCDOEpochVariant.stopEpoch FundedStopNonvacuity.ctx 7 0 s = .success () t := by
  obtain ⟨v,t,h⟩ := ParetoCreditVault.Audit.Verity.Source.Steps.Witness.ok_of_okB succeeds
  cases v
  exact ⟨before,t,before_Phase4InvD,by decide +kernel,by decide +kernel,run_success_iff.mp h⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.FundedTranchesNonvacuity


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeSelfRecoveryCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := FinalizationNonvacuity.before.writeContractSlot tok.toNat Tokens.ERC20._totalSupply.slot 100000001
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 1
  let s := Links.writeKey s (.scoped tok.toNat (.map2 1 strat strat)) 1
  s.writeContractSlot strat.toNat IdleCreditVault.defaultRecoveryReserve.slot 1

theorem strategy_words (k : StorageKey) : before.storageWords (.scoped strat.toNat k) =
    FinalizationNonvacuity.before.storageWords (.scoped strat.toNat k) := by
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  simp [before,Links.writeKey,ContractState.writeContractSlot,ContractState.withStorageWords,hs,ht]

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf FinalizationNonvacuity.before = strat := by decide +kernel
  simpa only [ReceiptWordsZero,hn,ho,strategy_words] using FinalizationNonvacuity.before_receipts_zero

theorem underlying_consistent : TokenConsistency before tok 0 2 := by
  apply tokenConsistency_of_two_balances RequestResetCE.requester SendReserveCE.stratIndex 100000000 1
  · intro u
    have hi := RequestResetCE.address_index u
    have hu := SendReserveCE.address_strat_index u
    have hv : (100000000 : Uint256).val = 100000000 := by decide +kernel
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hb : bb.toNat = 2 := by decide +kernel
    simp [before,FinalizationNonvacuity.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
      Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
      ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,
      Tokens.ERC20._balances,Tokens.ERC20._totalSupply,Tokens.ERC20._allowances,
      ERC20Upgradeable._allowances,IdleCreditVault.defaultRecoveryInitialized,hs,ht,hc,ha,hb,hi,hu,hv]
    split_ifs <;> simp_all
  · decide +kernel

theorem before_deployState : DeployState before := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tok := by decide +kernel
    simpa only [hn,Tokens.ERC20._balances,Tokens.ERC20._totalSupply] using underlying_consistent
  · have hn : strategyOf before = strat := by decide +kernel
    have ho : strategyOf FinalizationNonvacuity.before = strat := by decide +kernel
    have he : before.storageWords (.contractSlot strat.toNat 103) =
        FinalizationNonvacuity.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
    constructor
    · simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,hn,ho,strategy_words,he]
        using FinalizationNonvacuity.before_deployState.strategy.balances_le_supply
    · exact (before.storageWords (.contractSlot (strategyOf before).toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_Phase4InvD : Phase4InvD before := by
  refine ⟨before_deployState,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · exact phaseAPR0Accounting_of_identity (openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel))
  · exact noOrphanReceipts_of_zero before_receipts_zero
  · exact (receiptAccounting_of_zero before_receipts_zero (by decide +kernel)).instant
  · unfold ReserveBound; decide +kernel
  · exact cdoNoReceipts_of_zero before_receipts_zero
  · have hn : strategyOf before = strat := by decide +kernel
    have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
    have he : before.storageWords (.contractSlot strat.toNat 216) =
        CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) := by decide +kernel
    simpa only [APR0StampRange,hn,ho,strategy_words,FinalizationNonvacuity.strategy_words,he]
      using CE4Deployed.before_stampRange
  · exact closedPoolAPR0_of_zero before_receipts_zero (by decide +kernel)

theorem before_collectedBacking : CollectedInstantReserveBacking before :=
  collectedInstantReserveBacking_of_zero_pending (by decide +kernel)

def result := (IdleCDOEpochVariant.finalizeDefault ctx 1 strat).run before
def after := match result with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem succeeds : okB result = true := by decide +kernel

theorem actual_success : IdleCDOEpochVariant.finalizeDefault ctx 1 strat before = .success () after := by
  obtain ⟨v,t,h⟩ := ok_of_okB succeeds
  cases v
  have ht : after = t := by simp [after,h]
  simpa only [ht] using run_success_iff.mp h

theorem after_cash : after.storageWords (.scoped tok.toNat (.map 0 strat)) = 1 ∧
    after.storageWords (.contractSlot strat.toNat 222) = 2 := by decide +kernel

theorem after_not_Phase4InvD : ¬ Phase4InvD after := by
  intro hi
  have h := hi.2.reserve
  have hs : strategyOf after = strat := by decide +kernel
  have ht : tokenOf after = tok := by decide +kernel
  unfold ReserveBound at h
  simp only [IdleCreditVault.defaultRecoveryReserve,Tokens.ERC20._balances] at h
  rw [hs,ht,after_cash.2,after_cash.1] at h
  exact (by decide +kernel : ¬ ((2 : Uint256).val ≤ (1 : Uint256).val)) h

/-- Collected-instant backing does not imply that a declared recovered
amount brings new cash when the recovery source is the strategy itself. -/
theorem cdo_finalizeDefault_breaks_collected_domain : ∃ s t, Phase4InvD s ∧
    CollectedInstantReserveBacking s ∧
    IdleCDOEpochVariant.finalizeDefault ctx 1 strat s = .success () t ∧ ¬ Phase4InvD t :=
  ⟨before,after,before_Phase4InvD,before_collectedBacking,actual_success,after_not_Phase4InvD⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeSelfRecoveryCE


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps APR0Closure InstantRequestClosure
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem word_add_le (x y : Uint256) : (EVM.Uint256.add x y).val ≤ x.val + y.val := by
 change (x.val + y.val) % Core.Uint256.modulus ≤ _
 exact Nat.mod_le _ _

theorem settlement_basis_le (s : ContractState) (user u : Address) :
 activeReceiptBasis (apr0SettledState s user) u ≤ activeReceiptBasis s u := by
 unfold apr0SettledState
 dsimp only
 split
 · exact Nat.le_refl _
 · split
   · exact Nat.le_refl _
   · by_cases hu : u = user
     · subst u
       have hh := word_add_le (s.readMapChain 219 [user.toNat] 2) (s.readMapChain 219 [user.toNat] 0)
       dsimp only [ContractState.readMapChain,ContractState.storageMapChain] at hh
       split_ifs <;> simp [activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.writeMapChain,ContractState.readMapChain,ContractState.storageMapChain,ContractState.withStorageWords] <;> first | contradiction | omega
     · have hn : u.toNat ≠ user.toNat := Steps.natne hu
       split_ifs <;> simp [activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.writeMapChain,ContractState.readMapChain,ContractState.storageMapChain,ContractState.withStorageWords,hn]

theorem apr0_request_basis_le (s : ContractState) (amount : Uint256) (user u : Address) :
 activeReceiptBasis (apr0RequestState s amount user) u ≤ activeReceiptBasis s u + if u = user then amount.val else 0 := by
 have hh := settlement_basis_le s user u
 unfold apr0RequestState
 dsimp only
 by_cases hu : u = user
 · subst u
   have hb := word_add_le ((apr0SettledState s user).readMapChain 219 [user.toNat] 0) amount
   dsimp only [ContractState.readMapChain,ContractState.storageMapChain] at hb
   split_ifs <;> simp [activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.writeMapChain,ContractState.readMapChain,ContractState.storageMapChain,ContractState.withStorageWords] <;> simp only [activeReceiptBasis,ContractState.readMapChain,ContractState.storageMapChain,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords] at hh <;> first | contradiction | omega
 · have hn : u.toNat ≠ user.toNat := Steps.natne hu
   split_ifs <;> simp [activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.writeMapChain,ContractState.readMapChain,ContractState.storageMapChain,ContractState.withStorageWords,hn,hu] <;> exact hh

theorem strategy_move_basis (s : ContractState) (burn mint : Uint256) (user u : Address) :
 activeReceiptBasis (strategyMoveState s burn mint user) u = activeReceiptBasis s u := by
 simp [activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]

theorem normal_basis_le (s : ContractState) (amount principal endDate : Uint256) (user u : Address) :
 activeReceiptBasis (normalWithdrawState s amount user principal endDate) u ≤ activeReceiptBasis s u + if u = user then amount.val else 0 := by
 by_cases he : endDate = 0
 · have hh := word_add_le (s.readMap 209 user) amount
   by_cases hu : u = user
   · subst u
     simp [normalWithdrawState,he,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]
     dsimp only [ContractState.readMap,ContractState.storageMap] at hh
     omega
   · simp [normalWithdrawState,he,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords,hu]
 · by_cases ha : s.readSlot 217 = 0
   · have hh := apr0_request_basis_le (mapState ((strategyMoveState s principal amount user).writeSlot 211 (EVM.Uint256.add (s.readSlot 211) amount)) 215 user (s.readSlot 216)) amount user u
     simpa [normalWithdrawState,he,ha,IdleCreditVault.unscaledApr,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords] using hh
   · have hh := word_add_le (s.readMap 209 user) amount
     by_cases hu : u = user
     · subst u
       simp [normalWithdrawState,he,ha,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]
       dsimp only [ContractState.readMap,ContractState.storageMap] at hh
       omega
     · simp [normalWithdrawState,he,ha,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords,hu]

theorem withdraw_basis_le (s : ContractState) (amount principal endDate : Uint256) (user u : Address)
 (hinit : s.readSlot 231 ≠ 0) :
 activeReceiptBasis (strategyWithdrawState s amount user principal endDate) u ≤ activeReceiptBasis s u + if u = user then amount.val else 0 := by
 have hi : requestInitializedState s = s := by simp [requestInitializedState,hinit]
 by_cases hz : amount = 0
 · simp [strategyWithdrawState,hi,hz]
 · by_cases hf : s.readSlot 225 = 0
   · simpa only [strategyWithdrawState,hi,bne_iff_ne,beq_iff_eq,if_neg hz,if_neg (not_not_intro hf)] using normal_basis_le s amount principal endDate user u
   · by_cases hu : u = user
     · subst u
       simp [strategyWithdrawState,hi,hz,hf,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]
       omega
     · simp [strategyWithdrawState,hi,hz,hf,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords,hu]
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem apr0_request_map101 (s : ContractState) (amount : Uint256) (user u : Address) :
 (apr0RequestState s amount user).readMap 101 u = s.readMap 101 u := by
 exact apr0RequestState_frame _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp)

theorem normal_request_map101 (s : ContractState) (amount principal endDate : Uint256) (user u : Address) :
 (normalWithdrawState s amount user principal endDate).readMap 101 u = (strategyMoveState s principal amount user).readMap 101 u := by
 unfold normalWithdrawState
 dsimp only
 split
 · rw [apr0_request_map101]
   split_ifs <;> simp [mapState,ContractState.readMap,ContractState.storageMap,ContractState.writeSlot]
 · split_ifs <;> simp [mapState,ContractState.readMap,ContractState.storageMap,ContractState.writeSlot,ContractState.writeMapChain]

theorem strategy_move_balance (s : ContractState) (burn mint : Uint256) (user u : Address) (hne : user ≠ s.sender) :
 (strategyMoveState s burn mint user).readMap 101 u =
 if u = user then EVM.Uint256.add (s.readMap 101 u) mint
 else if u = s.sender then EVM.Uint256.sub (s.readMap 101 u) burn else s.readMap 101 u := by
 by_cases hu : u = user
 · subst u
   simp [strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.writeMap,ContractState.writeSlot,hne]
 · simp [strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.writeMap,ContractState.writeSlot,hu]
   split_ifs <;> simp_all

theorem withdraw_request_balance (s : ContractState) (amount principal endDate : Uint256) (user u : Address)
 (hinit : s.readSlot 231 ≠ 0) (hne : user ≠ s.sender) (hz : amount ≠ 0) :
 (strategyWithdrawState s amount user principal endDate).readMap 101 u =
 if u = user then EVM.Uint256.add (s.readMap 101 u) amount
 else if u = s.sender then EVM.Uint256.sub (s.readMap 101 u) (if s.readSlot 225 ≠ 0 then amount else principal) else s.readMap 101 u := by
 have hi : requestInitializedState s = s := by simp [requestInitializedState,hinit]
 unfold strategyWithdrawState
 rw [hi]
 simp only [beq_iff_eq,bne_iff_ne,if_neg hz]
 by_cases hf : s.readSlot 225 ≠ 0
 · rw [if_pos hf]
   change (mapState (strategyMoveState s amount amount user) 227 user amount).readMap 101 u = _
   have hm : (mapState (strategyMoveState s amount amount user) 227 user amount).readMap 101 u = (strategyMoveState s amount amount user).readMap 101 u := by
     simp [mapState,ContractState.readMap,ContractState.storageMap]
   rw [hm,strategy_move_balance s amount amount user u hne,if_pos hf]
 · rw [if_neg hf,normal_request_map101,strategy_move_balance s principal amount user u hne,if_neg hf]
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps APR0Closure
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem strategy_requestWithdraw_preserves_apr0_domain {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount principal : Uint256} {user : Address} {v : Unit}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : Phase4InvD s)
 (h : IdleCreditVault.requestWithdraw ctx amount user principal (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 PhaseAPR0Accounting (s.exitHop t s.thisAddress (strategyOf s)) ∧
 APR0StampRange (s.exitHop t s.thisAddress (strategyOf s)) ∧
 ClosedPoolAPR0 (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 have hf := ((strategy_requestWithdraw_protected ctx amount principal user) a v t trivial h).1
 have hw := strategyRequestFrame_ownWorld hf
 have ha := strategyRequestFrame_addrKeep hf
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := ClaimCore.exitHop_slot s t _ _ hne hw n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hes (n : Nat) : a.readSlot n = s.storageWords (.contractSlot (strategyOf s).toNat n) := ClaimCore.enterHop_slot s _ _ n
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have hflag : a.readSlot 231 ≠ 0 := by rw [hes]; exact hi.1.initialized
 have hcaller : a.sender = s.thisAddress := rfl
 have hstrategy : a.thisAddress ≠ s.thisAddress := hi.1.deployment.cdo.ne_strat.symm
 have hec : a.storageWords (.contractSlot s.thisAddress.toNat 290) = s.readSlot 290 := by
   simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,ContractState.readSlot,ContractState.storage,hne]
 have hpre : ActivePhaseAccounting a (s.readSlot IdleCDOEpochVariant.defaulted.slot) := by
   unfold ActivePhaseAccounting ActiveAPR0Accounting activeOpenPrincipal
   dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
   simp only [hes,hek (.mapChain 219 _ _) rfl]
   exact hi.2.apr0
 have hr : ActiveStampRange a := by
   unfold ActiveStampRange
   dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
   simp only [hes,hek (.mapChain 219 _ _) rfl]
   exact hi.2.stamp_range
 have hc : ActiveClosedPool a (a.storageWords (.contractSlot s.thisAddress.toNat 290)) (s.readSlot IdleCDOEpochVariant.defaulted.slot) := by
   unfold ActiveClosedPool activeOpenPrincipal
   dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
   simp only [hec,hes,hek (.mapChain 219 _ _) rfl]
   exact hi.2.closed_pool
 have hp := public_request_preserves_domain href amount user principal _ hpre hr hcaller hstrategy hflag h
 have hcp := public_request_preserves_closedPool href amount user principal _ hc hcaller hstrategy hflag h
 constructor
 · change PhaseAPR0Accounting out
   unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [hst,hs,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hps,hpk (.mapChain 219 _ _) rfl]
   exact hp.1
 constructor
 · change APR0StampRange out
   unfold APR0StampRange
   simp only [hst,hps,hpk (.mapChain 219 _ _) rfl]
   exact hp.2
 · change ClosedPoolAPR0 out
   unfold ClosedPoolAPR0 openAPR0Principal
   simp only [hst,hs,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hps,hpk (.mapChain 219 _ _) rfl]
   rw [hec] at hcp
   exact hcp
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem burn_mint_recipient_bound {s b m : ContractState} {user src : Address} {burn amount : Uint256} {v w : Unit}
 (hi : ActiveTokenConsistency s 101 103) (hne : user ≠ src)
 (hb : IdleCreditVault._burn src burn s = .success v b)
 (hm : IdleCreditVault._mint user amount b = .success w m) :
 (s.readMap 101 user).val + amount.val < Core.Uint256.modulus := by
 have hc := strategy_burn_preserves_activeTokenConsistency hi hb
 have hsup := strategy_mint_checked hm
 have hbal := active_balance_le_supply hc user
 have hf := (strategyBurn_success hb).2.2.2.2 (.map 101 user)
 have he : b.readMap 101 user = s.readMap 101 user := by
   simpa only [ContractState.readMap,ContractState.storageMap,if_neg (by simp : StorageKey.map 101 user ≠ .slot 103),if_neg (by simp [hne] : StorageKey.map 101 user ≠ .map 101 src)] using hf
 rw [he] at hbal
 omega

theorem public_request_recipient_bound {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount principal : Uint256} {user : Address} {v : Unit}
 (hi : ActiveTokenConsistency s 101 103) (hne : user ≠ s.sender)
 (h : IdleCreditVault.requestWithdraw ctx amount user principal s = .success v t) :
 (s.readMap 101 user).val + amount.val < Core.Uint256.modulus := by
 simp only [IdleCreditVault.requestWithdraw,bind_assoc_c,pure_bind_c] at h
 peel u0 s0 hauth
 obtain ⟨hs0,hcaller⟩ := request_onlyCDO_state hauth
 subst s0
 peel u1 s1 hinit
 obtain ⟨ci,ri,hs1⟩ := requestInitialized_success ctx hinit
 subst s1
 have hii : ActiveTokenConsistency (withCallsRd (requestInitializedState s) ci ri) 101 103 := by
   apply activeTokenConsistency_of_storage hi
   · change (requestInitializedState s).readSlot 103 = s.readSlot 103
     exact requestInitialized_readSlot _ _ (by decide) (by decide) (by decide) (by decide)
   · intro u; change (requestInitializedState s).readMap 101 u = s.readMap 101 u; exact requestInitialized_readMap _ _ _
 by_cases hz : amount = 0
 · subst amount
   change (s.readMap 101 user).val < Core.UINT256_MODULUS
   exact (s.readMap 101 user).isLt
 · simp [hz] at h
   peel snd s2 hsender
   obtain ⟨rfl,rfl⟩ := msgSender_inv hsender
   peel finalized s3 hfinal
   obtain ⟨rfl,rfl⟩ := getStorage_inv hfinal
   by_cases hf : s.readSlot 225 = 0
   · simp [IdleCreditVault.defaultRecoveryFinalized,hf] at h
     peel cdo s4 hcdo
     obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hcdo
     peel endDate s5 hend
     obtain ⟨ce,re,rfl⟩ := request_endDate_frame ctx _ hend
     have hie : ActiveTokenConsistency (withCallsRd (withCallsRd (requestInitializedState s) ci ri) ce re) 101 103 :=
       activeTokenConsistency_of_storage hii rfl (fun _ => rfl)
     peel epoch s6 hepoch
     obtain ⟨rfl,rfl⟩ := getStorage_inv hepoch
     peel lossEpoch s7 hlossEpoch
     obtain ⟨rfl,rfl⟩ := getMapping_inv hlossEpoch
     peel lossPrice s8 hlossPrice
     obtain ⟨rfl,rfl⟩ := getMappingUint_inv hlossPrice
     split at h
     · peel burned sb hburn
       peel minted sm hmint
       have hbnd := burn_mint_recipient_bound hie (by simpa [withCallsRd] using hne) hburn hmint
       simpa only [request_calls_readMap,requestInitialized_readMap] using hbnd
     · peel byEpoch s9 hbyEpoch
       obtain ⟨rfl,rfl⟩ := request_getMappingN hbyEpoch
       peel aprPrincipal s10 hprincipal
       simp only [IdleCreditVault.structMember] at hprincipal
       obtain ⟨rfl,rfl⟩ := request_struct_read _ _ _ hprincipal
       peel aprEpoch s11 haprEpoch
       simp only [IdleCreditVault.structMember] at haprEpoch
       obtain ⟨rfl,rfl⟩ := request_struct_read _ _ _ haprEpoch
       split at h
       · peel impossible si himpossible
         exact absurd himpossible revertCustomError_not_success
       · peel burned sb hburn
         peel minted sm hmint
         have hbnd := burn_mint_recipient_bound hie (by simpa [withCallsRd] using hne) hburn hmint
         simpa only [request_calls_readMap,requestInitialized_readMap] using hbnd
   · simp [IdleCreditVault.defaultRecoveryFinalized,hf] at h
     peel hasReq s4 hhas
     obtain rfl := request_hasRequest_state user hhas
     peel instantReq s5 hinst
     obtain ⟨rfl,rfl⟩ := getMapping_inv hinst
     peel postReq s6 hpost
     obtain ⟨rfl,rfl⟩ := getMapping_inv hpost
     split at h
     · peel impossible si himpossible
       exact absurd himpossible revertCustomError_not_success
     · peel burned sb hburn
       peel minted sm hmint
       have hbnd := burn_mint_recipient_bound hii (by simpa [withCallsRd] using hne) hburn hmint
       simpa only [request_calls_readMap,requestInitialized_readMap] using hbnd
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps InstantRequestClosure
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem public_request_preserves_no_orphans {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount principal : Uint256} {user cdo strat tok : Address} {v : Unit}
 (href : RefinesPareto ctx cdo strat tok) (hcaller : s.sender = cdo) (hstrategy : s.thisAddress ≠ cdo)
 (hinit : s.readSlot 231 ≠ 0) (hne : user ≠ s.sender)
 (hi : ∀ u, activeReceiptBasis s u ≤ (s.readMap 101 u).val)
 (hc : activeReceiptBasis s s.sender = 0)
 (hb : (s.readMap 101 user).val + amount.val < Core.Uint256.modulus)
 (h : IdleCreditVault.requestWithdraw ctx amount user principal s = .success v t) :
 ∀ u, activeReceiptBasis t u ≤ (t.readMap 101 u).val := by
 have hj := strategy_requestWithdraw_success href amount user principal hcaller hstrategy (run_success_iff.mpr h)
 have hbas (u : Address) : activeReceiptBasis t u ≤ activeReceiptBasis s u + if u = user then amount.val else 0 := by
   rw [hj]
   exact withdraw_basis_le s amount principal _ user u hinit
 by_cases hz : amount = 0
 · have hi0 : requestInitializedState s = s := by simp [requestInitializedState,hinit]
   intro u
   have hbal : t.readMap 101 u = s.readMap 101 u := by rw [hj]; simp [strategyWithdrawState,hz,hi0,ContractState.readMap,ContractState.storageMap]
   have hh := hbas u
   simp only [hz,Core.Uint256.val_zero,ite_self,Nat.add_zero] at hh
   rw [hbal]
   exact hh.trans (hi u)
 · have hbal (u : Address) : t.readMap 101 u =
     if u = user then EVM.Uint256.add (s.readMap 101 u) amount
     else if u = s.sender then EVM.Uint256.sub (s.readMap 101 u) (if s.readSlot 225 ≠ 0 then amount else principal) else s.readMap 101 u := by
     rw [hj]
     exact withdraw_request_balance s amount principal _ user u hinit hne hz
   intro u
   have hh := hbas u
   rw [hbal]
   by_cases hu : u = user
   · subst u
     simp only [ite_true,Core.Uint256.addNoWrap hb] at hh ⊢
     exact hh.trans (Nat.add_le_add_right (hi user) amount.val)
   · simp only [if_neg hu,Nat.add_zero] at hh ⊢
     by_cases hs : u = s.sender
     · subst u
       rw [if_pos rfl]
       rw [hc] at hh
       exact hh.trans (Nat.zero_le _)
     · rw [if_neg hs]
       exact hh.trans (hi u)
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps InstantRequestClosure
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem strategy_requestWithdraw_preserves_Phase4InvD_given_recipient_bound {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount principal : Uint256} {user : Address} {v : Unit}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hbound : ((s.enterHop s.thisAddress (strategyOf s)).readMap 101 user).val + amount.val < Core.Uint256.modulus)
 (hi : Phase4InvD s) (hneUser : user ≠ s.thisAddress)
 (h : IdleCreditVault.requestWithdraw ctx amount user principal (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 have hf := ((strategy_requestWithdraw_protected ctx amount principal user) a v t trivial h).1
 have hw : ClaimCore.OwnWorld a t := ⟨fun c n => hf.keys _ trivial,fun c k => hf.keys _ trivial⟩
 have ha : Steps.AddrKeep a t := by
   refine ⟨hf.this_eq,hf.sender_eq,?_⟩
   intro k hk
   cases k <;> simp [Steps.IsAddrKey] at hk
   all_goals exact hf.keys _ trivial
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := ClaimCore.exitHop_slot s t _ _ hne hw n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hflag : a.readSlot 231 ≠ 0 := by
   change a.storageWords (.slot 231) ≠ 0
   rw [ClaimCore.enterHop_slot]
   exact hi.1.initialized
 have hstrat : a.thisAddress ≠ s.thisAddress := hi.1.deployment.cdo.ne_strat.symm
 have hfkey := Steps.strategy_requestWithdraw_frame href amount user principal has hstrat (run_success_iff.mpr h)
 have hsp (n : Nat) (h103 : n ≠ 103) (h211 : n ≠ 211) (h218 : n ≠ 218) (h231 : n ≠ 231) (h214 : n ≠ 214) :
   out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [hps, hfkey (.slot n) (by simp [Steps.StrategyRequestWrites,h103,h211,h218,h231,h214]),ClaimCore.enterHop_slot]
 have him (k : StorageKey) (hk : k.isPlainNonSlot = true) (hw : ¬ Steps.StrategyRequestWrites a user k) :
   out.storageWords (.scoped (strategyOf s).toNat k) = s.storageWords (.scoped (strategyOf s).toNat k) := by
   rw [hpk _ hk,hfkey k hw,hek _ hk]
 have hpre (u : Address) : activeReceiptBasis a u = receiptShareBasis s u := by
   unfold activeReceiptBasis receiptShareBasis
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl]
 have hpost (u : Address) : receiptShareBasis out u = activeReceiptBasis t u := by
   unfold receiptShareBasis activeReceiptBasis
   rw [hst]
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl]
 have hpreN : ∀ u, activeReceiptBasis a u ≤ (a.readMap 101 u).val := by
   intro u
   rw [hpre]
   change receiptShareBasis s u ≤ (a.storageWords (.map 101 u)).val
   rw [hek _ rfl]
   exact hi.2.no_orphans u
 have hpreC : activeReceiptBasis a a.sender = 0 := by
   rw [has,hpre]
   exact hi.2.cdo_no_receipts
 have hNo := public_request_preserves_no_orphans href has hstrat hflag (by simpa only [has] using hneUser) hpreN hpreC hbound h
 have hCpre : ActiveCdoNoReceipts a s.thisAddress := by
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,has] using hpreC
 have hCpost := strategy_requestWithdraw_preserves_ActiveCdoNoReceipts href has hstrat hCpre hneUser h
 have hDomain := strategy_requestWithdraw_preserves_apr0_domain href hi h
 have hsupply (tr : Address) (htr : s.thisAddress ≠ tr) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,if_neg htr,Tokens.IdleCDOTranche._totalSupply]
   by_cases ht : tr.toNat = (strategyOf s).toNat
   · rw [ht,hsp 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
   · exact ClaimCore.exitHop_contractSlot_other s t _ _ hne hw tr.toNat (Steps.natne htr.symm) ht 2
 refine ⟨strategy_requestWithdraw_preserves_DeployState hi.1 h,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · unfold EmptyOrCheckpoint Checkpoint
   rw [haa,hsupply _ hi.1.deployment.cdo.ne_aa,hs,hs]
   exact hi.2.aa
 · unfold EmptyOrCheckpoint Checkpoint
   rw [hbb,hsupply _ hi.1.deployment.cdo.ne_bb,hs,hs]
   exact hi.2.bb
 · unfold FeeBound
   rw [hs]
   exact hi.2.fee
 · exact hDomain.1
 · intro u
   rw [hpost,hst,hpk _ rfl]
   exact hNo u
 · intro e
   change (out.storageWords (.scoped (strategyOf out).toNat (.mapUint 229 e))).val =
     ∑ u : Fin (2^160), (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 228 [(Core.Address.ofNat u.val).toNat,e.val] 0))).val
   simp only [hst,him (.mapUint 229 e) rfl (by simp [Steps.StrategyRequestWrites]),him (.mapChain 228 _ 0) rfl (by simp [Steps.StrategyRequestWrites])]
   exact hi.2.instant_epochs e
 · unfold ReserveBound
   rw [hst,htok,hsp _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),ClaimCore.exitHop_scoped_other s t _ _ hne hw (tokenOf s).toNat (Steps.natne hi.1.deployment.cdo.ne_tok.symm) (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
   exact hi.2.reserve
 · unfold CdoNoReceipts
   rw [hao.this_eq,hpost]
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] using hCpost


 · exact hDomain.2.1
 · exact hDomain.2.2

end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
/-- Successful generated normal, APR0 and finalized requests preserve all
repaired invariant clauses. Recipient addition is bounded by the actual mint,
not supplied as a public premise. -/
theorem strategy_requestWithdraw_preserves_Phase4InvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount principal : Uint256} {user : Address} {v : Unit}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hi : Phase4InvD s) (hneUser : user ≠ s.thisAddress)
 (h : IdleCreditVault.requestWithdraw ctx amount user principal
   (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 have hb := public_request_recipient_bound (tokenConsistency_enterHop hi.1.strategy) hneUser h
 exact strategy_requestWithdraw_preserves_Phase4InvD_given_recipient_bound href hb hi hneUser h
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps InstantClaimClosure
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem postDefault_preserves_reserve {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : PostDefaultClaimPost s t user amount) (hi : ActiveReserveBound s) : ActiveReserveBound t := by
 rcases hf.2 with ⟨_,rfl⟩ | ⟨_,m,hm,ha,hs,hp⟩
 · exact hi
 · apply recovery_payment_preserves_reserve hp
   have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,postDefaultBurnWords]
   have hr : m.readSlot 222 = s.readSlot 222 := by simp [ContractState.readSlot,ContractState.storage,hm,postDefaultBurnWords]
   unfold ActiveReserveBound
   rw [ha,hu,hr]
   change (s.readSlot 222).val ≤ (m.storageWords (.scoped (s.readAddrSlot 204).toNat (.map 0 s.thisAddress))).val
   rw [hm]
   simpa [postDefaultBurnWords,ActiveReserveBound] using hi

theorem defaulted_preserves_reserve {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : DefaultedClaimPost s t user amount) (hi : ActiveReserveBound s) : ActiveReserveBound t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply recovery_payment_preserves_reserve hp
 have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,defaultedBurnWords,clearedWords]
 have hr : m.readSlot 222 = s.readSlot 222 := by simp [ContractState.readSlot,ContractState.storage,hm,defaultedBurnWords,clearedWords]
 unfold ActiveReserveBound
 rw [ha,hu,hr]
 change (s.readSlot 222).val ≤ (m.storageWords (.scoped (s.readAddrSlot 204).toNat (.map 0 s.thisAddress))).val
 rw [hm]
 simpa [defaultedBurnWords,clearedWords,ActiveReserveBound] using hi

theorem loss_preserves_reserve {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : LossAdjustedClaimPost s t user amount) (hi : ActiveReserveBound s) : ActiveReserveBound t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply funded_payment_preserves_reserve hp
 have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,lossBurnWords,clearedWords]
 have hr : m.readSlot 222 = s.readSlot 222 := by simp [ContractState.readSlot,ContractState.storage,hm,lossBurnWords,clearedWords]
 unfold ActiveReserveBound
 rw [ha,hu,hr]
 change (s.readSlot 222).val ≤ (m.storageWords (.scoped (s.readAddrSlot 204).toNat (.map 0 s.thisAddress))).val
 rw [hm]
 simpa [lossBurnWords,clearedWords,ActiveReserveBound] using hi

theorem funded_preserves_reserve {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : FundedPost ctx s t user amount) (hi : ActiveReserveBound s) : ActiveReserveBound t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf.1
 apply funded_payment_preserves_reserve hp
 have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,fundedWords,settledWords]
 have hr : m.readSlot 222 = s.readSlot 222 := by simp [ContractState.readSlot,ContractState.storage,hm,fundedWords,settledWords]
 unfold ActiveReserveBound
 rw [ha,hu,hr]
 change (s.readSlot 222).val ≤ (m.storageWords (.scoped (s.readAddrSlot 204).toNat (.map 0 s.thisAddress))).val
 rw [hm]
 simpa [fundedWords,settledWords,ActiveReserveBound] using hi

theorem claimWithdrawRequest_preserves_activeReserve {ctx : Contracts.ExecutableCallContext}
 {user : Address} {amount : Uint256} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat) (hi : ActiveReserveBound s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) : ActiveReserveBound t := by
 have hp := (claimWithdrawRequest_success hSU h).2
 rcases hp with ⟨_,_,hp⟩ | ⟨d,l,aD,aL,aF,hd,hl,hf,_⟩
 · exact postDefault_preserves_reserve hp hi
 · apply funded_preserves_reserve hf
   apply loss_preserves_reserve hl
   rcases hd with ⟨_,rfl,_⟩ | ⟨_,_,hd⟩
   · exact hi
   · exact defaulted_preserves_reserve hd hi

theorem strategy_claimWithdrawRequest_preserves_reserve {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Uint256}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ReserveBound (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := strategyToken_exit_callerSlot hi.1 hf n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hReservePre : ActiveReserveBound a := by
   have wi := strategyTokenState_enter hi.1
   unfold ActiveReserveBound
   rw [wi.underlying_eq,wi.this_eq]
   change (a.storageWords (.slot 222)).val ≤ (a.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val
   rw [ClaimCore.enterHop_slot]
   simpa [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
    hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot] using (show (s.storageWords (.contractSlot (strategyOf s).toNat 222)).val ≤
      (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val from hi.2.reserve)
 have hReservePost := claimWithdrawRequest_preserves_activeReserve hSU hReservePre h
 change (out.storageWords (.contractSlot (strategyOf out).toNat 222)).val ≤
   (out.storageWords (.scoped (tokenOf out).toNat (.map 0 (strategyOf out)))).val
 rw [hst,htok,hps 222,exitHop_scoped_other_word s t s.thisAddress (strategyOf s) (tokenOf s).toNat
   (.map 0 (strategyOf s)) (Steps.natne hi.1.deployment.cdo.ne_tok.symm)
   (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
 simpa only [ActiveReserveBound,ht.this_eq,ht.underlying_eq,ClaimCore.ubal,
   ContractState.readSlot,ContractState.storage] using hReservePost


theorem cdo_claimWithdrawRequest_preserves_reserve {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : ReserveBound t := by
 simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel strat q1 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q2 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 peel claimed q3 hClaim
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp hClaim
 obtain ⟨rfl,rfl⟩ := pure_success.mp h
 exact strategy_claimWithdrawRequest_preserves_reserve hi hq
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps APR0Closure ClaimCore
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def PrincipalStampPairs (s : ContractState) (f : StorageKey → Uint256) : Prop := ∀ u : Address,
 (f (.mapChain 219 [u.toNat] 0) = s.readMapChain 219 [u.toNat] 0 ∧
  f (.mapChain 219 [u.toNat] 1) = s.readMapChain 219 [u.toNat] 1) ∨
 (f (.mapChain 219 [u.toNat] 0) = 0 ∧ f (.mapChain 219 [u.toNat] 1) = 0)

theorem stampRange_of_pairs {s t : ContractState} (hi : ActiveStampRange s)
 (he : t.readSlot 216 = s.readSlot 216) (hp : PrincipalStampPairs s t.storageWords) : ActiveStampRange t := by
 intro u
 rcases hp u with ⟨h0,h1⟩ | ⟨h0,h1⟩
 · simpa only [ContractState.readMapChain,ContractState.storageMapChain,he,h0,h1] using hi u
 · simp only [ContractState.readMapChain,ContractState.storageMapChain,he,h0,h1,Core.Uint256.val_zero,Nat.zero_le,true_and]
   intro _; trivial

theorem settledWords_pairs (s : ContractState) (user : Address) : PrincipalStampPairs s (settledWords s user) := by
 intro u
 by_cases hu : u = user
 · subst u
   by_cases hc : settlesApr0 s user
   · right; simp [settledWords,hc]
   · left; simp [settledWords,hc,ContractState.readMapChain,ContractState.storageMapChain]
 · left
   have hn : u.toNat ≠ user.toNat := Steps.natne hu
   simp [settledWords,hn,ContractState.readMapChain,ContractState.storageMapChain]

theorem fundedWords_pairs (s : ContractState) (user : Address) : PrincipalStampPairs s (fundedWords s user) := by
 intro u
 have hh := settledWords_pairs s user u
 by_cases hu : u = user
 · subst u
   by_cases hc : fundedPrincipal s user ≠ 0 ∨ fundedInterest s user ≠ 0
   · right; simp [fundedWords,hc]
   · simpa [fundedWords,hc] using hh
 · have hn : u.toNat ≠ user.toNat := Steps.natne hu
   simpa [fundedWords,hn] using hh

theorem clearedWords_pairs (s : ContractState) (user : Address) (epoch : Uint256) (clearApr0 : Bool) :
 PrincipalStampPairs s (clearedWords s user epoch clearApr0) := by
 intro u
 by_cases hu : u = user
 · subst u
   by_cases hz : epochClaimBasis s user epoch = 0
   · left; simp [clearedWords,hz,ContractState.readMapChain,ContractState.storageMapChain]
   · by_cases hc : apr0InEpoch s user epoch
     · right; simp [clearedWords,hz,hc]
     · left; simp [clearedWords,hz,hc,ContractState.readMapChain,ContractState.storageMapChain]
 · left
   have hn : u.toNat ≠ user.toNat := Steps.natne hu
   simp [clearedWords,hn,ContractState.readMapChain,ContractState.storageMapChain]

theorem defaultedWords_pairs (s : ContractState) (user : Address) : PrincipalStampPairs s (defaultedBurnWords s user) := by
 intro u
 have hh := clearedWords_pairs s user (s.readSlot 224) true u
 simpa [defaultedBurnWords] using hh

theorem lossWords_pairs (s : ContractState) (user : Address) : PrincipalStampPairs s (lossBurnWords s user) := by
 intro u
 by_cases hz : lossPrice s user = 0
 · left; simp [lossBurnWords,hz,ContractState.readMapChain,ContractState.storageMapChain]
 · have hh := clearedWords_pairs s user (lossEpoch s user) false u
   simpa [lossBurnWords,hz] using hh

theorem postDefaultWords_pairs (s : ContractState) (user : Address) : PrincipalStampPairs s (postDefaultBurnWords s user) := by
 intro u
 left
 simp [postDefaultBurnWords,ContractState.readMapChain,ContractState.storageMapChain]

theorem fundedPayment_preserves_stamp {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : FundedPayment s t user amount) (hi : ActiveStampRange s) : ActiveStampRange t := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
 · exact hi
 · apply stampRange_of_pairs hi (ht.hslot 216)
   intro u
   left
   simp [ht.hplain (.mapChain 219 _ _) rfl,ContractState.readMapChain,ContractState.storageMapChain]

theorem recoveryPayment_preserves_stamp {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : RecoveryPayment s t user amount) (hi : ActiveStampRange s) : ActiveStampRange t := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,ht⟩
 · exact hi
 · have hj : ActiveStampRange (s.writeSlot 222 (s.readSlot 222 - amount)) := by
     apply stampRange_of_pairs hi
     · simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot]
     · intro u; left; simp [ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot]
   apply stampRange_of_pairs hj (ht.hslot 216)
   intro u; left
   simp [ht.hplain (.mapChain 219 _ _) rfl,ContractState.readMapChain,ContractState.storageMapChain]

theorem postDefault_preserves_stamp {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : PostDefaultClaimPost s t user amount) (hi : ActiveStampRange s) : ActiveStampRange t := by
 rcases hf.2 with ⟨_,rfl⟩ | ⟨_,m,hm,ha,hs,hp⟩
 · exact hi
 · apply recoveryPayment_preserves_stamp hp
   apply stampRange_of_pairs hi
   · simp [ContractState.readSlot,ContractState.storage,hm,postDefaultBurnWords]
   · intro u; simpa only [hm] using postDefaultWords_pairs s user u

theorem defaulted_preserves_stamp {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : DefaultedClaimPost s t user amount) (hi : ActiveStampRange s) : ActiveStampRange t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply recoveryPayment_preserves_stamp hp
 apply stampRange_of_pairs hi
 · simp [ContractState.readSlot,ContractState.storage,hm,defaultedBurnWords,clearedWords]
 · intro u; simpa only [hm] using defaultedWords_pairs s user u

theorem loss_preserves_stamp {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : LossAdjustedClaimPost s t user amount) (hi : ActiveStampRange s) : ActiveStampRange t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply fundedPayment_preserves_stamp hp
 apply stampRange_of_pairs hi
 · simp [ContractState.readSlot,ContractState.storage,hm,lossBurnWords,clearedWords]
 · intro u; simpa only [hm] using lossWords_pairs s user u

theorem funded_preserves_stamp {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : FundedPost ctx s t user amount) (hi : ActiveStampRange s) : ActiveStampRange t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf.1
 apply fundedPayment_preserves_stamp hp
 apply stampRange_of_pairs hi
 · simp [ContractState.readSlot,ContractState.storage,hm,fundedWords,settledWords]
 · intro u; simpa only [hm] using fundedWords_pairs s user u

theorem claimWithdrawRequest_preserves_activeStamp {ctx : Contracts.ExecutableCallContext}
 {user : Address} {amount : Uint256} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat) (hi : ActiveStampRange s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) : ActiveStampRange t := by
 have hp := (claimWithdrawRequest_success hSU h).2
 rcases hp with ⟨_,_,hp⟩ | ⟨d,l,aD,aL,aF,hd,hl,hf,_⟩
 · exact postDefault_preserves_stamp hp hi
 · apply funded_preserves_stamp hf
   apply loss_preserves_stamp hl
   rcases hd with ⟨_,rfl,_⟩ | ⟨_,_,hd⟩
   · exact hi
   · exact defaulted_preserves_stamp hd hi

theorem strategy_claimWithdrawRequest_preserves_stamp {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Uint256}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 APR0StampRange (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := strategyToken_exit_callerSlot hi.1 hf n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hes (n : Nat) : a.readSlot n = s.storageWords (.contractSlot (strategyOf s).toNat n) := ClaimCore.enterHop_slot s _ _ n
 have hpre : ActiveStampRange a := by
   unfold ActiveStampRange
   dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
   simp only [hes,hek (.mapChain 219 _ _) rfl]
   exact hi.2.stamp_range
 have hp := claimWithdrawRequest_preserves_activeStamp hSU hpre h
 change APR0StampRange out
 unfold APR0StampRange
 simp only [hst,hps,hpk (.mapChain 219 _ _) rfl]
 exact hp
theorem cdo_claimWithdrawRequest_preserves_stamp {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : APR0StampRange t := by
 simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel strat q1 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q2 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 peel claimed q3 hClaim
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp hClaim
 obtain ⟨rfl,rfl⟩ := pure_success.mp h
 exact strategy_claimWithdrawRequest_preserves_stamp hi hq

end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before : ContractState :=
 let s := ClaimPhaseCE.before.writeSlot IdleCDOEpochVariant.epochEndDate.slot 1000
 let s := s.writeContractSlot strat.toNat 216 1
 let s := Links.writeKey s (.scoped strat.toNat (.mapChain 219 [user.toNat] 1)) 1
 let s := Links.writeKey s (.scoped strat.toNat (.map 215 user)) 1
 Links.writeKey s (.scoped strat.toNat (.mapUint 230 1)) 1000000000000000000

def run := (IdleCDOEpochVariant.claimWithdrawRequest ctx).run before
 theorem succeeds : okB run = true := by decide +kernel
 def after := match run with | .success _ s => s | .revert _ s => s
 theorem fields : after.storageWords (.contractSlot strat.toNat 218) = 200 ∧
 after.storageWords (.scoped strat.toNat (.mapChain 219 [user.toNat] 0)) = 0 ∧
 after.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem strat_nat : strat.toNat = 3 := by decide +kernel

theorem before_addresses : strategyOf before = strat ∧ tokenOf before = tok ∧
 aaOf before = aa ∧ bbOf before = bb ∧ before.thisAddress = cdo := by decide +kernel

theorem underlying_words (k : StorageKey) : before.storageWords (.scoped tok.toNat k) = ClaimPhaseCE.before.storageWords (.scoped tok.toNat k) := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,hs,ht]

theorem share_words (u : Address) : before.storageWords (.scoped strat.toNat (.map 101 u)) = ClaimPhaseCE.before.storageWords (.scoped strat.toNat (.map 101 u)) := by
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,strat_nat]

theorem basis_eq (u : Address) : receiptShareBasis before u = receiptShareBasis ClaimPhaseCE.before u := by
 have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
 unfold receiptShareBasis
 rw [before_addresses.1,ho]
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,strat_nat]

theorem principal_other_zero (u : Address) (hu : u ≠ user) : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 have ha : aa.toNat = 1 := by decide +kernel
 have hb : bb.toNat = 2 := by decide +kernel
 have hc : cdo.toNat = 7 := by decide +kernel
 have hn : u.toNat ≠ user.toNat := Steps.natne hu
 simp [before,ClaimPhaseCE.before,AprPrepareCE.before,LegacyReset.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
   Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
   ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hs,ht,ha,hb,hc,hn]

theorem open_principal_eq (u : Address) : openAPR0Principal before u = openAPR0Principal ClaimPhaseCE.before u := by
 by_cases hu : u = user
 · subst u; decide +kernel
 · have hn : u.toNat ≠ user.toNat := Steps.natne hu
   have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
   have hp : ClaimPhaseCE.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
     simpa [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,strat_nat] using principal_other_zero u hu
   unfold openAPR0Principal
   simp only [before_addresses.1,ho,principal_other_zero u hu,hp]
   split_ifs <;> rfl

theorem before_deployState : DeployState before := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · constructor
   · constructor <;> decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
 · rw [before_addresses.2.1]
   have ho : tokenOf ClaimPhaseCE.before = tok := by decide +kernel
   have ht : before.storageWords (.contractSlot tok.toNat 2) = ClaimPhaseCE.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
   constructor
   · simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,underlying_words,ho,ht] using ClaimPhaseCE.before_deploy.underlying.balances_le_supply
   · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
 · rw [before_addresses.1]
   have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
   have ht : before.storageWords (.contractSlot strat.toNat 103) = ClaimPhaseCE.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
   constructor
   · simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,share_words,ho,ht] using ClaimPhaseCE.before_deploy.strategy.balances_le_supply
   · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
 · unfold RecoveryInitialized; decide +kernel
 · constructor <;> decide +kernel

theorem before_Phase4InvD : Phase4InvD before := by
 have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
 have ht : tokenOf ClaimPhaseCE.before = tok := by decide +kernel
 have hi := ClaimPhaseCE.before_inv
 refine ⟨before_deployState,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · right; unfold Checkpoint; decide +kernel
 · left; decide +kernel
 · unfold FeeBound; decide +kernel
 · apply phaseAPR0Accounting_of_identity
   have htotal : before.storageWords (.contractSlot strat.toNat 218) = ClaimPhaseCE.before.storageWords (.contractSlot strat.toNat 218) := by decide +kernel
   simpa only [OpenAPR0Accounting,before_addresses.1,ho,IdleCreditVault.apr0TotalPrincipal,htotal,open_principal_eq] using hi.apr0
 · intro u
   change receiptShareBasis before u ≤ (before.storageWords (.scoped strat.toNat (.map 101 u))).val
   rw [basis_eq,share_words]
   exact hi.no_orphans u
 · intro e
   have hh := hi.instant_epochs e
   unfold instantEpochBucket instantReceipt at hh ⊢
   rw [before_addresses.1]
   rw [ho] at hh
   simpa [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,strat_nat] using hh
 · unfold ReserveBound; decide +kernel
 · unfold CdoNoReceipts
   rw [before_addresses.2.2.2.2,basis_eq]
   exact hi.cdo_no_receipts
 · intro u
   by_cases hu : u = user
   · subst u
     constructor
     · decide +kernel
     · intro hz
       have hp : before.storageWords (.scoped (strategyOf before).toNat (.mapChain 219 [user.toNat] 0)) ≠ 0 := by decide +kernel
       exact False.elim (hp hz)
   · have hn : u.toNat ≠ user.toNat := Steps.natne hu
     have hs : strat.toNat = 3 := by decide +kernel
     have ht : tok.toNat = 4 := by decide +kernel
     have ha : aa.toNat = 1 := by decide +kernel
     have hb : bb.toNat = 2 := by decide +kernel
     have hc : cdo.toNat = 7 := by decide +kernel
     have hstamp : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 := by
       simp [before,ClaimPhaseCE.before,AprPrepareCE.before,LegacyReset.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
         Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
         ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hs,ht,ha,hb,hc,hn]
     simp [before_addresses.1,hstamp]
 · intro hend _
   have he : before.readSlot IdleCDOEpochVariant.epochEndDate.slot = 1000 := by decide +kernel
   rw [hend] at he
   contradiction
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem actual_success : ∃ v, IdleCDOEpochVariant.claimWithdrawRequest ctx before = .success v after := by
 obtain ⟨v,t,h⟩ := ok_of_okB succeeds
 have he : after = t := by simp [after,h]
 exact ⟨v,by simpa only [he] using run_success_iff.mp h⟩

theorem strategy_success : ∃ v q, IdleCreditVault.claimWithdrawRequest ctx user (before.enterHop cdo strat) = .success v q ∧
 after = before.exitHop q cdo strat := by
 obtain ⟨v,h⟩ := actual_success
 simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel strategy s1 hstrategy
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hstrategy
 peel sender s2 hsender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hsender
 peel claimed s3 hclaim
 have hs : before.readAddrSlot IdleCDOEpochVariant.strategy.slot = strat := by decide +kernel
 have hu : before.sender = user := by decide +kernel
 rw [hs,hu] at hclaim
 obtain ⟨q,hq,rfl⟩ := (hopCall_success (by decide +kernel : before.thisAddress ≠ strat)).mp hclaim
 obtain ⟨rfl,he⟩ := pure_success.mp h
 have hc : before.thisAddress = cdo := before_addresses.2.2.2.2
 exact ⟨claimed,q,by simpa only [hc] using hq,by simpa only [hc] using he.symm⟩

theorem after_principal_other_zero (u : Address) (hu : u ≠ user) : after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
 obtain ⟨v,q,hq,he⟩ := strategy_success
 have hne : cdo.toNat ≠ strat.toNat := by decide +kernel
 have hSU : (before.enterHop cdo strat).thisAddress.toNat ≠ ((before.enterHop cdo strat).readAddrSlot 204).toNat := by decide +kernel
 have hn : u.toNat ≠ user.toNat := Steps.natne hu
 have hf := claimWithdrawRequest_frame hSU hq (.mapChain 219 [u.toNat] 0) (Or.inr rfl)
   (by simp [FundedKey,hn]) (by simp [PostDefaultKey])
   (fun e => by simp [DefaultedKey,hn]) (fun e => by simp [LossAdjustedKey,hn])
 rw [he,ClaimCore.exitHop_scoped_callee before q cdo strat hne _ rfl,hf,ClaimCore.enterHop_plainNonSlot before cdo strat _ rfl]
 exact principal_other_zero u hu

theorem after_open_principal_zero (u : Address) : openAPR0Principal after u = 0 := by
 have hs : strategyOf after = strat := by decide +kernel
 have hp : after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
   by_cases hu : u = user
   · subst u; exact fields.2.1
   · exact after_principal_other_zero u hu
 unfold openAPR0Principal
 rw [hs,hp]
 split_ifs <;> rfl

theorem after_not_Phase4InvD : ¬ Phase4InvD after := by
 intro hi
 have h := hi.2.apr0.1 fields.2.2
 clear hi
 have hs : strategyOf after = strat := by decide +kernel
 unfold OpenAPR0Accounting at h
 simp_rw [after_open_principal_zero] at h
 rw [Finset.sum_const_zero,hs] at h
 simp only [IdleCreditVault.apr0TotalPrincipal] at h
 rw [fields.1] at h
 exact (by decide +kernel : ¬ ((200 : Uint256).val = 0)) h

/-- The ten-clause domain permits a non-default current-epoch loss price.
This is a domain gap; deployment reachability is not asserted. -/
theorem cdo_claimWithdrawRequest_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
 IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t ∧ ¬ Phase4InvD t := by
 obtain ⟨v,h⟩ := actual_success
 exact ⟨before,after,v,before_Phase4InvD,h,after_not_Phase4InvD⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-- Receipt and APR0 components at the actual depositDuringEpoch entry.
The A-P1 checkpoint exception is CE-4; cash-reserve preservation is separate. -/
theorem depositDuringEpoch_preserves_ledger {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
 DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
 (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
 CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
 obtain ⟨htr,_,_,_,hj⟩ := depositDuringEpoch_success href hi.1.deployment.cdo hkey h
 have hne : s.thisAddress ≠ tr := by
   rcases htr with e | e
   · rw [e]; exact hi.1.deployment.cdo.ne_aa
   · rw [e]; exact hi.1.deployment.cdo.ne_bb
 have hk := (ddState_keep amount hi.1.deployment.cdo hne).of_jrnl hj
 have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have hf := depositDuringEpoch_frame href hi.1.deployment.cdo hkey h
 have hns : (strategyOf s).toNat ≠ s.thisAddress.toNat := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have hss (n : Nat) (hn : n ≠ 2) (h103 : n ≠ 103) :
   t.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW,hn,h103])
 have hsm (n : Nat) (u : Address) (hn : n ≠ 0) (h101 : n ≠ 101) :
   t.storageWords (.scoped (strategyOf s).toNat (.map n u)) = s.storageWords (.scoped (strategyOf s).toNat (.map n u)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW,hn,h101])
 have hsc (n : Nat) (ks : List Nat) (o : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW])
 have hsu (n : Nat) (e : Uint256) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) = s.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW])
 have hdefault : t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW]; decide +kernel)
 have hend : t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW]; decide +kernel)
 have hbasis (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
   unfold receiptShareBasis
   simp only [hst,hsm 209 _ (by decide) (by decide),hsm 210 _ (by decide) (by decide),hsm 227 _ (by decide) (by decide),hsc]
 have hc : CdoNoReceipts t := by unfold CdoNoReceipts; rw [hk.this_eq,hbasis]; exact hi.2.cdo_no_receipts
 refine ⟨cdo_depositDuringEpoch_preserves_DeployState hi.1 h,?_,?_,?_,?_,hc,?_,?_⟩
 · exact depositDuringEpoch_preserves_fee href hi.1.deployment.cdo hkey hi.2.fee h
 · unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [hst,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide),hss 216 (by decide) (by decide),hsc]
   exact hi.2.apr0
 · intro u
   by_cases hu : u = s.thisAddress
   · subst u
     have hzero : receiptShareBasis t s.thisAddress = 0 := by rw [hbasis]; exact hi.2.cdo_no_receipts
     rw [hzero]
     exact Nat.zero_le _
   · have hsbal : t.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) = s.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) :=
       hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW,hu])
     change receiptShareBasis t u ≤ (t.storageWords (.scoped (strategyOf t).toNat (.map 101 u))).val
     rw [hbasis,hst,hsbal]
     exact hi.2.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   simp only [hst,hsu,hsc]
   exact hi.2.instant_epochs e
 · unfold APR0StampRange
   simp only [hst,hsc,hss 216 (by decide) (by decide)]
   exact hi.2.stamp_range
 · unfold ClosedPoolAPR0 openAPR0Principal
   simp only [hst,hend,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide),hss 216 (by decide) (by decide),hsc]
   exact hi.2.closed_pool
end ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem FundedStopNonvacuity.before_Phase4InvD : Phase4InvD FundedStopNonvacuity.before := by
  apply phase4InvD_of_candidate FundedStopNonvacuity.before_CandidateInvD
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hn : strategyOf FundedStopNonvacuity.before = stratAddr := by decide +kernel
    rw [hn]
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [FundedStopNonvacuity.before,StopFundedWitness.fundedState,StopFundedWitness.word,
      stopState,Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,ha,hb,hs,ht,hc,hbor,
      IdleCreditVault._balances,IdleCreditVault._totalSupply,IdleCreditVault.pendingWithdraws,
      IdleCreditVault.defaultRecoveryInitialized,IdleCreditVault.maxApr,IdleCDOEpochVariant.epochDuration]
  · exact closedPoolAPR0_of_zero FundedStopNonvacuity.before_receipts_zero (by decide +kernel)
theorem FundedDurationNonvacuity.before_Phase4InvD : Phase4InvD FundedDurationNonvacuity.before := by
  apply phase4InvD_of_candidate FundedDurationNonvacuity.before_CandidateInvD
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hn : strategyOf FundedDurationNonvacuity.before = stratAddr := by decide +kernel
    rw [hn]
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [FundedDurationNonvacuity.before,StopFundedWitness.fundedState,StopFundedWitness.word,
      stopState,Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,ha,hb,hs,ht,hc,hbor,
      IdleCreditVault._balances,IdleCreditVault._totalSupply,IdleCreditVault.pendingWithdraws,
      IdleCreditVault.defaultRecoveryInitialized,IdleCreditVault.maxApr,IdleCDOEpochVariant.epochDuration]
  · exact closedPoolAPR0_of_zero FundedDurationNonvacuity.before_receipts_zero (by decide +kernel)
theorem FundedStopNonvacuity.stop_repaired_nonvacuous : ∃ s t, Phase4InvD s ∧
    IdleCDOEpochVariant.stopEpoch FundedStopNonvacuity.ctx 7 0 s = .success () t :=
  ⟨FundedStopNonvacuity.before,FundedStopNonvacuity.finished,FundedStopNonvacuity.before_Phase4InvD,FundedStopNonvacuity.stop_success⟩
theorem FundedDurationNonvacuity.duration_repaired_nonvacuous : ∃ s t, Phase4InvD s ∧
    IdleCDOEpochVariant.stopEpochWithDuration FundedDurationNonvacuity.ctx 7 0 1 0 s = .success () t :=
  ⟨FundedDurationNonvacuity.before,FundedDurationNonvacuity.durationAfter,FundedDurationNonvacuity.before_Phase4InvD,FundedDurationNonvacuity.duration_success⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem claimWithdrawRequest_instant_frame {ctx : Contracts.ExecutableCallContext}
 {user u : Address} {e amount : Uint256} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
 t.storageWords (.mapUint 229 e) = s.storageWords (.mapUint 229 e) ∧
 t.storageWords (.mapChain 228 [u.toNat,e.val] 0) = s.storageWords (.mapChain 228 [u.toNat,e.val] 0) := by
 constructor
 all_goals apply claimWithdrawRequest_frame hSU h _ (Or.inr rfl)
 all_goals simp [FundedKey,PostDefaultKey,DefaultedKey,LossAdjustedKey]

theorem strategy_claimWithdrawRequest_preserves_instant_epochs {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Uint256}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ∀ e : Uint256, ((s.exitHop t s.thisAddress (strategyOf s)).storageWords
 (.scoped (strategyOf (s.exitHop t s.thisAddress (strategyOf s))).toNat (.mapUint 229 e))).val =
 instantEpochBucket (s.exitHop t s.thisAddress (strategyOf s)) e := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 intro e
 change (out.storageWords (.scoped (strategyOf out).toNat (.mapUint 229 e))).val = instantEpochBucket out e
 unfold instantEpochBucket instantReceipt
 simp only [hst,hpk (.mapUint 229 _) rfl,hpk (.mapChain 228 _ _) rfl,
   (claimWithdrawRequest_instant_frame (u := user) (e := e) hSU h).1,
   (claimWithdrawRequest_instant_frame (e := e) hSU h).2,
   hek (.mapUint 229 _) rfl,hek (.mapChain 228 _ _) rfl]
 exact hi.2.instant_epochs e

theorem cdo_claimWithdrawRequest_preserves_instant_epochs {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) :
 ∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e := by
 simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel strat q1 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q2 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 peel claimed q3 hClaim
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp hClaim
 obtain ⟨rfl,rfl⟩ := pure_success.mp h
 exact strategy_claimWithdrawRequest_preserves_instant_epochs hi hq
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps APR0Closure ClaimCore
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def ActiveEmptyAPR0 (s : ContractState) : Prop := s.readSlot 218 = 0 ∧
 (∑ u : Fin (2^160), activeOpenPrincipal s (Core.Address.ofNat u.val)) = 0

theorem emptyAPR0_of_pairs {s t : ContractState} (hi : ActiveEmptyAPR0 s)
 (ht : t.readSlot 218 = 0) (he : t.readSlot 216 = s.readSlot 216)
 (hp : PrincipalStampPairs s t.storageWords) : ActiveEmptyAPR0 t := by
 refine ⟨ht,?_⟩
 have hl (u : Address) : activeOpenPrincipal t u ≤ activeOpenPrincipal s u := by
   rcases hp u with ⟨h0,h1⟩ | ⟨h0,h1⟩
   · simp only [activeOpenPrincipal,ContractState.readMapChain,ContractState.storageMapChain,he,h0,h1]
     exact Nat.le_refl _
   · simp [activeOpenPrincipal,ContractState.readMapChain,ContractState.storageMapChain,h0,h1]
 have hs := Finset.sum_le_sum (s := Finset.univ) (fun (u : Fin (2^160)) _ => hl (Core.Address.ofNat u.val))
 rw [hi.2] at hs
 exact Nat.eq_zero_of_le_zero hs

theorem clearedWords_total_zero (s : ContractState) (user : Address) (epoch : Uint256) (clear : Bool)
 (hz : s.readSlot 218 = 0) : clearedWords s user epoch clear (.slot 218) = 0 := by
 have hb : s.readSlot 218 ≤ apr0Principal s user := by
   rw [hz]
   change (0 : Nat) ≤ _
   exact Nat.zero_le _
 have hs : s.storageWords (.slot 218) = 0 := hz
 simp [clearedWords,hz,hb,hs]

theorem postDefaultWords_total_zero (s : ContractState) (user : Address)
 (hz : s.readSlot 218 = 0) : postDefaultBurnWords s user (.slot 218) = 0 := by
 simpa [postDefaultBurnWords,ContractState.readSlot,ContractState.storage] using hz

theorem defaultedWords_total_zero (s : ContractState) (user : Address)
 (hz : s.readSlot 218 = 0) : defaultedBurnWords s user (.slot 218) = 0 := by
 simp [defaultedBurnWords,clearedWords_total_zero s user _ _ hz]

theorem lossWords_total_zero (s : ContractState) (user : Address)
 (hz : s.readSlot 218 = 0) : lossBurnWords s user (.slot 218) = 0 := by
 have hs : s.storageWords (.slot 218) = 0 := hz
 simp [lossBurnWords,hs,clearedWords_total_zero s user _ _ hz]

theorem fundedWords_total_zero (s : ContractState) (user : Address)
 (hz : s.readSlot 218 = 0) : fundedWords s user (.slot 218) = 0 := by
 simpa [fundedWords,settledWords,ContractState.readSlot,ContractState.storage] using hz

theorem fundedPayment_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : FundedPayment s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
 · exact hi
 · apply emptyAPR0_of_pairs hi ((ht.hslot 218).trans hi.1) (ht.hslot 216)
   intro u; left
   simp [ht.hplain (.mapChain 219 _ _) rfl,ContractState.readMapChain,ContractState.storageMapChain]

theorem recoveryPayment_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : RecoveryPayment s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,ht⟩
 · exact hi
 · have hj : ActiveEmptyAPR0 (s.writeSlot 222 (s.readSlot 222 - amount)) := by
     apply emptyAPR0_of_pairs hi
     · simpa [ContractState.readSlot,ContractState.storage,ContractState.writeSlot] using hi.1
     · simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot]
     · intro u; left; simp [ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot]
   apply emptyAPR0_of_pairs hj ((ht.hslot 218).trans hj.1) (ht.hslot 216)
   intro u; left
   simp [ht.hplain (.mapChain 219 _ _) rfl,ContractState.readMapChain,ContractState.storageMapChain]

theorem postDefault_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : PostDefaultClaimPost s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 rcases hf.2 with ⟨_,rfl⟩ | ⟨_,m,hm,ha,hs,hp⟩
 · exact hi
 · apply recoveryPayment_preserves_emptyAPR0 hp
   apply emptyAPR0_of_pairs hi
   · exact (hm (.slot 218)).trans (postDefaultWords_total_zero s user hi.1)
   · simp [ContractState.readSlot,ContractState.storage,hm,postDefaultBurnWords]
   · intro u; simpa only [hm] using postDefaultWords_pairs s user u

theorem defaulted_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : DefaultedClaimPost s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply recoveryPayment_preserves_emptyAPR0 hp
 apply emptyAPR0_of_pairs hi
 · exact (hm (.slot 218)).trans (defaultedWords_total_zero s user hi.1)
 · simp [ContractState.readSlot,ContractState.storage,hm,defaultedBurnWords,clearedWords]
 · intro u; simpa only [hm] using defaultedWords_pairs s user u

theorem loss_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : LossAdjustedClaimPost s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply fundedPayment_preserves_emptyAPR0 hp
 apply emptyAPR0_of_pairs hi
 · exact (hm (.slot 218)).trans (lossWords_total_zero s user hi.1)
 · simp [ContractState.readSlot,ContractState.storage,hm,lossBurnWords,clearedWords]
 · intro u; simpa only [hm] using lossWords_pairs s user u

theorem funded_preserves_emptyAPR0 {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : FundedPost ctx s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf.1
 apply fundedPayment_preserves_emptyAPR0 hp
 apply emptyAPR0_of_pairs hi
 · exact (hm (.slot 218)).trans (fundedWords_total_zero s user hi.1)
 · simp [ContractState.readSlot,ContractState.storage,hm,fundedWords,settledWords]
 · intro u; simpa only [hm] using fundedWords_pairs s user u

theorem claimWithdrawRequest_preserves_emptyAPR0 {ctx : Contracts.ExecutableCallContext}
 {user : Address} {amount : Uint256} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat) (hi : ActiveEmptyAPR0 s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) : ActiveEmptyAPR0 t := by
 have hp := (claimWithdrawRequest_success hSU h).2
 rcases hp with ⟨_,_,hp⟩ | ⟨d,l,aD,aL,aF,hd,hl,hf,_⟩
 · exact postDefault_preserves_emptyAPR0 hp hi
 · apply funded_preserves_emptyAPR0 hf
   apply loss_preserves_emptyAPR0 hl
   rcases hd with ⟨_,rfl,_⟩ | ⟨_,_,hd⟩
   · exact hi
   · exact defaulted_preserves_emptyAPR0 hd hi
theorem strategy_claimWithdrawRequest_preserves_closedPool {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Uint256}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ClosedPoolAPR0 (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := strategyToken_exit_callerSlot hi.1 hf n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hes (n : Nat) : a.readSlot n = s.storageWords (.contractSlot (strategyOf s).toNat n) := ClaimCore.enterHop_slot s _ _ n
 change ClosedPoolAPR0 out
 intro hc hd
 have hc0 : s.readSlot IdleCDOEpochVariant.epochEndDate.slot = 0 := (hs _).symm.trans hc
 have hd0 : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := (hs _).symm.trans hd
 have hclosed := hi.2.closed_pool hc0 hd0
 have hpre : ActiveEmptyAPR0 a := by
   unfold ActiveEmptyAPR0 activeOpenPrincipal
   dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
   simp only [hes,hek (.mapChain 219 _ _) rfl]
   exact hclosed
 have hp := claimWithdrawRequest_preserves_emptyAPR0 hSU hpre h
 change out.storageWords (.contractSlot (strategyOf out).toNat 218) = 0 ∧
   (∑ u : Fin (2^160), openAPR0Principal out (Core.Address.ofNat u.val)) = 0
 unfold openAPR0Principal
 simp only [hst,hps,hpk (.mapChain 219 _ _) rfl,IdleCreditVault.epochNumber]
 exact hp

theorem cdo_claimWithdrawRequest_preserves_closedPool {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : ClosedPoolAPR0 t := by
 simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel strat q1 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q2 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 peel claimed q3 hClaim
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp hClaim
 obtain ⟨rfl,rfl⟩ := pure_success.mp h
 exact strategy_claimWithdrawRequest_preserves_closedPool hi hq

end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure


/-! Cash preservation through the existing generated CDO Hoare composition.
The complete nonprice deposit law derives all bounds from DeployState and actual success. -/
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps ClaimCore
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem xfer_target_nondec (m : Address → Uint256) (src dst target : Address) (amount : Uint256)
 (supply : Nat) (hi : (∑ u : Fin (2^160), (m (Core.Address.ofNat u.val)).val) ≤ supply)
 (hS : supply < Core.Uint256.modulus) (hb : amount.val ≤ (m src).val)
 (hs : src = target → amount = 0) : (m target).val ≤ (xferMap m src dst amount target).val := by
 by_cases he : src = target
 · rw [hs he,Steps.xferMap_zero]
 · by_cases hd : dst = target
   · subst dst
     rw [CollectionClosure.xfer_receiver_increases m src target amount supply hi hS hb he]
     exact Nat.le_add_right _ _
   · simp [xferMap,Ne.symm hd,Ne.symm he]

theorem cdo_safeTransfer_cash_nondec {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {dst : Address} {amount : Uint256} {v : Unit} (hi : DeployState s)
 (h : IdleCDOCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t) :
 (ubal s (tokenOf s) (strategyOf s)).val ≤ (ubal t (tokenOf s) (strategyOf s)).val := by
 have hs : IdleCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t := by
   simpa only [IdleCDOCreditVault._safeTransfer,IdleCreditVault._safeTransfer] using h
 obtain ⟨hb,_,hh⟩ := safeTransfer_spec (Steps.natne hi.deployment.cdo.ne_tok) hs
 rw [hh.hbal]
 apply xfer_target_nondec (ubal s (tokenOf s)) s.thisAddress dst (strategyOf s) amount
   (s.storageWords (.contractSlot (tokenOf s).toNat 2)).val
   hi.underlying.balances_le_supply hi.underlying.supply_lt_word
 · exact (Core.Uint256.le_def _ _).mp hb
 · intro he; exact False.elim (hi.deployment.cdo.ne_strat he)

theorem cdo_safeTransferFrom_cash_nondec {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {src dst : Address} {amount : Uint256} {v : Unit} (hi : DeployState s)
 (h : IdleCDOCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t) :
 (ubal s (tokenOf s) (strategyOf s)).val ≤ (ubal t (tokenOf s) (strategyOf s)).val := by
 have hs : IdleCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t := by
   simpa only [IdleCDOCreditVault._safeTransferFrom,IdleCreditVault._safeTransferFrom] using h
 obtain ⟨hb,_,_,hal,hh⟩ := safeTransferFrom_spec (Steps.natne hi.deployment.cdo.ne_tok) hs
 rw [hh.hbal]
 apply xfer_target_nondec (ubal s (tokenOf s)) src dst (strategyOf s) amount
   (s.storageWords (.contractSlot (tokenOf s).toNat 2)).val
   hi.underlying.balances_le_supply hi.underlying.supply_lt_word
 · exact (Core.Uint256.le_def _ _).mp hb
 · intro he
   subst src
   have hz : uallow s (tokenOf s) (strategyOf s) s.thisAddress = 0 := hi.allowances.no_reverse_underlying
   have hn : uallow s (tokenOf s) (strategyOf s) s.thisAddress ≠ Tokens.ERC20.MAX_UINT256 := by
     rw [hz]; decide +kernel
   have hx := hal hn
   rw [hz] at hx
   apply Core.Uint256.ext
   change amount.val = 0
   exact Nat.eq_zero_of_le_zero ((Core.Uint256.le_def _ _).mp hx)

def cashOf (s : ContractState) (tok strat : Address) : Nat := (ubal s tok strat).val

def cashFrm (tok strat : Address) : Frm where
 R := fun s t => Steps.AddrKeep s t ∧ cashOf s tok strat ≤ cashOf t tok strat
 I := (cdoDeployFrm tok strat).I
 refl := fun s => ⟨Steps.AddrKeep.refl s,Nat.le_refl _⟩
 trans := fun h1 h2 => ⟨h1.1.trans h2.1,h1.2.trans h2.2⟩

theorem cashFrm_of {tok strat : Address} {s t : ContractState}
 (hi : (cashFrm tok strat).I s) (ha : Steps.AddrKeep s t) (hd : DeployState t)
 (hc : cashOf s tok strat ≤ cashOf t tok strat) :
 (cashFrm tok strat).R s t ∧ (cashFrm tok strat).I t :=
 ⟨⟨ha,hc⟩,(cdoDeployFrm_of hi ha hd).2⟩

theorem cashFrm_writeSlot (tok strat : Address) (n : Nat) (v : Uint256)
 (hn : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot) :
 ∀ s, (cashFrm tok strat).I s → (cashFrm tok strat).R s (s.writeSlot n v) ∧ (cashFrm tok strat).I (s.writeSlot n v) := by
 intro s hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_writeSlot tok strat n v hn s hi
 exact ⟨⟨ha,by exact Nat.le_refl _⟩,hd⟩

theorem cashFrm_mapState (tok strat : Address) (n : Nat) (a : Address) (v : Uint256) :
 ∀ s, (cashFrm tok strat).I s → (cashFrm tok strat).R s (mapState s n a v) ∧ (cashFrm tok strat).I (mapState s n a v) := by
 intro s hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_mapState tok strat n a v s hi
 exact ⟨⟨ha,by exact Nat.le_refl _⟩,hd⟩

theorem cashFrm_withCallsRd (tok strat : Address) :
 ∀ s c r, (cashFrm tok strat).I s → (cashFrm tok strat).R s (withCallsRd s c r) ∧ (cashFrm tok strat).I (withCallsRd s c r) := by
 intro s c r hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_withCallsRd tok strat s c r hi
 exact ⟨⟨ha,Nat.le_refl _⟩,hd⟩

theorem cashFrm_withEvent (tok strat : Address) :
 ∀ s e, (cashFrm tok strat).I s → (cashFrm tok strat).R s (withEvent s e) ∧ (cashFrm tok strat).I (withEvent s e) := by
 intro s e hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_withEvent tok strat s e hi
 exact ⟨⟨ha,Nat.le_refl _⟩,hd⟩

theorem cashFrm_viewRet (tok strat : Address) :
 ∀ s t, (cashFrm tok strat).I s → (cashFrm tok strat).R s (viewRet s t) ∧ (cashFrm tok strat).I (viewRet s t) := by
 intro s t hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_viewRet tok strat s t hi
 exact ⟨⟨ha,Nat.le_refl _⟩,hd⟩

theorem cashFrm_safeTransfer (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
 (dst : Address) (amount : Uint256) : Hoare (cashFrm tok strat) (IdleCDOCreditVault._safeTransfer ctx tok dst amount) := by
 intro s v t hi h
 obtain ⟨ha,hd⟩ := cdoDeployFrm_safeTransfer tok strat ctx dst amount s v t hi h
 refine ⟨⟨ha,?_⟩,hd⟩
 rw [← hi.2.1] at h
 rw [← hi.2.1,← hi.2.2]
 exact cdo_safeTransfer_cash_nondec hi.1 h

theorem cashFrm_safeTransferFrom (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
 (src dst : Address) (amount : Uint256) : Hoare (cashFrm tok strat) (IdleCDOCreditVault._safeTransferFrom ctx tok src dst amount) := by
 intro s v t hi h
 obtain ⟨ha,hd⟩ := cdoDeployFrm_safeTransferFrom tok strat ctx src dst amount s v t hi h
 refine ⟨⟨ha,?_⟩,hd⟩
 rw [← hi.2.1] at h
 rw [← hi.2.1,← hi.2.2]
 exact cdo_safeTransferFrom_cash_nondec hi.1 h

theorem cashFrm_mulI (tok strat : Address) (a b : Core.Int256) :
    Hoare (cashFrm tok strat) (Stdlib.Math.mulPanic a b : Contract Core.Int256) :=
  Hoare.stateless (fun _ _ _ h => (mulI_success.mp h).2)


theorem cashFrm_divI (tok strat : Address) (a b : Core.Int256) :
    Hoare (cashFrm tok strat) (Stdlib.Math.divPanic a b : Contract Core.Int256) :=
  Hoare.stateless (fun _ _ _ h => (divI_success h).2.2.2)


theorem cashFrm_transferUnderlyingsFrom (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (src dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._transferUnderlyingsFrom ctx src dst amount) := by
  simp only [IdleCDOCreditVault._transferUnderlyingsFrom]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cashFrm_safeTransferFrom _ _ _ _ _ _


theorem cashFrm_transferUnderlyings (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._transferUnderlyings ctx dst amount) := by
  simp only [IdleCDOCreditVault._transferUnderlyings]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cashFrm_safeTransfer _ _ _ _ _


/-- Management accrual mutates only CDO accounting scalars. All token
worlds, approvals and recovery initialization remain deployed. -/

theorem cashFrm_epoch_accrueManagementFee (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._accrueManagementFee ctx) := by
  simp -zeta only [IdleCDOEpochVariant._accrueManagementFee,
    IdleCDOEpochVariant._managedContractValue, IdleCDOEpochVariant._contractTokenBalance,
    IdleCDOEpochVariant._calculateManagementFee, IdleCDOEpochVariant._strategyEpochNumber]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cashFrm_withCallsRd _ _
    | exact cashFrm_viewRet _ _


theorem cashFrm_epoch_getContractValue (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant.getContractValue ctx) := by
  simp only [IdleCDOEpochVariant.getContractValue, IdleCDOEpochVariant._erc20BalanceOf]
  repeat' hoare_step
  all_goals exact cashFrm_withCallsRd _ _


theorem cashFrm_epoch_virtualPriceAux (tok strat tr : Address)
    (nav lastNav lastTrancheNav split : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._virtualPriceAux tr nav lastNav lastTrancheNav split) := by
  simp -zeta only [IdleCDOEpochVariant._virtualPriceAux, IdleCDOEpochVariant._trancheSupply,
    IdleCDOEpochVariant._tranchePrice, IdleCDOEpochVariant._performanceFee]
  repeat' (first | exact cashFrm_mulI _ _ _ _ | exact cashFrm_divI _ _ _ _ | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cashFrm_withCallsRd _ _ | exact cashFrm_viewRet _ _


theorem cashFrm_epoch_updateAccounting (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._updateAccounting ctx) := by
  simp -zeta only [IdleCDOEpochVariant._updateAccounting, IdleCDOEpochVariant._emergencyShutdown,
    IdleCDOEpochVariant.paused, IdleCDOEpochVariant._pause, IdleCDOEpochVariant._performanceFee]
  repeat' (first
    | exact cashFrm_epoch_accrueManagementFee _ _ _
    | exact cashFrm_epoch_getContractValue _ _ _
    | exact cashFrm_epoch_virtualPriceAux _ _ _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cashFrm_withEvent _ _


theorem cashFrm_epoch_safeTransfer (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._safeTransfer ctx tok dst amount) := by
  intro s v t hi h
  have hb : IdleCDOCreditVault._safeTransfer ctx tok dst amount s = .success v t := by
    simpa only [IdleCDOEpochVariant._safeTransfer, IdleCDOCreditVault._safeTransfer] using h
  exact cashFrm_safeTransfer _ _ _ _ _ _ _ _ hi hb


theorem cashFrm_epoch_transferUnderlyings (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._transferUnderlyings ctx dst amount) := by
  simp only [IdleCDOEpochVariant._transferUnderlyings]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cashFrm_epoch_safeTransfer _ _ _ _ _


theorem cashFrm_epoch_skimDonatedAssets (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._skimDonatedAssets ctx) := by
  simp only [IdleCDOEpochVariant._skimDonatedAssets, IdleCDOEpochVariant._contractTokenBalance]
  repeat' (first | exact cashFrm_epoch_transferUnderlyings _ _ _ _ _ | hoare_step)
  all_goals exact cashFrm_withCallsRd _ _



theorem cashFrm_epoch_guarded (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (cashFrm tok strat) (IdleCDOEpochVariant._guarded ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant._guarded]
  repeat' (first | with_reducible exact cashFrm_epoch_getContractValue _ _ _ | with_reducible hoare_step)


theorem cashFrm_epoch_transferUnderlyingsFrom (tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (src dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._transferUnderlyingsFrom ctx src dst amount) := by
  simpa only [IdleCDOEpochVariant._transferUnderlyingsFrom, IdleCDOCreditVault._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom, IdleCDOCreditVault._safeTransferFrom,
    IdleCDOEpochVariant.token, IdleCDOCreditVault.token] using
      cashFrm_transferUnderlyingsFrom tok strat ctx src dst amount


theorem cashFrm_epoch_keyringCheckCredential (tok strat key : Address) (policy : Uint256) (user : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._keyringCheckCredential key policy user) := by
  simp only [IdleCDOEpochVariant._keyringCheckCredential]
  repeat' (with_reducible hoare_step)
  all_goals exact cashFrm_withCallsRd _ _


theorem cashFrm_epoch_contractTokenBalance (tok strat target : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._contractTokenBalance ctx target) := by
  simp only [IdleCDOEpochVariant._contractTokenBalance]
  repeat' (with_reducible hoare_step)
  all_goals exact cashFrm_withCallsRd _ _


theorem cashFrm_epoch_calcInterest (tok strat : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._calcInterest amount) := by
  simp -zeta only [IdleCDOEpochVariant._calcInterest, IdleCDOEpochVariant._getStrategyApr,
    IdleCDOEpochVariant._strategyGetApr, IdleCDOEpochVariant._calcInterestWithApr]
  repeat' (with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_calculateManagementFee (tok strat : Address) (nav duration : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._calculateManagementFee nav duration) := by
  simp -zeta only [IdleCDOEpochVariant._calculateManagementFee, IdleCDOEpochVariant._strategyEpochNumber]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_performanceFee (tok strat : Address) (gain : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._performanceFee gain) := by
  simp -zeta only [IdleCDOEpochVariant._performanceFee]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_calcTrancheInterestShare (tok strat : Address) (interest : Uint256) (tr : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._calcTrancheInterestShare interest tr) := by
  simp -zeta only [IdleCDOEpochVariant._calcTrancheInterestShare]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_lastSavedNAV (tok strat : Address) (tr : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._lastSavedNAV tr) := by
  simp -zeta only [IdleCDOEpochVariant._lastSavedNAV]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_projectedTrancheNAV (tok strat : Address) (interest : Uint256) (tr : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._projectedTrancheNAV interest tr amount) := by
  simp -zeta only [IdleCDOEpochVariant._projectedTrancheNAV]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._lastSavedNAV => exact cashFrm_epoch_lastSavedNAV _ _ _)
    | (deploy_call IdleCDOEpochVariant._calculateManagementFee => exact cashFrm_epoch_calculateManagementFee _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._virtualPriceAux => exact cashFrm_epoch_virtualPriceAux _ _ _ _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_borrower (tok strat : Address)  :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._borrower) := by
  simp -zeta only [IdleCDOEpochVariant._borrower, IdleCDOEpochVariant._strategyBorrower]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_trancheSupply (tok strat : Address) (tr : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._trancheSupply tr) := by
  simp -zeta only [IdleCDOEpochVariant._trancheSupply]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_isWalletAllowed (tok strat user : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant.isWalletAllowed user) := by
  simp -zeta only [IdleCDOEpochVariant.isWalletAllowed]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._keyringCheckCredential => exact cashFrm_epoch_keyringCheckCredential _ _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem erc20_mint_balance_nondec {s t : ContractState} {a target : Address} {amount : Uint256} {v : Unit}
 (hi : ActiveTokenConsistency s 0 2) (h : Tokens.ERC20._mint a amount s = .success v t) :
 (s.readMap 0 target).val ≤ (t.readMap 0 target).val := by
 have he := erc20_mint_success h
 have hp := erc20Mint_balances (a := a) hi (erc20_mint_checked h) (addressIndex target)
 simp only [address_of_index] at hp
 have ht : t.readMap 0 target = (Steps.erc20Mint s a amount).readMap 0 target := by rw [he]; rfl
 rw [ht,hp]
 by_cases ha : target = a
 · subst target
   simp only [Function.update_self]
   exact Nat.le_add_right _ _
 · have hn : addressIndex target ≠ addressIndex a := by
     intro hh
     have hh' := congrArg (fun u : Fin (2^160) => Core.Address.ofNat u.val) hh
     exact ha (by simpa only [address_of_index] using hh')
   simp [Function.update_of_ne hn,address_of_index]

def activeMintCashFrm (target : Address) : Frm where
 R := fun s t => (s.readMap 0 target).val ≤ (t.readMap 0 target).val
 I := fun s => ActiveTokenConsistency s 0 2
 refl := fun _ => Nat.le_refl _
 trans := Nat.le_trans

theorem activeMintCashFrm_mint_internal (target a : Address) (amount : Uint256) :
 Hoare (activeMintCashFrm target) (Tokens.IdleCDOTranche._mint a amount) := by
 intro s v t hi h
 have hb : Tokens.ERC20._mint a amount s = .success v t := by
   simpa only [Tokens.ERC20._mint,Tokens.IdleCDOTranche._mint,
    Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer,
    Tokens.IdleCDOTranche._beforeTokenTransfer,Tokens.IdleCDOTranche._afterTokenTransfer,
    Tokens.ERC20._balances,Tokens.ERC20._totalSupply,
    Tokens.IdleCDOTranche._balances,Tokens.IdleCDOTranche._totalSupply] using h
 exact ⟨erc20_mint_balance_nondec (target := target) hi hb,erc20_mint_preserves_activeTokenConsistency hi hb⟩

theorem activeMintCashFrm_mint (target a : Address) (amount : Uint256) :
 Hoare (activeMintCashFrm target) (Tokens.IdleCDOTranche.mint a amount) := by
 simp only [Tokens.IdleCDOTranche.mint]
 repeat' (first | exact activeMintCashFrm_mint_internal target _ _ | apply_assumption | hoare_jp | hoare_step)

theorem tranche_mint_cash_nondec {s t : ContractState} {tr dst : Address} {amount : Uint256} {v : Unit}
 (hi : DeployState s) (hne : s.thisAddress ≠ tr)
 (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t) :
 cashOf s (tokenOf s) (strategyOf s) ≤ cashOf t (tokenOf s) (strategyOf s) := by
 by_cases he : tr = tokenOf s
 · subst tr
   obtain ⟨a,ha,rfl⟩ := (hopCall_success hne).mp h
   have hm := (activeMintCashFrm_mint (strategyOf s) dst amount _ _ _ (tokenConsistency_enterHop hi.underlying) ha).1
   change ((s.enterHop s.thisAddress (tokenOf s)).readMap 0 (strategyOf s)).val ≤ (a.readMap 0 (strategyOf s)).val at hm
   unfold cashOf ubal
   rw [ClaimCore.exitHop_scoped_callee s a _ _ (Steps.natne hne) (.map 0 (strategyOf s)) rfl]
   simpa only [ContractState.readMap,ContractState.storageMap,
    ClaimCore.enterHop_plainNonSlot s s.thisAddress (tokenOf s) (.map 0 (strategyOf s)) rfl] using hm
 · unfold cashOf ubal
   rw [tranche_mint_hop_map hne hi.deployment.cdo.ne_tok h 0 (strategyOf s) (Or.inr (Ne.symm he))]

-- Fixed CDO coordinates allow composition through tranche-address reads.
def cashFixedFrm (cdo tok strat : Address) : Frm where
 R := (cashFrm tok strat).R
 I := fun s => (cashFrm tok strat).I s ∧ s.thisAddress = cdo
 refl := (cashFrm tok strat).refl
 trans := (cashFrm tok strat).trans

theorem cashFixedFrm_lift {α : Type} (cdo tok strat : Address) (body : Contract α)
 (hb : Hoare (cashFrm tok strat) body) : Hoare (cashFixedFrm cdo tok strat) body := by
 intro s v t hi h
 obtain ⟨ha,hd⟩ := hb _ _ _ hi.1 h
 exact ⟨ha,hd,ha.1.this_eq.trans hi.2⟩

theorem cashFixedFrm_writeSlot (cdo tok strat : Address) (n : Nat) (v : Uint256)
 (hn : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot) :
 ∀ s, (cashFixedFrm cdo tok strat).I s → (cashFixedFrm cdo tok strat).R s (s.writeSlot n v) ∧ (cashFixedFrm cdo tok strat).I (s.writeSlot n v) := by
 intro s hi
 obtain ⟨ha,hd⟩ := cashFrm_writeSlot tok strat n v hn s hi.1
 exact ⟨ha,hd,ha.1.this_eq.trans hi.2⟩

theorem cashFixedFrm_viewRet (cdo tok strat : Address) :
 ∀ s t, (cashFixedFrm cdo tok strat).I s → (cashFixedFrm cdo tok strat).R s (viewRet s t) ∧ (cashFixedFrm cdo tok strat).I (viewRet s t) := by
 intro s t hi
 obtain ⟨ha,hd⟩ := cashFrm_viewRet tok strat s t hi.1
 exact ⟨ha,hd,ha.1.this_eq.trans hi.2⟩

theorem cashFixedFrm_trancheMint (cdo tok strat tr dst : Address) (amount : Uint256)
 (hne : cdo ≠ tr) : Hoare (cashFixedFrm cdo tok strat) (Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount)) := by
 intro s v t hi h
 have hn : s.thisAddress ≠ tr := by rw [hi.2]; exact hne
 obtain ⟨ha,hd⟩ := cdoFixedDeployFrm_trancheMint cdo tok strat tr dst amount hne s v t hi h
 refine ⟨⟨ha,?_⟩,hd⟩
 rw [← hi.1.2.1,← hi.1.2.2]
 exact tranche_mint_cash_nondec hi.1.1 hn h
theorem cashFixedFrm_epoch_mintShares (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (shares underlyings : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._mintShares ctx tr dst shares underlyings) := by
  simp -zeta only [IdleCDOEpochVariant._mintShares, IdleCDOEpochVariant._trancheMint]
  refine Hoare.bind' (cashFixedFrm_trancheMint cdo tok strat tr dst shares hne) (fun _ => ?_)
  repeat' (first | with_reducible hoare_step)
  all_goals exact cashFixedFrm_writeSlot _ _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 9600000 in
theorem cashFixedFrm_epoch_mintSharesAtCurrPrice (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amount dst tr) := by
  simp -zeta only [IdleCDOEpochVariant._mintSharesAtCurrPrice, IdleCDOEpochVariant._lastSavedNAV, IdleCDOEpochVariant._trancheSupply]
  repeat' (first | with_reducible exact cashFixedFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne | apply_assumption | hoare_jp | with_reducible hoare_step)
  all_goals exact cashFixedFrm_viewRet _ _ _


theorem cashFrm_epoch_strategyMint (tok strat : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
 Hoare (cashFrm tok strat) (IdleCDOEpochVariant._strategyMintStrategyTokens ctx strat amount) := by
 intro s v t hi h
 have hread : ∃ w, (cdoFixedDeployFrm s.thisAddress tok strat).I w ∧ strat = w.readAddrSlot 212 := by
   refine ⟨s,⟨hi,rfl⟩,?_⟩
   exact hi.2.2.symm
 obtain ⟨ha,hd⟩ := cdoFixedDeployFrm_epoch_strategyMint_read s.thisAddress tok strat strat ctx amount hread
   s v t ⟨hi,rfl⟩ h
 have hw : CdoWired strat tok (aaOf s) (bbOf s) s := by
   simpa only [hi.2.1,hi.2.2] using hi.1.deployment.cdo
 have hj := strategyMintTokens_hop hw h
 have hn : tok.toNat ≠ s.thisAddress.toNat := by
   rw [← hi.2.1]
   exact Steps.natne hi.1.deployment.cdo.ne_tok.symm
 have hts : tok.toNat ≠ strat.toNat := by
   rw [← hi.2.1,← hi.2.2]
   exact Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm
 have hc : t.storageWords (.scoped tok.toNat (.map 0 strat)) = s.storageWords (.scoped tok.toNat (.map 0 strat)) := by
   rw [hj.sw]
   apply hopEffect_sw _ (by simp [OwnAlias,hn]) (by intro _; rfl)
   apply strategyMint_sw
   all_goals simp [Steps.toInner,hts]
 exact ⟨⟨ha,by unfold cashOf ubal; rw [hc]⟩,hd.1⟩

theorem cashFixedFrm_epoch_strategyMint_read (cdo tok strat target : Address)
 (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
 (hread : ∃ s, (cashFixedFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
 Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._strategyMintStrategyTokens ctx target amount) := by
 obtain ⟨s,hi,he⟩ := hread
 rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
 apply cashFixedFrm_lift
 exact cashFrm_epoch_strategyMint tok strat ctx amount
theorem cashFixedFrm_depositDuringEpoch (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant.depositDuringEpoch ctx amount tr) := by
  simp -zeta only [IdleCDOEpochVariant.depositDuringEpoch, IdleCDOEpochVariant._checkTranche,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._mintStrategyTokens]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._mintShares => with_reducible exact cashFixedFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariant._skimDonatedAssets => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_call IdleCDOEpochVariant._guarded => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_guarded _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateAccounting => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyingsFrom => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyings => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._calcInterest => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_calcInterest _ _ _))
    | (deploy_call IdleCDOEpochVariant._projectedTrancheNAV => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_projectedTrancheNAV _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._borrower => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_borrower _ _))
    | (deploy_call IdleCDOEpochVariant._trancheSupply => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_trancheSupply _ _ _))
    | (deploy_call IdleCDOEpochVariant.isWalletAllowed => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_isWalletAllowed _ _ _))
    | (deploy_call IdleCDOEpochVariant._strategyMintStrategyTokens => (with_reducible apply cashFixedFrm_epoch_strategyMint_read; simpa only [IdleCDOEpochVariant.strategy] using ha))
    | deploy_assumption
    | deploy_join
    | with_reducible hoare_step)
  all_goals exact cashFixedFrm_writeSlot _ _ _ _ _ (by decide +kernel)


theorem depositDuringEpoch_preserves_reserve {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : ReserveBound t := by
 obtain ⟨htr,_,_,_,_⟩ := depositDuringEpoch_success href hi.1.deployment.cdo hkey h
 have hne : s.thisAddress ≠ tr := by
   rcases htr with he | he
   · rw [he]; exact hi.1.deployment.cdo.ne_aa
   · rw [he]; exact hi.1.deployment.cdo.ne_bb
 have hc := cashFixedFrm_depositDuringEpoch s.thisAddress (tokenOf s) (strategyOf s) tr ctx amount hne
   s v t ⟨⟨hi.1,rfl,rfl⟩,rfl⟩ h
 have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf t = tokenOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have hf := depositDuringEpoch_frame href hi.1.deployment.cdo hkey h
 have hns := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have hr : t.storageWords (.contractSlot (strategyOf s).toNat 222) = s.storageWords (.contractSlot (strategyOf s).toNat 222) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey]) (by simp [DdW,DdW1,AccW,SkimW])
 change (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val ≤
   (t.storageWords (.scoped (tokenOf t).toNat (.map 0 (strategyOf t)))).val
 rw [hst,htok,hr]
 exact hi.2.reserve.trans hc.1.2

theorem depositDuringEpoch_preserves_nonprice {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
 DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
 (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
 ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
 obtain ⟨hd,hf,ha,hn,he,hc,hs,hp⟩ := depositDuringEpoch_preserves_ledger href hkey hi h
 exact ⟨hd,hf,ha,hn,he,depositDuringEpoch_preserves_reserve href hkey hi h,hc,hs,hp⟩

theorem depositDuringEpoch_nonprice_nonvacuous : ∃ s t v, Phase4InvD s ∧
 RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
 s.readAddrSlot keyringSlot = 0 ∧
 IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t ∧
 ReserveBound t := by
 obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB CE4Deployed.succeeds_true
 have hs : strategyOf CE4Deployed.before = Steps.Witness.strat := CE4Deployed.before_wired.strat_eq
 have ht : tokenOf CE4Deployed.before = Steps.Witness.tok := CE4Deployed.before_wired.tok_eq
 have hc : CE4Deployed.before.thisAddress = Steps.Witness.cdo := by decide +kernel
 have href : RefinesPareto Steps.Witness.ctx CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before) (tokenOf CE4Deployed.before) := by
   rw [hc,hs,ht]
   exact pareto_refines _ _ _
 have hkey : CE4Deployed.before.readAddrSlot keyringSlot = 0 := by decide +kernel
 have hrun := run_success_iff.mp h
 exact ⟨CE4Deployed.before,t,v,CE4Deployed.before_Phase4InvD,href,hkey,hrun,
   depositDuringEpoch_preserves_reserve href hkey CE4Deployed.before_Phase4InvD hrun⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CdoRequestClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem cdo_requestWithdraw_preserves_cdoNoReceipts {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (hself : CdoDoesNotRequestItself s)
 (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
 CdoNoReceipts t := by
 have hj := (cdo_requestWithdraw_success href hi.1.deployment.cdo hkey h).2.2.2.1
 have hf := cdo_requestWithdraw_frame href hi.1.deployment.cdo hkey h
 have hc := requestWithdrawState_this_sender (tr := tr) hi.1.deployment.cdo amount
 have hthis : t.thisAddress = s.thisAddress := by rw [hj]; exact hc.1
 have hst : strategyOf t = strategyOf s := by
   have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
   exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
 have hn : s.thisAddress ≠ s.sender := Ne.symm hself
 have hnu : s.thisAddress.toNat ≠ s.sender.toNat := Steps.natne hn
 have hns : (strategyOf s).toNat ≠ s.thisAddress.toNat := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have hm (n : Nat) (h209 : n = 209 ∨ n = 210 ∨ n = 227) :
   t.storageWords (.scoped (strategyOf s).toNat (.map n s.thisAddress)) =
   s.storageWords (.scoped (strategyOf s).toNat (.map n s.thisAddress)) := by
   rcases h209 with rfl | rfl | rfl
   all_goals
     exact hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
       (by simp [RequestW,AccW,SkimW,BurnW,StratReqW,hn])
 have hp (n : Nat) (h0 : n = 0 ∨ n = 2) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [s.thisAddress.toNat] n)) =
   s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [s.thisAddress.toNat] n)) := by
   rcases h0 with rfl | rfl
   all_goals
     exact hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
       (by simp [RequestW,AccW,SkimW,BurnW,StratReqW,hnu])
 unfold CdoNoReceipts receiptShareBasis
 rw [hthis,hst,hm 209 (by simp),hm 210 (by simp),hm 227 (by simp),hp 0 (by simp),hp 2 (by simp)]
 exact hi.2.cdo_no_receipts

theorem cdo_requestWithdraw_preserves_foreign_stampRange {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr u : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s) (hu : u ≠ s.sender)
 (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 1))).val ≤
   (t.storageWords (.contractSlot (strategyOf t).toNat 216)).val ∧
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 0)) = 0 →
   t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 1)) = 0) := by
 have hf := cdo_requestWithdraw_frame href hi.1.deployment.cdo hkey h
 have hst : strategyOf t = strategyOf s := by
   have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
   exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
 have hnu := Steps.natne hu
 have hns := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have he : t.storageWords (.contractSlot (strategyOf s).toNat 216) =
   s.storageWords (.contractSlot (strategyOf s).toNat 216) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey])
     (by simp [RequestW,AccW,SkimW,BurnW,StratReqW])
 have hp (n : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] n)) =
   s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] n)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
     (by simp [RequestW,AccW,SkimW,BurnW,StratReqW,hnu])
 rw [hst,he,hp 0,hp 1]
 exact hi.2.stamp_range u

theorem cdo_requestWithdraw_receipt_nonvacuous : ∃ s t v, Phase4InvD s ∧
 RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
 s.readAddrSlot keyringSlot = 0 ∧ CdoDoesNotRequestItself s ∧
 IdleCDOEpochVariant.requestWithdraw Steps.Witness.ctx 1000000000000000000 Steps.Witness.aa s = .success v t ∧
 CdoNoReceipts t ∧
 ((t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 1))).val ≤
   (t.storageWords (.contractSlot (strategyOf t).toNat 216)).val ∧
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 0)) = 0 →
   t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 1)) = 0)) := by
 obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB CdoRequestNonvacuity.succeeds
 have hc : CdoRequestNonvacuity.before.thisAddress = Steps.Witness.cdo := by decide +kernel
 have hs : strategyOf CdoRequestNonvacuity.before = Steps.Witness.strat := by decide +kernel
 have ht : tokenOf CdoRequestNonvacuity.before = Steps.Witness.tok := by decide +kernel
 have href : RefinesPareto Steps.Witness.ctx CdoRequestNonvacuity.before.thisAddress
   (strategyOf CdoRequestNonvacuity.before) (tokenOf CdoRequestNonvacuity.before) := by
   rw [hc,hs,ht]
   exact pareto_refines _ _ _
 have hkey : CdoRequestNonvacuity.before.readAddrSlot keyringSlot = 0 := by decide +kernel
 have hself : CdoDoesNotRequestItself CdoRequestNonvacuity.before := by unfold CdoDoesNotRequestItself; decide +kernel
 have hrun := run_success_iff.mp h
 exact ⟨CdoRequestNonvacuity.before,t,v,CdoRequestNonvacuity.before_Phase4InvD,href,hkey,hself,hrun,
   cdo_requestWithdraw_preserves_cdoNoReceipts href hkey CdoRequestNonvacuity.before_Phase4InvD hself hrun,
   cdo_requestWithdraw_preserves_foreign_stampRange href hkey CdoRequestNonvacuity.before_Phase4InvD (Ne.symm hself) hrun⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.CdoRequestClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.EpochDepositRunningCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before := StopPhaseCE.before
def entry (bbEntry : Bool) := if bbEntry then IdleCDOEpochVariant.depositBB ctx 1 else IdleCDOEpochVariant.depositAA ctx 1
def result (bbEntry : Bool) := (entry bbEntry).run before
def after (bbEntry : Bool) := match result bbEntry with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem before_Phase4InvD : Phase4InvD before := StopPhaseCE.before_Phase4InvD

theorem succeeds (bbEntry : Bool) : okB (result bbEntry) = true := by
  cases bbEntry <;> decide +kernel

theorem actual_success (bbEntry : Bool) : ∃ v, entry bbEntry before = .success v (after bbEntry) := by
  obtain ⟨v,t,h⟩ := ok_of_okB (succeeds bbEntry)
  have ht : after bbEntry = t := by simp [after,h]
  exact ⟨v,by simpa only [ht] using run_success_iff.mp h⟩

theorem before_fields : before.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 1 ∧
    before.storageWords (.contractSlot strat.toNat 218) = 200 ∧
    before.storageWords (.contractSlot strat.toNat 216) = 0 := by decide +kernel

theorem after_fields (bbEntry : Bool) : strategyOf (after bbEntry) = strat ∧
    (after bbEntry).storageWords (.contractSlot strat.toNat 218) = 200 ∧
    (after bbEntry).storageWords (.contractSlot strat.toNat 216) = 1 ∧
    (after bbEntry).readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
  cases bbEntry <;> decide +kernel

theorem stamp_kept (bbEntry : Bool) (u : Address) :
    (after bbEntry).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) =
      before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) := by
  obtain ⟨v,h⟩ := actual_success bbEntry
  have hw : CdoWired strat tok aa bb before := by
    simpa only [show strategyOf before = strat from by decide +kernel,
      show tokenOf before = tok from by decide +kernel,
      show aaOf before = aa from by decide +kernel,
      show bbOf before = bb from by decide +kernel] using before_Phase4InvD.1.deployment.cdo
  have hc : before.thisAddress = cdo := by decide +kernel
  have href : RefinesPareto ctx before.thisAddress strat tok := by
    rw [hc]; exact pareto_refines cdo strat tok
  cases bbEntry
  · exact epochDepositAA_frame href hw (by decide +kernel) h _ (by simp [OwnAlias,hc]; decide +kernel) (by rfl)
      (by simp [EpochDepositW,DepositW,AccW,SkimW])
  · exact epochDepositBB_frame href hw (by decide +kernel) h _ (by simp [OwnAlias,hc]; decide +kernel) (by rfl)
      (by simp [EpochDepositW,DepositW,AccW,SkimW])

theorem open_principal_zero (bbEntry : Bool) (u : Address) : openAPR0Principal (after bbEntry) u = 0 := by
  have hr := (before_Phase4InvD.2.stamp_range u).1
  have hs : strategyOf before = strat := by decide +kernel
  rw [hs,before_fields.2.2] at hr
  have hz : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 :=
    Core.Uint256.ext (Nat.eq_zero_of_le_zero hr)
  have hstamp : (after bbEntry).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 :=
    (stamp_kept bbEntry u).trans hz
  have hepoch : (after bbEntry).storageWords (.contractSlot strat.toNat IdleCreditVault.epochNumber.slot) = 1 := by
    simpa only [IdleCreditVault.epochNumber] using (after_fields bbEntry).2.2.1
  unfold openAPR0Principal
  apply if_neg
  rw [(after_fields bbEntry).1,hstamp,hepoch]
  decide +kernel

theorem after_not_Phase4InvD (bbEntry : Bool) : ¬ Phase4InvD (after bbEntry) := by
  intro hi
  have h := hi.2.apr0.1 (after_fields bbEntry).2.2.2
  unfold OpenAPR0Accounting at h
  simp only [IdleCreditVault.apr0TotalPrincipal] at h
  simp_rw [open_principal_zero] at h
  rw [Finset.sum_const_zero,(after_fields bbEntry).1,(after_fields bbEntry).2.1] at h
  contradiction

theorem epoch_depositAA_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositAA ctx 1 s = .success v t ∧ ¬ Phase4InvD t := by
  obtain ⟨v,h⟩ := actual_success false
  exact ⟨before,after false,v,before_Phase4InvD,h,after_not_Phase4InvD false⟩

theorem epoch_depositBB_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositBB ctx 1 s = .success v t ∧ ¬ Phase4InvD t := by
  obtain ⟨v,h⟩ := actual_success true
  exact ⟨before,after true,v,before_Phase4InvD,h,after_not_Phase4InvD true⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.EpochDepositRunningCE
