import ParetoCreditVault.Audit.Verity.Source.InvRequestKeyringStamp
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestKeyring
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps APR0Closure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem cdoFixedDeployFrm_requestWithdraw (cdo tok strat tr : Address)
    (base : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context base allowed fails) amount tr) := by
  let ctx := Keyring.context base allowed fails
  simp -zeta only [IdleCDOEpochVariantKeyring.requestWithdraw, IdleCDOEpochVariantKeyring._checkTranche,
    IdleCDOEpochVariantKeyring._checkNotAllowed, IdleCDOEpochVariantKeyring._isInstantWithdrawEnabled,
    IdleCDOEpochVariantKeyring._getUnscaledApr, IdleCDOEpochVariantKeyring._strategyUnscaledApr]
  repeat' (first
    | (deploy_call IdleCDOEpochVariantKeyring._withdrawOps => exact cdoFixedDeployFrm_epoch_withdrawOps _ _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariantKeyring._skimDonatedAssets => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._updateAccounting => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring.isWalletAllowed => exact cdoFixedDeployFrm_lift _ _ _ _ (KeyringBridge.cdoDeployFrm_wallet _ _ base allowed fails _))
    | (deploy_call IdleCDOEpochVariantKeyring._userTrancheBal => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_userTrancheBal _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._trancheToUnderlyings => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_trancheToUnderlyings _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._calcInterestWithdrawRequest => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_calcInterestWithdrawRequest _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._totalWithdrawFees => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_totalWithdrawFees _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._strategyRequestWithdraw => (apply cdoFixedDeployFrm_epoch_strategyRequestWithdraw_read; simpa only [IdleCDOEpochVariantKeyring.strategy,IdleCDOEpochVariant.strategy] using ha))
    | (deploy_call IdleCDOEpochVariantKeyring._strategyRequestInstantWithdraw => (apply cdoFixedDeployFrm_epoch_strategyRequestInstantWithdraw_read; simpa only [IdleCDOEpochVariantKeyring.strategy,IdleCDOEpochVariant.strategy] using ha))
    | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals first
    | exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)
    | exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdo_requestWithdraw_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (hi : DeployState s) (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : DeployState t := by
  have htr : tr = aaOf s ∨ tr = bbOf s := by
    have hx := h
    unfold IdleCDOEpochVariantKeyring.requestWithdraw at hx
    obtain ⟨u, s1, hc, _⟩ := bindM_success.mp hx
    exact (Steps.checkTranche_success hc).1
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hi.deployment.cdo.ne_aa
    · rw [e]; exact hi.deployment.cdo.ne_bb
  exact (cdoFixedDeployFrm_requestWithdraw s.thisAddress (tokenOf s) (strategyOf s) tr ctx allowed fails amount hne
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestKeyring
