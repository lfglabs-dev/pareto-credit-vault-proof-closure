import ParetoCreditVault.Audit.Verity.Source.InvariantEpochDeposit

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators
section DeploymentClosure
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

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

theorem cdoDeployFrm_epoch_performanceFee (tok strat : Address) (interest mgmt : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._performanceFee interest mgmt) := by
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

theorem cdoDeployFrm_epoch_projectedTrancheNAV (tok strat : Address) (interest amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._projectedTrancheNAV interest amount) := by
  simp -zeta only [IdleCDOEpochVariant._projectedTrancheNAV, IdleCDOEpochVariant._performanceFee]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._calculateManagementFee => exact cdoDeployFrm_epoch_calculateManagementFee _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_isSingleTrancheFixedRate (tok strat credit : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._isSingleTrancheFixedRate credit) := by
  simp -zeta only [IdleCDOEpochVariant._isSingleTrancheFixedRate, IdleCDOEpochVariant._getUnscaledApr,
    IdleCDOEpochVariant._strategyUnscaledApr, IdleCDOEpochVariant._trancheSupply]
  repeat' (first
    | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cdoDeployFrm_viewRet _ _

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
  simp -zeta only [IdleCDOEpochVariant.depositDuringEpoch,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._mintStrategyTokens]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._mintShares => with_reducible exact cdoFixedDeployFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariant._skimDonatedAssets => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_call IdleCDOEpochVariant._guarded => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_guarded _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateAccounting => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyingsFrom => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyings => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._calcInterest => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_calcInterest _ _ _))
    | (deploy_call IdleCDOEpochVariant._projectedTrancheNAV => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_projectedTrancheNAV _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._isSingleTrancheFixedRate => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_isSingleTrancheFixedRate _ _ _))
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
  have htr : tr = aaOf s := by
    have hx := h
    unfold IdleCDOEpochVariant.depositDuringEpoch at hx
    obtain ⟨aaT, s1, haa, hx⟩ := bindM_success.mp hx
    obtain ⟨haa', hs1⟩ := getStorageAddr_inv haa
    subst s1
    obtain ⟨e2, s2, h2, hx⟩ := bindM_success.mp hx
    obtain ⟨_, hs2⟩ := getStorage_inv h2
    subst s2
    obtain ⟨e3, s3, h3, hx⟩ := bindM_success.mp hx
    obtain ⟨_, hs3⟩ := getStorage_inv h3
    subst s3
    by_cases htr0 : tr = aaT
    · exact htr0.trans haa'
    · have hne_b : (tr != aaT) = true := bne_iff_ne.mpr htr0
      simp only [hne_b, Bool.true_or, if_true] at hx
      obtain ⟨_, _, hrev, _⟩ := bindM_success.mp hx
      exact absurd hrev revertCustomError_not_success
  have hne : s.thisAddress ≠ tr := by
    rw [htr]; exact hi.deployment.cdo.ne_aa
  exact (cdoFixedDeployFrm_depositDuringEpoch s.thisAddress (tokenOf s) (strategyOf s) tr ctx amount hne
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1

end DeploymentClosure
end ParetoCreditVault.Audit.Verity.Source.Invariant
