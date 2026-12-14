import ParetoCreditVault.Audit.Verity.Source.InvariantDepositBase

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem cdoFixedDeployFrm_deposit (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOCreditVault._deposit ctx amount tr) := by
  simp -zeta only [IdleCDOCreditVault._deposit,
    IdleCDOCreditVault._depositInStrategy,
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

end ParetoCreditVault.Audit.Verity.Source.Invariant
