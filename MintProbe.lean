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


end DeploymentClosure
end ParetoCreditVault.Audit.Verity.Source.Invariant
