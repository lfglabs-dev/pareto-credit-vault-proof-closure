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
  refine Hoare.bind' (Hoare.bind' (Hoare.hopCallView' _ _ (cdoFixedDeployFrm_viewRet cdo tok strat)) (fun _ => Hoare.pure' _)) (fun supply => ?_)
  hoare_jp
  · refine Hoare.bind' (cdoFixedDeployFrm_mintShares cdo tok strat tr dst ctx _ _ hne) (fun _ => Hoare.pure' _)
  · repeat' (first | exact hjp _ _ | with_reducible hoare_step)


end DeploymentClosure
end ParetoCreditVault.Audit.Verity.Source.Invariant
