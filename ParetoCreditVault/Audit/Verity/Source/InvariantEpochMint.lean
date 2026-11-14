import ParetoCreditVault.Audit.Verity.Source.InvariantDeposit

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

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
  refine Hoare.bind' (Hoare.bind' (Hoare.hopCallView' _ _ (cdoFixedDeployFrm_viewRet cdo tok strat)) (fun _ => Hoare.pure' _)) (fun supply => ?_)
  hoare_jp
  · refine Hoare.bind' (cdoFixedDeployFrm_epoch_mintShares cdo tok strat tr dst ctx _ _ hne) (fun _ => Hoare.pure' _)
  · repeat' (first | exact hjp _ _ | with_reducible hoare_step)

end ParetoCreditVault.Audit.Verity.Source.Invariant
