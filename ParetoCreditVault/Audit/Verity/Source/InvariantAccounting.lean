import ParetoCreditVault.Audit.Verity.Source.InvariantDeploymentBase

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators
section DeploymentClosure
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem cdoDeployFrm_updateSplitRatio' (tok strat : Address) (ratio : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._updateSplitRatio ratio) := by
  simp -zeta only [IdleCDOCreditVault._updateSplitRatio]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)

theorem cdoDeployFrm_updateAccounting (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._updateAccounting ctx) := by
  simp -zeta only [IdleCDOCreditVault._updateAccounting, IdleCDOCreditVault._emergencyShutdown]
  repeat' (first
    | exact cdoDeployFrm_accrueManagementFee _ _ _
    | exact cdoDeployFrm_getContractValue _ _ _
    | exact cdoDeployFrm_virtualPriceAux _ _ _ _ _ _ _
    | exact cdoDeployFrm_updateSplitRatio' _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)

theorem cdoDeployFrm_forceUpdateAccounting (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._forceUpdateAccounting ctx) := by
  simp -zeta only [IdleCDOCreditVault._forceUpdateAccounting]
  repeat' (first | exact cdoDeployFrm_updateAccounting _ _ _ | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)




end DeploymentClosure
end ParetoCreditVault.Audit.Verity.Source.Invariant
