import ParetoCreditVault.Audit.Verity.Source.InvariantMint

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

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

end ParetoCreditVault.Audit.Verity.Source.Invariant
