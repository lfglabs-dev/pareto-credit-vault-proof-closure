import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStopFull
import ParetoCreditVault.Audit.Verity.Source.InvariantClosureInstantClaims

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- A composed CDO frame keeping the lifecycle words transports the clause. -/
theorem cdoFrame_preserves_RunningEndDate {strat tok : Address} {keep : Nat → Prop}
    {α : Type} {c : Contract α} {s t : ContractState} {v : α}
    (hf : Hoare (cdoFrm strat tok keep) c)
    (hr : keep IdleCDOEpochVariant.isEpochRunning.slot)
    (he : keep IdleCDOEpochVariant.epochEndDate.slot)
    (hw : CdoInv strat tok s) (hi : RunningEndDate s)
    (h : c s = .success v t) : RunningEndDate t := by
  have hp := (hf s v t hw h).1
  exact RunningEndDate.transport hi (hp.keep_eq _ (Or.inl hr)) (hp.keep_eq _ (Or.inl he))

theorem cdo_claimWithdrawRequest_preserves_RunningEndDate
    (ctx : Contracts.ExecutableCallContext) {s t : ContractState} {v : Unit}
    (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : RunningEndDate t :=
  cdoFrame_preserves_RunningEndDate
    (cdo_claimWithdrawRequest_frame (strategyOf s) (tokenOf s) ctx) trivial trivial
    (deployment_cdoFrm hw (fun _ => True)) hi h

theorem cdo_claimInstantWithdrawRequest_preserves_RunningEndDate
    (ctx : Contracts.ExecutableCallContext) {s t : ContractState} {v : Unit}
    (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) : RunningEndDate t :=
  cdoFrame_preserves_RunningEndDate
    (cdo_claimInstantWithdrawRequest_frame (strategyOf s) (tokenOf s) ctx) trivial trivial
    (deployment_cdoFrm hw (fun _ => True)) hi h

namespace EpochClaimWitness
open Steps.Witness

def before (instant : Bool) : ContractState :=
  ((ClaimNonvacuity.before instant).writeSlot IdleCDOEpochVariant._paused.slot 1).writeSlot
    IdleCDOEpochVariant.isEpochRunning.slot 0

theorem before_wiring (instant : Bool) : DeploymentWiring (before instant) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> cases instant <;> decide +kernel
  all_goals cases instant <;> decide +kernel

theorem before_RunningEndDate (instant : Bool) : RunningEndDate (before instant) := by
  cases instant <;> apply RunningEndDate.of_stopped <;> decide +kernel

def normalAfter : ContractState := Interest1Stop.Episode.runPost
  (IdleCDOEpochVariant.claimWithdrawRequest ctx) (before false)
def instantAfter : ContractState := Interest1Stop.Episode.runPost
  (IdleCDOEpochVariant.claimInstantWithdrawRequest ctx) (before true)

theorem normal_success : IdleCDOEpochVariant.claimWithdrawRequest ctx (before false) =
    .success () normalAfter := by
  have hok : okB ((IdleCDOEpochVariant.claimWithdrawRequest ctx).run (before false)) = true := by
    decide +kernel
  obtain ⟨v, hv⟩ := Interest1Stop.Episode.runPost_success _ _ hok
  cases v
  exact hv

theorem instant_success : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx (before true) =
    .success () instantAfter := by
  have hok : okB ((IdleCDOEpochVariant.claimInstantWithdrawRequest ctx).run (before true)) = true := by
    decide +kernel
  obtain ⟨v, hv⟩ := Interest1Stop.Episode.runPost_success _ _ hok
  cases v
  exact hv

theorem normal_nonvacuous : DeploymentWiring (before false) ∧ RunningEndDate (before false) ∧
    IdleCDOEpochVariant.claimWithdrawRequest ctx (before false) = .success () normalAfter ∧
    RunningEndDate normalAfter :=
  ⟨before_wiring false,before_RunningEndDate false,normal_success,
    cdo_claimWithdrawRequest_preserves_RunningEndDate ctx (before_wiring false)
      (before_RunningEndDate false) normal_success⟩

theorem instant_nonvacuous : DeploymentWiring (before true) ∧ RunningEndDate (before true) ∧
    IdleCDOEpochVariant.claimInstantWithdrawRequest ctx (before true) = .success () instantAfter ∧
    RunningEndDate instantAfter :=
  ⟨before_wiring true,before_RunningEndDate true,instant_success,
    cdo_claimInstantWithdrawRequest_preserves_RunningEndDate ctx (before_wiring true)
      (before_RunningEndDate true) instant_success⟩
/-- Both public witnesses clear a nonzero strategy withdrawal receipt. -/
theorem nonzero_claim_effects :
    (before false).storageWords (.scoped strat.toNat (.map 209 user)) = 200 ∧
    normalAfter.storageWords (.scoped strat.toNat (.map 209 user)) = 0 ∧
    (before true).storageWords (.scoped strat.toNat (.map 210 user)) = 200 ∧
    instantAfter.storageWords (.scoped strat.toNat (.map 210 user)) = 0 := by
  decide +kernel

end EpochClaimWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
