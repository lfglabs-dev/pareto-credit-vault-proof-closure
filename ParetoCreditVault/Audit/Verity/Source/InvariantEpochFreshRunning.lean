import ParetoCreditVault.Audit.Verity.Source.InvariantEpochPublicTrace
import ParetoCreditVault.Audit.Verity.Source.InvariantStopZeroEndCE
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
namespace EpochFreshRunningWitness

def started := Interest1Stop.Episode.runPost (IdleCDOEpochVariant.startEpoch Steps.Witness.ctx) Deployment.Witness.after

theorem start_ok : Steps.Witness.okB ((IdleCDOEpochVariant.startEpoch Steps.Witness.ctx).run Deployment.Witness.after) = true := by decide +kernel

theorem start_success : IdleCDOEpochVariant.startEpoch Steps.Witness.ctx Deployment.Witness.after = .success () started := by
  obtain ⟨v,h⟩ := Interest1Stop.Episode.runPost_success _ _ start_ok
  cases v
  exact h

theorem started_running : started.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by decide +kernel

theorem running_trace_nonvacuous : ∃ s t,
    Deployment.Witness.program Deployment.Witness.fresh = .success () Deployment.Witness.driverAfter ∧
    EpochEpisode s ∧ EpochTraceInv s ∧
    IdleCDOEpochVariant.startEpoch Steps.Witness.ctx s = .success () t ∧
    EpochPublicStep s t ∧ EpochEpisode t ∧ EpochTraceInv t ∧
    t.readSlot 0 = 1 ∧ strategyInitializedWord t = 1 ∧
    t.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 ∧
    t.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 := by
  have step : EpochPublicStep Deployment.Witness.after started := .start _ start_success
  have trace : EpochEpisode started := .call .fresh step
  have ht := trace.invariant
  exact ⟨Deployment.Witness.after,started,EpochInitializationScopeWitness.deployment_initialize_exclusions.1,
    .fresh,epoch_fresh_trace_inv.1,start_success,step,trace,ht.1,ht.2.1,ht.2.2,
    started_running,trace.excludes_running_zero_end started_running⟩

end EpochFreshRunningWitness
theorem StopZeroEndCE.excluded_EpochEpisode : ¬ EpochEpisode StopZeroEndCE.before :=
  fun trace => StopZeroEndCE.excluded_RunningEndDate trace.invariant.1.running

end ParetoCreditVault.Audit.Verity.Source.Invariant
