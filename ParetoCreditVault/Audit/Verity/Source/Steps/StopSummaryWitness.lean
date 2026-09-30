import ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem stopState_pullReady : StopNormalCashPullReady stopCtx stopState stratAddr tokAddr := by
  intro e c r
  exact ⟨_, rfl⟩

theorem stopState_summary : Jrnl (stopNormalCashState stopState stratAddr tokAddr 0) runFinishState := by
  apply stopEpoch_normal_cash_success (aa := aaAddr)
  · exact pareto_refines cdoAddr stratAddr tokAddr
  · exact stopState_stopInv
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact stopState_pullReady
  · exact stopState_normal_run

end ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
