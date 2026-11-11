import ParetoCreditVault.Audit.Verity.Source.InvariantStopRecoveryFrames
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
namespace LossStopStageWitness
open Steps.StopWitness Steps.StopFundedWitness
inductive Stage where
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7

def Stage.strict : Stage → Bool
  | .s6 | .s7 => false
  | _ => true

def Stage.body : Stage → Contract Unit
  | .s0 => stopS0 ctx 0 0 0
  | .s1 => stopS1 ctx 0 0 0 false stratAddr 0
  | .s2 => stopS2 ctx 0 0 false stratAddr 0 0 0 0 0 false 0 0 ⟨⟩
  | .s3 => stopS3 ctx 0 false stratAddr 0 0 0 0 false 0 0 0
  | .s4 => stopS4 ctx 0 false stratAddr 0 0 0 0 false 0 0 0 0 0
  | .s5 => stopS5 ctx 0 false stratAddr 0 0 0 0 false 0 0 0
  | .s6 => stopS6 ctx 0 false stratAddr 0 0 0 0 false 0
  | .s7 => stopS7 ctx 0 false stratAddr 0 0 0 0 false 0 0

theorem before_inv (strict : Bool) : (lossStopFrm cdoAddr stratAddr tokAddr aaAddr strict true).I LossStopFullWitness.before := by
  have hw := LossStopFullWitness.wiring
  refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel,?_,fun _ => by decide +kernel⟩
  · exact deployment_stopInv hw
  · have hp : ParkedLoss true stratAddr LossStopFullWitness.before := LossStopFullWitness.price
    cases strict
    · exact hp.relaxed
    · exact hp

theorem stages_nonvacuous (stage : Stage) : ∃ s t,
    RefinesPareto ctx cdoAddr stratAddr tokAddr ∧
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr stage.strict true).I s ∧
    (∃ q, (lossStopFrm cdoAddr stratAddr tokAddr aaAddr stage.strict true).I q ∧ stratAddr = q.readAddrSlot strategySlot) ∧
    stage.body s = .success () t ∧ ParkedLoss true stratAddr t := by
  have href : RefinesPareto ctx cdoAddr stratAddr tokAddr := pareto_refines _ _ _
  have hi := before_inv stage.strict
  have ha : ∃ q, (lossStopFrm cdoAddr stratAddr tokAddr aaAddr stage.strict true).I q ∧
      stratAddr = q.readAddrSlot strategySlot := ⟨LossStopFullWitness.before,hi,by decide +kernel⟩
  have hok : Steps.Witness.okB (stage.body.run LossStopFullWitness.before) = true := by
    cases stage <;> decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  cases v
  have h := run_success_iff.mp h
  refine ⟨LossStopFullWitness.before,t,href,hi,ha,h,?_⟩
  have hp : StopPost (lossStopFrm cdoAddr stratAddr tokAddr aaAddr stage.strict true)
      (ParkedLoss true stratAddr) stage.body := by
    cases stage
    · exact stopS0_loss_post ctx href 0 0 0
    · exact stopS1_loss_post ctx href 0 0 0 false stratAddr 0 ha
    · exact stopS2_loss_post ctx href 0 0 false stratAddr 0 0 0 0 0 false 0 0 ⟨⟩ ha
    · exact stopS3_loss_post ctx href 0 false stratAddr 0 0 0 0 false 0 0 0 ha
    · exact stopS4_loss_post ctx href 0 false stratAddr 0 0 0 0 false 0 0 0 0 ha
    · exact stopS5_loss_post ctx href 0 false stratAddr 0 0 0 0 false 0 0 ha
    · exact stopS6_loss_post ctx href 0 false stratAddr 0 0 0 0 false 0 ha
    · exact stopS7_loss_post ctx href 0 false stratAddr 0 0 0 0 false 0 0 ha
  exact hp _ () _ hi h
end LossStopStageWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
