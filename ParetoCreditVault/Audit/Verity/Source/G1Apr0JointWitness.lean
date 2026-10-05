import ParetoCreditVault.Audit.Verity.Source.G1Apr0Nonvacuity
import ParetoCreditVault.Audit.Verity.Source.G1Apr0StopSettlement

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0JointWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Steps.StopWitness
open Invariant InvInterface G1Apr0 Apr0Full Steps Cdo Strategy

/-- Operational support fixture based on the generated positive request.
Borrower funding and running/pause fields are patched explicitly. This is
not a deployment reachability or full InvFacts witness. -/
abbrev borrower := wordToAddress (G1Apr0Nonvacuity.requested.storageWords (.scoped 3 (.addr 207)))
def funded := Links.writeKey
  (Links.writeKey G1Apr0Nonvacuity.requested (.scoped 4 (.map 0 borrower)) 2000000)
  (.scoped 4 (.map2 1 borrower G1Apr0Nonvacuity.requested.thisAddress)) 2000000

def beforeStop : ContractState :=
  let q := (funded.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 1).writeSlot IdleCDOEpochVariant._paused.slot 1
  { q with blockTimestamp := 100, sender := (match IdleCDOEpochVariant.owner funded with | .success a _ => a | .revert _ _ => 0) }
abbrev ctx := G1Apr0Nonvacuity.ctx
def finished := runStagePost (IdleCDOEpochVariant.stopEpoch ctx 0 100) beforeStop
def beforeSettle := strategyView finished
def settled := runStagePost (IdleCreditVault._settleApr0 (8 : Address)) beforeSettle

/-- Actual successful generated public stop and immediate helper settlement,
with positive original principal and exact credited principal. This operational
witness does not assert the full InvFacts or freshness hypotheses. -/
theorem operational_episode_nonvacuous :
    IdleCDOEpochVariant.stopEpoch ctx 0 100 beforeStop = .success () finished ∧
    finished.readSlot IdleCDOEpochVariant.defaulted.slot = 0 ∧
    (strategyView beforeStop).readSlot 218 = 1000000 ∧
    principal (strategyView beforeStop) 8 = 1000000 ∧
    requestEpoch (strategyView beforeStop) 8 = epoch (strategyView beforeStop) ∧
    IdleCreditVault._settleApr0 (8 : Address) beforeSettle = .success () settled ∧
    principal settled 8 = 0 ∧ requestEpoch settled 8 = 0 ∧
    (settledPrincipal settled 8).val - (settledPrincipal beforeSettle 8).val = 1000000 := by
  refine ⟨runStage_success (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    runStage_success (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end ParetoCreditVault.Audit.Verity.Source.G1Apr0JointWitness
