import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossFinalValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness
import ParetoCreditVault.Audit.Spec.Predicates

/-! M6 registered-loss composition. All bases below are the merged generated
step summary values, at the actual normal preparation prefix. -/
namespace ParetoCreditVault.Audit.Verity.Source.Loss1Full
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.StepsCdo

/-- Eligible active basis at the exact prefix passed to the loss preview. -/
def activeBasis (s : ContractState) (strat tok : Address) : Uint256 :=
  let pref := stopNormalCashPrefixState s strat tok
  lossActiveBasisValue (pref.enterHop pref.thisAddress strat) pref.thisAddress strat tok

/-- Pending basis at that same prefix, rather than an independent helper input. -/
def pendingBasis (s : ContractState) (strat tok : Address) : Uint256 :=
  let pref := stopNormalCashPrefixState s strat tok
  (pref.enterHop pref.thisAddress strat).readSlot IdleCreditVault.pendingWithdraws.slot

namespace Witness
open StopWitness StopFundedWitness StopRegisteredLossWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option Elab.async false

/-- Nonzero actual A, Q and L; floor rounding leaves one unit pending loss. -/
theorem bases : activeBasis state stratAddr tokAddr = 181 ∧
    pendingBasis state stratAddr tokAddr = 20 ∧
    stopLossPreviewValue (stopNormalCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20 = (19, 19) := by decide +kernel

/-- Independent specification instantiated with the actual summary bases and
actual preview output of a successful generated registered-loss stop. -/
theorem explicitAllocation :
    let preview := stopLossPreviewValue (stopNormalCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20
    Spec.ExplicitLossAllocation 20 (pendingBasis state stratAddr tokAddr).val
      (activeBasis state stratAddr tokAddr).val
      ((pendingBasis state stratAddr tokAddr).val - preview.1.val) preview.2.val := by
  dsimp only
  rw [bases.1, bases.2.1, bases.2.2]
  unfold Spec.ExplicitLossAllocation
  decide +kernel

/-- Every hypothesis of the cash composition is inhabited simultaneously by
this kernel-checked successful loss stop. No reachability assumption is added. -/
theorem composedHypotheses :
    RefinesPareto ctx state.thisAddress stratAddr tokAddr ∧
    StopInv stratAddr tokAddr aaAddr state ∧
    state.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    stratTok state stratAddr IdleCreditVault.idleCDO.slot = state.thisAddress ∧
    stratAddr ≠ stratTok state stratAddr IdleCreditVault.underlyingToken.slot ∧
    state.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    state.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 ∧
    StopLossCashPullReady ctx state stratAddr tokAddr 20 ∧
    IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () StopRegisteredLossWitness.finished ∧
    activeBasis state stratAddr tokAddr ≠ 0 ∧ pendingBasis state stratAddr tokAddr ≠ 0 := by
  refine ⟨pareto_refines cdoAddr stratAddr tokAddr, StopRegisteredLossWitness.stopInv,
    ?_, ?_, ?_, ?_, ?_, StopRegisteredLossWitness.pullReady,
    StopRegisteredLossWitness.run, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [bases.1]; decide +kernel
  · rw [bases.2.1]; decide +kernel

end Witness
end ParetoCreditVault.Audit.Verity.Source.Loss1Full
