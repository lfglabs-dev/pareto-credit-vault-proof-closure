import ParetoCreditVault.Audit.Verity.Source.G2LossFrames
import ParetoCreditVault.Audit.Verity.Source.G2LossWitness

namespace ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Invariant
open Cdo Strategy Steps StepsCdo
open Steps.StopWitness Steps.StopValuesSupport
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- A-M3b2-9 discharged on the same pre-state that satisfies every InvFacts field. -/
theorem pull_ready : StopLossCashPullReady ctx before stratAddr tokAddr 20 := by
  intro e c r
  exact ⟨_, rfl⟩

theorem active_remainder :
    (stopLossPreviewValue (stopNormalCashPrefixState before stratAddr tokAddr)
      stratAddr tokAddr 20).2 ≠ 0 := by decide +kernel

/-- All additional post-burn repricing and receipt-frame hypotheses jointly,
on the actual generated stop. -/
theorem frames_joint_nonvacuity : ∃ s t,
    InvFacts s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 ∧
    StopLossCashPullReady ctx s (strategyOf s) (tokenOf s) 20 ∧
    (stopLossPreviewValue (stopNormalCashPrefixState s (strategyOf s) (tokenOf s))
      (strategyOf s) (tokenOf s) 20).2 ≠ 0 ∧
    IdleCDOEpochVariant._stopEpoch ctx 7 0 20 s = .success () t ∧
    (∀ n keys offset, t.storageWords (.scoped (strategyOf s).toNat (.mapChain n keys offset)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain n keys offset))) ∧
    G2LossFrames.CashRepriced s t 7 20 ∧ LossPriceEpochs t := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) :=
    pareto_refines cdoAddr stratAddr tokAddr
  have hp : before.storageWords (.contractSlot (strategyOf before).toNat
    IdleCreditVault.apr0TotalPrincipal.slot) = 0 := rfl
  have hm : before.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 := rfl
  have hframe := G2LossFrames.cash_receipts_repricing before facts
    (ctx := ctx) (apr := 7) (loss := 20) (t := finished)
    href hp hm pull_ready active_remainder run
  exact ⟨before, finished, facts, href, hp, hm, pull_ready, active_remainder, run,
    hframe.1, hframe.2⟩

end ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness
