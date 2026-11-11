import ParetoCreditVault.Audit.Verity.Source.G2LossOverride
import ParetoCreditVault.Audit.Verity.Source.G2LossWitness

namespace ParetoCreditVault.Audit.Verity.Source.G2LossOverride.Witness
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Invariant
open Cdo Strategy Steps StepsCdo Deployment
open Steps.StopWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
abbrev before := G2Loss.Witness.before
abbrev ctx := G2Loss.Witness.ctx

theorem public_run : ∀ t,
    IdleCDOEpochVariant.stopEpochWithDuration ctx 0 100 1 20 before ≠ .success () t := by
  intro t
  exact G2LossOverride.stopEpochWithDuration_override_loss_reverts before G2Loss.Witness.facts
    (pareto_refines cdoAddr stratAddr tokAddr) (by decide +kernel) (by decide +kernel)

/-- Under `440fe500bf`, fixed interest override (`100 > 1`) with registered loss (`20 ≠ 0`)
is rejected by `_checkNotAllowed` in `_stopEpoch` (remediating `CE-INTEREST-2` on loss epochs). -/
theorem joint_nonvacuity : ∃ s,
    InvFacts s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    (100 : Uint256) > 1 ∧ (20 : Uint256) ≠ 0 ∧ 0 < G2Loss.normalQ s ∧
    (∀ t, IdleCDOEpochVariant.stopEpochWithDuration ctx 0 100 1 20 s ≠ .success () t) := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) :=
    pareto_refines cdoAddr stratAddr tokAddr
  have hp : before.storageWords (.contractSlot (strategyOf before).toNat
    IdleCreditVault.apr0TotalPrincipal.slot) = 0 := rfl
  have hl : (20 : Uint256) ≠ 0 := by decide +kernel
  have hi : (100 : Uint256) > 1 := by decide +kernel
  have hq : G2Loss.normalQ before = 20 := G2Loss.Witness.normal_bucket
  exact ⟨before, G2Loss.Witness.facts, href, hp, hi, hl, by rw [hq]; decide, public_run⟩

end ParetoCreditVault.Audit.Verity.Source.G2LossOverride.Witness
