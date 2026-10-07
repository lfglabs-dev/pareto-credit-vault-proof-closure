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

def after := resultState (IdleCDOEpochVariant.stopEpochWithDuration ctx 0 100 1 20) before

theorem public_run : IdleCDOEpochVariant.stopEpochWithDuration ctx 0 100 1 20 before = .success () after := by
  have hok : Steps.Witness.okB
      ((IdleCDOEpochVariant.stopEpochWithDuration ctx 0 100 1 20).run before) = true := by decide +kernel
  obtain ⟨v, t, hv⟩ := Steps.Witness.ok_of_okB hok
  cases v
  have hr := run_success_iff.mp hv
  have ht : after = t := by simp [after, resultState, hr]
  simpa only [ht] using hr

theorem joint_nonvacuity : ∃ s t,
    InvFacts s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    (100 : Uint256) > 1 ∧ (20 : Uint256) ≠ 0 ∧ 0 < G2Loss.normalQ s ∧
    IdleCDOEpochVariant.stopEpochWithDuration ctx 0 100 1 20 s = .success () t ∧
    Loss1Full.PrefixAllocation (stopOverridePrefixState s (strategyOf s) (tokenOf s) 100)
      (strategyOf s) (tokenOf s) 20 := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) :=
    pareto_refines cdoAddr stratAddr tokAddr
  have hp : before.storageWords (.contractSlot (strategyOf before).toNat
    IdleCreditVault.apr0TotalPrincipal.slot) = 0 := rfl
  have hl : (20 : Uint256) ≠ 0 := by decide +kernel
  have hi : (100 : Uint256) > 1 := by decide +kernel
  have hq : G2Loss.normalQ before = 20 := G2Loss.Witness.normal_bucket
  have ha := G2LossOverride.stopEpochWithDuration_allocation before G2Loss.Witness.facts
    (ctx := ctx) (apr := 0) (interest := 100) (duration := 1) (loss := 20) (t := after)
    href hp hi hl public_run
  exact ⟨before, after, G2Loss.Witness.facts, href, hp, hi, hl, by rw [hq]; decide, public_run, ha⟩

end ParetoCreditVault.Audit.Verity.Source.G2LossOverride.Witness
