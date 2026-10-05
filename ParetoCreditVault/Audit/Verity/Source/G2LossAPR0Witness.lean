import ParetoCreditVault.Audit.Verity.Source.G2LossAPR0WitnessFacts

namespace ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Invariant
open Cdo Strategy Steps StepsCdo Deployment
open Steps.StopWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

def publicAfter := resultState (IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20) before

def overrideAfter := resultState (IdleCDOEpochVariant.stopEpochWithDuration ctx 0 100 1 20) before

theorem public_run : IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20 before =
    .success () publicAfter := by
  have hok : Steps.Witness.okB
      ((IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20).run before) = true := by decide +kernel
  obtain ⟨v, t, hv⟩ := Steps.Witness.ok_of_okB hok
  cases v
  have hr := run_success_iff.mp hv
  have ht : publicAfter = t := by simp [publicAfter, resultState, hr]
  simpa only [ht] using hr

theorem override_run : IdleCDOEpochVariant.stopEpochWithDuration ctx 0 100 1 20 before =
    .success () overrideAfter := by
  have hok : Steps.Witness.okB
      ((IdleCDOEpochVariant.stopEpochWithDuration ctx 0 100 1 20).run before) = true := by decide +kernel
  obtain ⟨v, t, hv⟩ := Steps.Witness.ok_of_okB hok
  cases v
  have hr := run_success_iff.mp hv
  have ht : overrideAfter = t := by simp [overrideAfter, resultState, hr]
  simpa only [ht] using hr

/-- The real APR0 receipt and its share backing, not a free scalar Q. -/
theorem receipt_backed :
    before.storageWords (.scoped stratAddr.toNat (.mapChain 219 [user.toNat] 0)) = 20 ∧
    before.storageWords (.scoped stratAddr.toNat (.map 101 user)) = 20 := by decide +kernel

/-- APR0 net interest 14 enters the actual preview Q; principal is 20.
This refutes identifying post-preparation Q with the entry principal alone,
not the source allocation formula or a reachable-source vulnerability. -/
theorem actual_pending_values :
    (before.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.pendingWithdraws.slot)).val = 20 ∧
    (stopApr0PreparedValues before stratAddr tokAddr).1.val = 14 ∧
    ((stopApr0PrefixState before stratAddr tokAddr).storageWords
      (.contractSlot stratAddr.toNat IdleCreditVault.pendingWithdraws.slot)).val = 34 := by decide +kernel

/-- All APR0 public-allocation hypotheses jointly, with positive loss and a
nonempty APR0 user receipt, on the generated public stop. -/
theorem apr0_joint_nonvacuity : ∃ s t,
    InvFacts s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 ∧
    (20 : Uint256) ≠ 0 ∧ 0 < openAPR0Sum s ∧
    IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20 s = .success () t ∧
    Loss1Full.PrefixAllocation (stopApr0PrefixState s (strategyOf s) (tokenOf s))
      (strategyOf s) (tokenOf s) 20 := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) :=
    pareto_refines cdoAddr stratAddr tokAddr
  have hp : before.storageWords (.contractSlot (strategyOf before).toNat
    IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by decide +kernel
  have hl : (20 : Uint256) ≠ 0 := by decide +kernel
  have ha := G2LossAPR0.stopEpochWithDuration_allocation before facts
    (ctx := ctx) (apr := 7) (duration := 1) (loss := 20) (t := publicAfter)
    href hp hl public_run
  exact ⟨before, publicAfter, facts, href, hp, hl, by rw [apr0_sum]; decide,
    public_run, ha.2⟩

/-- Nonzero APR0 and override together: every premise and the actual public
success, rather than separate satisfiability examples. -/
theorem combined_joint_nonvacuity : ∃ s t,
    InvFacts s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 ∧
    (100 : Uint256) > 1 ∧ (20 : Uint256) ≠ 0 ∧ 0 < openAPR0Sum s ∧
    IdleCDOEpochVariant.stopEpochWithDuration ctx 0 100 1 20 s = .success () t ∧
    Loss1Full.PrefixAllocation (G2LossCombined.combinedPrefix s (strategyOf s) (tokenOf s) 100)
      (strategyOf s) (tokenOf s) 20 := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) :=
    pareto_refines cdoAddr stratAddr tokAddr
  have hp : before.storageWords (.contractSlot (strategyOf before).toNat
    IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by decide +kernel
  have hl : (20 : Uint256) ≠ 0 := by decide +kernel
  have hi : (100 : Uint256) > 1 := by decide +kernel
  have ha := G2LossCombined.stopEpochWithDuration_allocation before facts
    (ctx := ctx) (apr := 0) (interest := 100) (duration := 1) (loss := 20) (t := overrideAfter)
    href hp hi hl override_run
  exact ⟨before, overrideAfter, facts, href, hp, hi, hl, by rw [apr0_sum]; decide,
    override_run, ha⟩

end ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness
