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

/-- Under `440fe500bf`, fixed interest override (`100 > 1`) combined with
registered loss (`20 ≠ 0`) is rejected by `_checkNotAllowed` in `_stopEpoch`. -/
theorem override_run : ∀ t,
    IdleCDOEpochVariant.stopEpochWithDuration ctx 0 100 1 20 before ≠ .success () t := by
  intro t
  exact G2LossOverride.stopEpochWithDuration_override_loss_reverts before facts
    (pareto_refines cdoAddr stratAddr tokAddr) (by decide +kernel) (by decide +kernel)

/-- The real APR0 receipt and its share backing, not a free scalar Q. -/
theorem receipt_backed :
    before.storageWords (.scoped stratAddr.toNat (.mapChain 219 [user.toNat] 0)) = 20 ∧
    before.storageWords (.scoped stratAddr.toNat (.map 101 user)) = 20 := by decide +kernel

/-- Under `440fe500bf`, `_beforeStopEpoch` with registered loss (`loss ≠ 0`) sets
`expectedEpochInterest = pendingWithdrawFees` before `_strategyPrepareStopEpochWithApr0`,
so APR0 net interest is 0 and post-preparation Q equals the entry principal 20. -/
theorem actual_pending_values :
    (before.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.pendingWithdraws.slot)).val = 20 ∧
    (G2LossAPR0.stopLossApr0PreparedValues before stratAddr tokAddr).1.val = 0 ∧
    ((G2LossAPR0.stopLossApr0PrefixState before stratAddr tokAddr).storageWords
      (.contractSlot stratAddr.toNat IdleCreditVault.pendingWithdraws.slot)).val = 20 := by decide +kernel

/-- All APR0 public-allocation hypotheses jointly, with positive loss and a
nonempty APR0 user receipt, on the generated public stop. -/
theorem apr0_joint_nonvacuity : ∃ s t,
    InvFacts s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 ∧
    (20 : Uint256) ≠ 0 ∧ 0 < openAPR0Sum s ∧
    IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20 s = .success () t ∧
    Loss1Full.PrefixAllocation (G2LossAPR0.stopLossApr0PrefixState s (strategyOf s) (tokenOf s))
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

/-- Nonzero APR0 and override together (`440fe500bf`): every premise holds jointly and
`stopEpochWithDuration ctx 0 100 1 20` reverts at the `_checkNotAllowed` guard. -/
theorem combined_joint_nonvacuity : ∃ s,
    InvFacts s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 ∧
    (100 : Uint256) > 1 ∧ (20 : Uint256) ≠ 0 ∧ 0 < openAPR0Sum s ∧
    (∀ t, IdleCDOEpochVariant.stopEpochWithDuration ctx 0 100 1 20 s ≠ .success () t) := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) :=
    pareto_refines cdoAddr stratAddr tokAddr
  have hp : before.storageWords (.contractSlot (strategyOf before).toNat
    IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by decide +kernel
  have hl : (20 : Uint256) ≠ 0 := by decide +kernel
  have hi : (100 : Uint256) > 1 := by decide +kernel
  exact ⟨before, facts, href, hp, hi, hl, by rw [apr0_sum]; decide, override_run⟩

end ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness
