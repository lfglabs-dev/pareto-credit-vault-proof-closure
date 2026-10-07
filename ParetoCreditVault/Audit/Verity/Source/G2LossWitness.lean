import ParetoCreditVault.Audit.Verity.Source.G2LossWitnessFacts

namespace ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness
open _root_.Verity
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open Cdo Strategy Steps
open Steps.StopWitness
open Steps.StopFundedWitness
open Steps.StopValuesSupport Deployment
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option linter.unusedSimpArgs false

def entry := runStagePost (stopNormalEntry) before
def preparation := runStagePost (stopNormalPreparation ctx stratAddr) entry
def accrual := runStagePost (interest0Accrual ctx stratAddr 20 100 10) preparation
def pulled := runStagePost (stopNormalPull ctx 100 19) accrual
def funding := runStagePost (stopCashFunding ctx stratAddr 19 10) pulled
def accounting := runStagePost (stopCashAccounting ctx 100 10) funding
def netted := runStagePost (stopCashNet 100 10 9) accounting
def finish := runStagePost (stopCashFinish ctx 7 stratAddr 100 0 19 81) netted
def finished := runStagePost (stopLossFinal ctx stratAddr 19) finish

theorem entry_check : runStageCheck (stopNormalEntry) stratAddr before = true := by decide +kernel

theorem preparation_check : runStageCheck (stopNormalPreparation ctx stratAddr) (⟨0, 100, 10, 20, false⟩ : StopPreparationPacket) entry = true := by decide +kernel

theorem accrual_check : runStageCheck (interest0Accrual ctx stratAddr 20 100 10) (19, 19) preparation = true := by decide +kernel

theorem pulled_check : runStageCheck (stopNormalPull ctx 100 19) () accrual = true := by decide +kernel

theorem funding_check : runStageCheck (stopCashFunding ctx stratAddr 19 10) () pulled = true := by decide +kernel

theorem accounting_check : runStageCheck (stopCashAccounting ctx 100 10) 9 funding = true := by decide +kernel

theorem netted_check : runStageCheck (stopCashNet 100 10 9) (19, 81) accounting = true := by decide +kernel

theorem finish_check : runStageCheck (stopCashFinish ctx 7 stratAddr 100 0 19 81) () netted = true := by decide +kernel

theorem finished_check : runStageCheck (stopLossFinal ctx stratAddr 19) () finish = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem run : IdleCDOEpochVariant._stopEpoch ctx 7 0 20 before = .success () finished := by
  rw [stopEpoch_segments, stopS0_interest0_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_interest0_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 100, 10, 20, false⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_interest0_factor]
  apply bindM_success.mpr
  refine ⟨(19, 19), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_interest0_of_pull accrual_pb0 (runStage_success pulled_check)
  rw [stopS5_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨(), funding, runStage_success funding_check, ?_⟩
  rw [stopS6_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨9, accounting, runStage_success accounting_check, ?_⟩
  rw [stopS7_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨(19, 81), netted, runStage_success netted_check, ?_⟩
  apply bindM_success.mpr
  exact ⟨(), finish, runStage_success finish_check, runStage_success finished_check⟩

/-- Actual generated public loss entry; duration parameters are valid. -/
def publicAfter := resultState (IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20) before

theorem public_run : IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20 before =
    .success () publicAfter := by
  have hok : Steps.Witness.okB
      ((IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20).run before) = true := by
    decide +kernel
  obtain ⟨v, t, hv⟩ := Steps.Witness.ok_of_okB hok
  cases v
  have hr := run_success_iff.mp hv
  have ht : publicAfter = t := by simp [publicAfter, resultState, hr]
  simpa only [ht] using hr

/-- Every premise of the main public theorem, including positive loss and
nonempty real receipts, is inhabited together. No predicate premise is
assumed, and no reachability assertion is made for this admitted state. -/
theorem joint_nonvacuity : ∃ s t,
    InvFacts s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    (20 : Uint256) ≠ 0 ∧ 0 < normalQ s ∧
    IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20 s = .success () t ∧
    Spec.ExplicitLossAllocation 20 (normalQ s)
      (Loss1Full.activeBasis s (strategyOf s) (tokenOf s)).val
      (normalQ s - (stopLossPreviewValue
        (stopNormalCashPrefixState s (strategyOf s) (tokenOf s))
        (strategyOf s) (tokenOf s) 20).1.val)
      (stopLossPreviewValue (stopNormalCashPrefixState s (strategyOf s) (tokenOf s))
        (strategyOf s) (tokenOf s) 20).2.val := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) :=
    pareto_refines cdoAddr stratAddr tokAddr
  have hp : before.storageWords (.contractSlot (strategyOf before).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) = 0 := by decide +kernel
  have hl : (20 : Uint256) ≠ 0 := by decide +kernel
  have hq : normalQ before = 20 := by
    unfold normalQ
    have he : before.storageWords (.contractSlot (strategyOf before).toNat IdleCreditVault.epochNumber.slot) = 0 := by decide +kernel
    rw [he]
    exact normal_bucket
  refine ⟨before, publicAfter, facts, href, hp, hl, by rw [hq]; decide, public_run, ?_⟩
  have ha := G2Loss.stopEpochWithDuration_allocation before facts
    (ctx := ctx) (apr := 7) (duration := 1) (loss := 20) (t := publicAfter)
    href hp hl public_run
  simpa only [val20] using ha

end ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness
