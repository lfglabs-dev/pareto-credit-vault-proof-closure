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
def preparation := runStagePost (stopInterest0Preparation ctx stratAddr 20) entry
def accrual := runStagePost (interest0Accrual ctx stratAddr 20 10 10) preparation
def pulled := runStagePost (stopNormalPull ctx 10 17) accrual
def funding := runStagePost (stopCashFunding ctx stratAddr 17 10 10) pulled
def accounting := runStagePost (stopCashAccounting ctx 10 10) funding
def netted := runStagePost (stopCashNet 10 10 0) accounting
def finish := runStagePost (stopCashFinish ctx 7 stratAddr 10 0 10 0) netted
def finished := runStagePost (stopLossFinal ctx stratAddr 17) finish

theorem entry_check : runStageCheck (stopNormalEntry) stratAddr before = true := by decide +kernel

theorem preparation_check : runStageCheck (stopInterest0Preparation ctx stratAddr 20) (⟨0, 10, 10, 20, false⟩ : StopPreparationPacket) entry = true := by decide +kernel

theorem accrual_check : runStageCheck (interest0Accrual ctx stratAddr 20 10 10) (17, 17) preparation = true := by decide +kernel

theorem pulled_check : runStageCheck (stopNormalPull ctx 10 17) () accrual = true := by decide +kernel

theorem funding_check : runStageCheck (stopCashFunding ctx stratAddr 17 10 10) () pulled = true := by decide +kernel

theorem accounting_check : runStageCheck (stopCashAccounting ctx 10 10) 0 funding = true := by decide +kernel

theorem netted_check : runStageCheck (stopCashNet 10 10 0) (10, 0) accounting = true := by decide +kernel

theorem finish_check : runStageCheck (stopCashFinish ctx 7 stratAddr 10 0 10 0) () netted = true := by decide +kernel

theorem finished_check : runStageCheck (stopLossFinal ctx stratAddr 17) () finish = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem run : IdleCDOEpochVariant._stopEpoch ctx 7 0 20 before = .success () finished := by
  rw [stopEpoch_segments, stopS0_interest0_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_interest0_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 10, 10, 20, false⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_interest0_factor]
  apply bindM_success.mpr
  refine ⟨(17, 17), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_interest0_of_pull accrual_pb0 (runStage_success pulled_check)
  rw [stopS5_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨(), funding, runStage_success funding_check, ?_⟩
  rw [stopS6_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨0, accounting, runStage_success accounting_check, ?_⟩
  rw [stopS7_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨(10, 0), netted, runStage_success netted_check, ?_⟩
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
        (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
        (strategyOf s) (tokenOf s) 20).1.val)
      (stopLossPreviewValue (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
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

/-! ## Single-tranche fixed-rate settled-interest-before-loss witness (`4b5b4a5`)

`fixedBefore` extends `before` with `strategy.unscaledApr = 5 ≠ 0` while keeping
`isProgrammableBorrower = 0`, `isAYSActive = 0`, `isBBDepositEnabled = 0`, and
`BBTranche.totalSupply = 0`. Thus `_isSingleTrancheFixedRate` holds, quoted
`expectedEpochInterest = 100 > 10 = pendingWithdrawFees` is settled BEFORE
allocating `loss = 20`, `_lossActiveBasis` computes `100 + (90 - 9) = 181`, and
`previewLossAdjustedWithdrawFunds` splits `loss = 20` as `pendingLoss = floor(20 * 20 / 201) = 1`,
`pendingToFund = 19`, `activeLoss = 19` (rather than the waived-interest `(17, 17)`). -/

def fixedPublicAfter :=
  resultState (IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20) fixedBefore

theorem fixed_public_run :
    IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20 fixedBefore =
      .success () fixedPublicAfter := by
  have hok : Steps.Witness.okB
      ((IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20).run fixedBefore) = true := by
    decide +kernel
  obtain ⟨v, t, hv⟩ := Steps.Witness.ok_of_okB hok
  cases v
  have hr := run_success_iff.mp hv
  have ht : fixedPublicAfter = t := by simp [fixedPublicAfter, resultState, hr]
  simpa only [ht] using hr

theorem fixed_regime_values :
    isSingleTrancheFixedRateValue fixedBefore stratAddr = true ∧
    fixedBefore.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot = 100 ∧
    fixedBefore.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot = 10 ∧
    Loss1Full.activeBasis fixedBefore stratAddr tokAddr = 181 ∧
    stopLossPreviewValue (stopLossCashPrefixState fixedBefore stratAddr tokAddr)
      stratAddr tokAddr 20 = (19, 19) := by
  decide +kernel

theorem single_tranche_fixed_rate_settled_interest_before_loss_witness : ∃ s t,
    InvFacts s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    isSingleTrancheFixedRateValue s (strategyOf s) = true ∧
    s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot >
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot ∧
    s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    (20 : Uint256) ≠ 0 ∧ 0 < normalQ s ∧
    IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20 s = .success () t ∧
    Loss1Full.activeBasis s (strategyOf s) (tokenOf s) = 181 ∧
    stopLossPreviewValue (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
      (strategyOf s) (tokenOf s) 20 = (19, 19) ∧
    Spec.ExplicitLossAllocation 20 (normalQ s)
      (Loss1Full.activeBasis s (strategyOf s) (tokenOf s)).val
      (normalQ s - (stopLossPreviewValue
        (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
        (strategyOf s) (tokenOf s) 20).1.val)
      (stopLossPreviewValue (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
        (strategyOf s) (tokenOf s) 20).2.val := by
  have href : RefinesPareto ctx fixedBefore.thisAddress (strategyOf fixedBefore) (tokenOf fixedBefore) :=
    pareto_refines cdoAddr stratAddr tokAddr
  have hp : fixedBefore.storageWords (.contractSlot (strategyOf fixedBefore).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) = 0 := by decide +kernel
  have hl : (20 : Uint256) ≠ 0 := by decide +kernel
  have hq : normalQ fixedBefore = 20 := by
    unfold normalQ
    have he : fixedBefore.storageWords (.contractSlot (strategyOf fixedBefore).toNat
        IdleCreditVault.epochNumber.slot) = 0 := by decide +kernel
    rw [he]
    exact fixed_normal_bucket
  have ha := G2Loss.stopEpochWithDuration_allocation fixedBefore fixed_facts
    (ctx := ctx) (apr := 7) (duration := 1) (loss := 20) (t := fixedPublicAfter)
    href hp hl fixed_public_run
  refine ⟨fixedBefore, fixedPublicAfter, fixed_facts, href,
    fixed_regime_values.1, by decide +kernel, hp, hl, by rw [hq]; decide,
    fixed_public_run, fixed_regime_values.2.2.2.1, fixed_regime_values.2.2.2.2, ?_⟩
  simpa only [val20] using ha

end ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness
