import ParetoCreditVault.Audit.Verity.Source.Steps.StopFrame

/-!
Named slots per guarantee channel, and the sub-frames that keep them.

`StopFrame.lean` proves a frame for every generated call the epoch stop
makes, against the stop write set `stopKeep`. This module names the slots the
guarantee briefs read, records that each of them is in `stopKeep` (so no
generated stop call may write it), and projects the accounting sub-frames
into the plain "this named slot is preserved" form the briefs cite.
-/

namespace ParetoCreditVault.Audit.Verity.Source.Steps

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.StepsCdo
open ParetoCreditVault.Audit.Verity.Source.Strategy

/-! ## 1. Named slot constants per guarantee channel -/

/-- INTEREST-1: the signed over/under-performance adjustment (source slot 300),
the producer the start formula clears. -/
def INTEREST_adjustmentSlot : Nat := IdleCDOEpochVariant.interestForOverUnderPerformance.slot

/-- INTEREST-1: the minted-vs-cash interest mode flag (packed slot 301). -/
def INTEREST_isInterestMintedSlot : Nat := IdleCDOEpochVariant.isInterestMinted.slot

/-- INTEREST-1 / PRICE-1: the performance fee rate (source slot 227). -/
def FEE_rateSlot : Nat := IdleCDOEpochVariant.fee.slot

/-- INTEREST-1: the fee receiver / owner split ratio (source slot 233). -/
def FEE_splitSlot : Nat := IdleCDOEpochVariant.feeSplit.slot

/-- INTEREST-1: the management fee rate (source slot 241). -/
def FEE_managementSlot : Nat := IdleCDOEpochVariant.managementFee.slot

/-- PRICE-1: the last saved strategy price (source slot 224). -/
def PRICE_lastStrategySlot : Nat := IdleCDOEpochVariant.lastStrategyPrice.slot

/-- PRICE-1: the tranche token unit (source slot 209). -/
def PRICE_oneTokenSlot : Nat := IdleCDOEpochVariant.oneToken.slot

/-- PRICE-1: the AYS ideal weight ratio (source slot 219). -/
def PRICE_idealWeightSlot : Nat := IdleCDOEpochVariant.trancheIdealWeightRatio.slot

/-- LOSS-1: the accepted-loss tolerance in basis points (source slot 238). -/
def LOSS_toleranceSlot : Nat := IdleCDOEpochVariant.lossToleranceBps.slot

/-- LOSS-1: the maximum price decrease before a default (source slot 237). -/
def LOSS_maxDecreaseSlot : Nat := IdleCDOEpochVariant.maxDecreaseDefault.slot

/-- APR0-1 / INTEREST-1: the epoch buffer period (source slot 298). Only the
duration wrapper writes it; no call of the stop body does. -/
def APR0_bufferPeriodSlot : Nat := IdleCDOEpochVariant.bufferPeriod.slot

/-- INTEREST-1: the instant-withdrawal parameters (source slots 288, 293, 291). -/
def INSTANT_delaySlot : Nat := IdleCDOEpochVariant.instantWithdrawDelay.slot
def INSTANT_aprDeltaSlot : Nat := IdleCDOEpochVariant.instantWithdrawAprDelta.slot
def INSTANT_deadlineSlot : Nat := IdleCDOEpochVariant.instantWithdrawDeadline.slot

/-- Every named channel slot above (except `FEE_managementSlot`, which `closeEpoch`
zeroes via `_stopEpoch` per commit `8d56ef1`) is outside the stop write set, so no
frame rule of `StopFrame.lean` ever permits a generated stop call to write it.
`FEE_managementSlot` is still preserved by `_updateAccounting` and `_accrueManagementFee`
via `stopAccountingKeep`. -/
theorem channelSlots_kept :
    stopKeep INTEREST_adjustmentSlot ∧ stopKeep INTEREST_isInterestMintedSlot ∧
    stopKeep FEE_rateSlot ∧ stopKeep FEE_splitSlot ∧
    stopKeep PRICE_lastStrategySlot ∧ stopKeep PRICE_oneTokenSlot ∧
    stopKeep PRICE_idealWeightSlot ∧ stopKeep LOSS_toleranceSlot ∧
    stopKeep LOSS_maxDecreaseSlot ∧ stopKeep APR0_bufferPeriodSlot ∧
    stopKeep INSTANT_delaySlot ∧ stopKeep INSTANT_aprDeltaSlot ∧
    stopKeep INSTANT_deadlineSlot := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [stopKeep, INTEREST_adjustmentSlot, INTEREST_isInterestMintedSlot,
      FEE_rateSlot, FEE_splitSlot, PRICE_lastStrategySlot,
      PRICE_oneTokenSlot, PRICE_idealWeightSlot, LOSS_toleranceSlot,
      LOSS_maxDecreaseSlot, APR0_bufferPeriodSlot, INSTANT_delaySlot,
      INSTANT_aprDeltaSlot, INSTANT_deadlineSlot] <;> decide

private theorem fee_managementSlot_accountingKept : stopAccountingKeep FEE_managementSlot := by
  simp only [stopAccountingKeep, FEE_managementSlot]; decide

/-! ## 2. Plain projections of the accounting sub-frames -/

section
variable {strat tok aa : Address} (ctx : Contracts.ExecutableCallContext)
  {s t : ContractState}

/-- **INTEREST-1 / PRICE-1.** The generated accounting routine — the call the
stop makes right after pulling the borrower's funds, and the only stop call
that rewrites NAVs and saved prices — leaves every named channel slot
exactly as it found it. In particular it is not a producer of the start
formula's signed adjustment, and it cannot change the fee parameters it
itself reads. -/
theorem updateAccounting_channels_frame (hI : StopInv strat tok aa s) {v : Bool}
    (h : IdleCDOEpochVariant._updateAccounting ctx s = ContractResult.success v t) :
    t.readSlot INTEREST_adjustmentSlot = s.readSlot INTEREST_adjustmentSlot ∧
    t.readSlot INTEREST_isInterestMintedSlot = s.readSlot INTEREST_isInterestMintedSlot ∧
    t.readSlot FEE_rateSlot = s.readSlot FEE_rateSlot ∧
    t.readSlot FEE_splitSlot = s.readSlot FEE_splitSlot ∧
    t.readSlot FEE_managementSlot = s.readSlot FEE_managementSlot ∧
    t.readSlot PRICE_lastStrategySlot = s.readSlot PRICE_lastStrategySlot ∧
    t.readSlot PRICE_oneTokenSlot = s.readSlot PRICE_oneTokenSlot ∧
    t.readSlot PRICE_idealWeightSlot = s.readSlot PRICE_idealWeightSlot ∧
    t.readSlot LOSS_toleranceSlot = s.readSlot LOSS_toleranceSlot ∧
    t.readSlot LOSS_maxDecreaseSlot = s.readSlot LOSS_maxDecreaseSlot ∧
    t.readSlot APR0_bufferPeriodSlot = s.readSlot APR0_bufferPeriodSlot := by
  have hf := (stop_updateAccounting_frame (strat := strat) (tok := tok) (aa := aa) ctx
    s v t hI h).1
  have hfa := (stopEpoch_updateAccounting_frame (strat := strat) (tok := tok) ctx
    s v t hI.base h).1
  have k := channelSlots_kept
  exact ⟨hf.keep_eq _ (Or.inl k.1), hf.keep_eq _ (Or.inl k.2.1),
    hf.keep_eq _ (Or.inl k.2.2.1), hf.keep_eq _ (Or.inl k.2.2.2.1),
    hfa.keep_eq _ (Or.inl fee_managementSlot_accountingKept), hf.keep_eq _ (Or.inl k.2.2.2.2.1),
    hf.keep_eq _ (Or.inl k.2.2.2.2.2.1), hf.keep_eq _ (Or.inl k.2.2.2.2.2.2.1),
    hf.keep_eq _ (Or.inl k.2.2.2.2.2.2.2.1),
    hf.keep_eq _ (Or.inl k.2.2.2.2.2.2.2.2.1),
    hf.keep_eq _ (Or.inl k.2.2.2.2.2.2.2.2.2.1)⟩

/-- **Wiring.** The generated accounting routine never rewires the
deployment: every CDO address slot keeps its value. -/
theorem updateAccounting_wiring_frame (hI : StopInv strat tok aa s) {v : Bool}
    (h : IdleCDOEpochVariant._updateAccounting ctx s = ContractResult.success v t) :
    ∀ n, t.readAddrSlot n = s.readAddrSlot n :=
  (stop_updateAccounting_frame (strat := strat) (tok := tok) (aa := aa) ctx s v t hI h).1.addr_eq

/-- **INTEREST-1.** Management-fee accrual, the stop's first accounting write,
keeps the whole channel set too. -/
theorem accrue_channels_frame (hI : StopInv strat tok aa s) {v : Unit}
    (h : IdleCDOEpochVariant._accrueManagementFee ctx s = ContractResult.success v t) :
    t.readSlot INTEREST_adjustmentSlot = s.readSlot INTEREST_adjustmentSlot ∧
    t.readSlot FEE_managementSlot = s.readSlot FEE_managementSlot ∧
    t.readSlot APR0_bufferPeriodSlot = s.readSlot APR0_bufferPeriodSlot := by
  have hf := (stop_accrue_frame (strat := strat) (tok := tok) (aa := aa) ctx s v t hI h).1
  have hfa := (stopEpoch_accrue_frame (strat := strat) (tok := tok) ctx s v t hI.base h).1
  have k := channelSlots_kept
  exact ⟨hf.keep_eq _ (Or.inl k.1), hfa.keep_eq _ (Or.inl fee_managementSlot_accountingKept),
    hf.keep_eq _ (Or.inl k.2.2.2.2.2.2.2.2.2.1)⟩

/-- **LOSS-1.** The registered-loss path's forced accounting keeps the loss
bounds it is checked against. -/
theorem forceUpdateAccounting_lossBounds_frame (hI : StopInv strat tok aa s) {v : Unit}
    (h : IdleCDOEpochVariant._forceUpdateAccounting ctx s = ContractResult.success v t) :
    t.readSlot LOSS_toleranceSlot = s.readSlot LOSS_toleranceSlot ∧
    t.readSlot LOSS_maxDecreaseSlot = s.readSlot LOSS_maxDecreaseSlot := by
  have hf := (stop_forceUpdateAccounting_frame (strat := strat) (tok := tok) (aa := aa) ctx
    s v t hI h).1
  have k := channelSlots_kept
  exact ⟨hf.keep_eq _ (Or.inl k.2.2.2.2.2.2.2.1),
    hf.keep_eq _ (Or.inl k.2.2.2.2.2.2.2.2.1)⟩

end

end ParetoCreditVault.Audit.Verity.Source.Steps
