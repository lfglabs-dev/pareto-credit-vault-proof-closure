import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossBeforeValues
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo



theorem finish_thisAddress (s : ContractState) (strat : Address) (apr net deposit : Uint256) :
    (stopFinishWithDepositState s strat apr net deposit).thisAddress = s.thisAddress := by
  unfold stopFinishWithDepositState
  simp only [stopCashFlagsState]
  split <;> rfl

theorem lossCashBefore_thisAddress {strat tok aa : Address} {s : ContractState}
    (apr pending pendingFees gross : Uint256) (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    (lossCashBeforeFinalState s strat tok apr pending pendingFees gross).thisAddress = s.thisAddress := by
  unfold lossCashBeforeFinalState
  rw [stopCashFinishState_eq, finish_thisAddress]
  exact (keep_lossCashSettlement pending pendingFees gross hI hUT).this_eq

theorem lossMintBefore_thisAddress {strat tok aa : Address} {s : ContractState}
    (apr pending pendingFees gross : Uint256) (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    (lossMintBeforeFinalState s strat tok aa apr pending pendingFees gross).thisAddress = s.thisAddress := by
  have hk := keep_stopLossMintFunding pending pendingFees gross hI hUT
  unfold lossMintBeforeFinalState stopMintAccountingFinishState
  rw [finish_thisAddress, (keep_stopMintAccounting _ strat tok aa (by rw [hk.this_eq]; exact hI.this_ne_aa)).this_eq,
    hk.this_eq]
def LossCashEndValues (s : ContractState) (strat tok : Address) (apr pending pendingFees gross loss epoch : Uint256)
    (t : ContractState) : Prop :=
  let funded := stopLossCashFundingState s strat pending pendingFees gross
  let feePaid := stopCashFees funded strat tok gross pendingFees
  let net := stopCashNetValue gross pendingFees feePaid
  let settled := lossCashSettlementState s strat tok pending pendingFees gross
  let before := lossCashBeforeFinalState s strat tok apr pending pendingFees gross
  let burned := (stopLossBurnState before strat loss).writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1
  t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot = net ∧
  t.readSlot IdleCDOEpochVariant.unclaimedFees.slot = (if loss != 0 then uaUnclaimedFees burned strat tok else EVM.Uint256.sub (uaUnclaimedFees funded strat tok) feePaid) ∧
  t.readSlot IdleCDOEpochVariant.lastNAVAA.slot = (if loss != 0 then uaNewNavAA burned strat tok else uaNewNavAA funded strat tok) ∧
  t.readSlot IdleCDOEpochVariant.lastNAVBB.slot = (if loss != 0 then uaNewNavBB burned strat tok else uaNewNavBB funded strat tok) ∧
  t.readSlot IdleCDOEpochVariant.priceAA.slot = (if loss != 0 then (if uaShutdown burned strat tok && uaNav burned strat tok == 0 then 0 else (uaAA burned strat tok).1) else (if uaShutdown funded strat tok && uaNav funded strat tok == 0 then 0 else (uaAA funded strat tok).1)) ∧
  t.readSlot IdleCDOEpochVariant.priceBB.slot = (if loss != 0 then (uaBB burned strat tok).1 else (uaBB funded strat tok).1) ∧
  t.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot = 0 ∧
  t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot = 0 ∧
  strategySlot t strat IdleCreditVault.pendingWithdraws.slot = lossPendingValue s strat pending ∧
  strategySlot t strat IdleCreditVault.unscaledApr.slot = apr ∧
  strategySlot t strat IdleCreditVault.lastApr.slot = stopScaledAprValue apr
    (settled.readSlot IdleCDOEpochVariant.epochDuration.slot) (settled.readSlot IdleCDOEpochVariant.bufferPeriod.slot) ∧
  strategySlot t strat IdleCreditVault.apr0TotalPrincipal.slot = strategySlot s strat IdleCreditVault.apr0TotalPrincipal.slot ∧
  strategyRate t strat epoch = strategyRate s strat epoch

theorem lossCashTail_values {strat tok aa : Address} {s : ContractState}
    (apr pending pendingFees gross loss epoch : Uint256) (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    LossCashEndValues s strat tok apr pending pendingFees gross loss epoch (stopLossCashTailState s strat tok apr pending pendingFees gross loss) := by
  let before := lossCashBeforeFinalState s strat tok apr pending pendingFees gross
  have hn : before.thisAddress ≠ strat := by
    rw [lossCashBefore_thisAddress apr pending pendingFees gross hI hUT]
    exact hI.base.this_ne_strat
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := lossCashBefore_cdo_values apr pending pendingFees gross hI hUT
  obtain ⟨w0, w1, w2, w3, w4⟩ := lossCashBefore_strategy_values apr pending pendingFees gross epoch hI hUT
  unfold LossCashEndValues
  dsimp only
  change _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    rw [lossFinal_readSlot _ _ _ _ hn _ (by unfold AccW; decide)]
    exact v0
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    unfold stopLossFinalState
    split
    · exact stopForceState_unclaimedFees _ _ _
    · exact v1
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    unfold stopLossFinalState
    split
    · exact stopForceState_navAA _ _ _
    · exact v2
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    unfold stopLossFinalState
    split
    · exact stopForceState_navBB _ _ _
    · exact v3
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    unfold stopLossFinalState
    split
    · exact stopForceState_priceAA _ _ _
    · exact v4
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    unfold stopLossFinalState
    split
    · exact stopForceState_priceBB _ _ _
    · exact v5
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    rw [lossFinal_readSlot _ _ _ _ hn _ (by unfold AccW; decide)]
    exact v6
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    rw [lossFinal_readSlot _ _ _ _ hn _ (by unfold AccW; decide)]
    exact v7
  · change strategySlot (stopLossFinalState before strat tok loss) strat _ = _
    rw [lossFinal_strategySlot _ _ _ _ _ (by decide)]
    exact w0
  · change strategySlot (stopLossFinalState before strat tok loss) strat _ = _
    rw [lossFinal_strategySlot _ _ _ _ _ (by decide)]
    exact w1
  · change strategySlot (stopLossFinalState before strat tok loss) strat _ = _
    rw [lossFinal_strategySlot _ _ _ _ _ (by decide)]
    exact w2
  · change strategySlot (stopLossFinalState before strat tok loss) strat _ = _
    rw [lossFinal_strategySlot _ _ _ _ _ (by decide)]
    exact w3
  · change strategyRate (stopLossFinalState before strat tok loss) strat epoch = _
    rw [lossFinal_strategyRate]
    exact w4

theorem lossCashEndValues_jrnl {s X t : ContractState} {strat tok : Address}
    {apr pending pendingFees gross loss epoch : Uint256}
    (hv : LossCashEndValues s strat tok apr pending pendingFees gross loss epoch X) (hj : Jrnl X t) : LossCashEndValues s strat tok apr pending pendingFees gross loss epoch t := by
  have sw (k : StorageKey) : t.storageWords k = X.storageWords k := by rw [hj]
  unfold LossCashEndValues at hv ⊢
  dsimp only at hv ⊢
  exact ⟨(stopJrnl_readSlot hj _).trans hv.1,
    (stopJrnl_readSlot hj _).trans hv.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.2.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.2.2.2.2.1,
    (sw _).trans hv.2.2.2.2.2.2.2.2.1,
    (sw _).trans hv.2.2.2.2.2.2.2.2.2.1,
    (sw _).trans hv.2.2.2.2.2.2.2.2.2.2.1,
    (sw _).trans hv.2.2.2.2.2.2.2.2.2.2.2.1,
    (sw _).trans hv.2.2.2.2.2.2.2.2.2.2.2.2⟩
def LossMintEndValues (s : ContractState) (strat tok aa : Address) (apr pending pendingFees gross loss epoch : Uint256)
    (t : ContractState) : Prop :=
  let funded := stopLossMintFundingState s strat pending pendingFees gross
  let fees := uaUnclaimedFees funded strat tok
  let received := stopFeeReceiverValue (updateAccountingState sdEpoch funded strat tok) fees
  let settled := stopMintAccountingState funded strat tok aa
  let before := lossMintBeforeFinalState s strat tok aa apr pending pendingFees gross
  let burned := (stopLossBurnState before strat loss).writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1
  t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot = stopMintNetValue gross fees ∧
  t.readSlot IdleCDOEpochVariant.unclaimedFees.slot = (if loss != 0 then uaUnclaimedFees burned strat tok else 0) ∧
  t.readSlot IdleCDOEpochVariant.lastNAVAA.slot = (if loss != 0 then uaNewNavAA burned strat tok else (if fees != 0 then EVM.Uint256.add
      (if received != 0 then EVM.Uint256.add (uaNewNavAA funded strat tok) received else uaNewNavAA funded strat tok)
      (EVM.Uint256.sub fees received) else uaNewNavAA funded strat tok)) ∧
  t.readSlot IdleCDOEpochVariant.lastNAVBB.slot = (if loss != 0 then uaNewNavBB burned strat tok else uaNewNavBB funded strat tok) ∧
  t.readSlot IdleCDOEpochVariant.priceAA.slot = (if loss != 0 then (if uaShutdown burned strat tok && uaNav burned strat tok == 0 then 0 else (uaAA burned strat tok).1) else (if uaShutdown funded strat tok && uaNav funded strat tok == 0 then 0 else (uaAA funded strat tok).1)) ∧
  t.readSlot IdleCDOEpochVariant.priceBB.slot = (if loss != 0 then (uaBB burned strat tok).1 else (uaBB funded strat tok).1) ∧
  t.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot = 0 ∧
  strategySlot t strat IdleCreditVault.pendingWithdraws.slot = lossPendingValue s strat pending ∧
  strategySlot t strat IdleCreditVault.unscaledApr.slot = apr ∧
  strategySlot t strat IdleCreditVault.lastApr.slot = stopScaledAprValue apr
    (settled.readSlot IdleCDOEpochVariant.epochDuration.slot) (settled.readSlot IdleCDOEpochVariant.bufferPeriod.slot) ∧
  strategySlot t strat IdleCreditVault.apr0TotalPrincipal.slot = strategySlot s strat IdleCreditVault.apr0TotalPrincipal.slot ∧
  strategyRate t strat epoch = strategyRate s strat epoch

theorem lossMintTail_values {strat tok aa : Address} {s : ContractState}
    (apr pending pendingFees gross loss epoch : Uint256) (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    LossMintEndValues s strat tok aa apr pending pendingFees gross loss epoch (stopLossMintTailState s strat tok aa apr pending pendingFees gross loss) := by
  let before := lossMintBeforeFinalState s strat tok aa apr pending pendingFees gross
  have hn : before.thisAddress ≠ strat := by
    rw [lossMintBefore_thisAddress apr pending pendingFees gross hI hUT]
    exact hI.base.this_ne_strat
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, w0, w1, w2, w3, w4⟩ := lossMintBefore_values apr pending pendingFees gross epoch hI hUT
  unfold LossMintEndValues
  dsimp only
  change _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    rw [lossFinal_readSlot _ _ _ _ hn _ (by unfold AccW; decide)]
    exact v0
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    unfold stopLossFinalState
    split
    · exact stopForceState_unclaimedFees _ _ _
    · exact v1
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    unfold stopLossFinalState
    split
    · exact stopForceState_navAA _ _ _
    · exact v2
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    unfold stopLossFinalState
    split
    · exact stopForceState_navBB _ _ _
    · exact v3
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    unfold stopLossFinalState
    split
    · exact stopForceState_priceAA _ _ _
    · exact v4
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    unfold stopLossFinalState
    split
    · exact stopForceState_priceBB _ _ _
    · exact v5
  · change (stopLossFinalState before strat tok loss).readSlot _ = _
    rw [lossFinal_readSlot _ _ _ _ hn _ (by unfold AccW; decide)]
    exact v6
  · change strategySlot (stopLossFinalState before strat tok loss) strat _ = _
    rw [lossFinal_strategySlot _ _ _ _ _ (by decide)]
    exact w0
  · change strategySlot (stopLossFinalState before strat tok loss) strat _ = _
    rw [lossFinal_strategySlot _ _ _ _ _ (by decide)]
    exact w1
  · change strategySlot (stopLossFinalState before strat tok loss) strat _ = _
    rw [lossFinal_strategySlot _ _ _ _ _ (by decide)]
    exact w2
  · change strategySlot (stopLossFinalState before strat tok loss) strat _ = _
    rw [lossFinal_strategySlot _ _ _ _ _ (by decide)]
    exact w3
  · change strategyRate (stopLossFinalState before strat tok loss) strat epoch = _
    rw [lossFinal_strategyRate]
    exact w4

theorem lossMintEndValues_jrnl {s X t : ContractState} {strat tok aa : Address}
    {apr pending pendingFees gross loss epoch : Uint256}
    (hv : LossMintEndValues s strat tok aa apr pending pendingFees gross loss epoch X) (hj : Jrnl X t) : LossMintEndValues s strat tok aa apr pending pendingFees gross loss epoch t := by
  have sw (k : StorageKey) : t.storageWords k = X.storageWords k := by rw [hj]
  unfold LossMintEndValues at hv ⊢
  dsimp only at hv ⊢
  exact ⟨(stopJrnl_readSlot hj _).trans hv.1,
    (stopJrnl_readSlot hj _).trans hv.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.2.2.2.1,
    (sw _).trans hv.2.2.2.2.2.2.2.1,
    (sw _).trans hv.2.2.2.2.2.2.2.2.1,
    (sw _).trans hv.2.2.2.2.2.2.2.2.2.1,
    (sw _).trans hv.2.2.2.2.2.2.2.2.2.2.1,
    (sw _).trans hv.2.2.2.2.2.2.2.2.2.2.2⟩
end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
