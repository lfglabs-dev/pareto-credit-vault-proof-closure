import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossScopeValues
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo


def lossCashSettlementState (s : ContractState) (strat tok : Address) (pending pendingFees gross : Uint256) : ContractState :=
  stopCashAccountingState (stopLossCashFundingState s strat pending pendingFees gross) strat tok gross pendingFees

theorem keep_lossCashSettlement {strat tok aa : Address} {s : ContractState}
    (pending pendingFees gross : Uint256) (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    AddrKeep s (lossCashSettlementState s strat tok pending pendingFees gross) := by
  have hf := keep_stopLossCashFunding pending pendingFees gross hI hUT
  unfold lossCashSettlementState
  exact hf.trans (keep_stopCashAccounting _ strat tok gross pendingFees (by
    rw [hf.this_eq]
    have ha := hf.keys (.addr tokenAddrSlot) trivial
    change s.thisAddress.toNat ≠ (wordToAddress _).toNat
    rw [ha]
    change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
    rw [hI.base.tok_eq]
    exact natne hI.base.this_ne_tok))

def lossCashBeforeFinalState (s : ContractState) (strat tok : Address) (apr pending pendingFees gross : Uint256) : ContractState :=
  let settled := lossCashSettlementState s strat tok pending pendingFees gross
  let fees := stopCashFees (stopLossCashFundingState s strat pending pendingFees gross) strat tok gross pendingFees
  stopCashFinishState settled strat apr (stopCashNetValue gross pendingFees fees)

def lossMintBeforeFinalState (s : ContractState) (strat tok aa : Address) (apr pending pendingFees gross : Uint256) : ContractState :=
  stopMintAccountingFinishState (stopLossMintFundingState s strat pending pendingFees gross) strat tok aa apr gross
def LossCashBeforeValues (s : ContractState) (strat tok : Address) (apr pending pendingFees gross : Uint256)
    (t : ContractState) : Prop :=
  let funded := stopLossCashFundingState s strat pending pendingFees gross
  let feePaid := stopCashFees funded strat tok gross pendingFees
  let net := stopCashNetValue gross pendingFees feePaid
  t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot = net ∧
  t.readSlot IdleCDOEpochVariant.unclaimedFees.slot = EVM.Uint256.sub (uaUnclaimedFees funded strat tok) feePaid ∧
  t.readSlot IdleCDOEpochVariant.lastNAVAA.slot = uaNewNavAA funded strat tok ∧
  t.readSlot IdleCDOEpochVariant.lastNAVBB.slot = uaNewNavBB funded strat tok ∧
  t.readSlot IdleCDOEpochVariant.priceAA.slot = (if uaShutdown funded strat tok && uaNav funded strat tok == 0 then 0 else (uaAA funded strat tok).1) ∧
  t.readSlot IdleCDOEpochVariant.priceBB.slot = (uaBB funded strat tok).1 ∧
  t.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot = 0 ∧
  t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot = 0

theorem lossCashBefore_finish_other {strat tok aa : Address} {s : ContractState} (apr pending pendingFees gross : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (n : Nat) (hf : n ∉ stopCashFlagSlots)
    (hi : n ≠ IdleCDOEpochVariant.lastEpochInterest.slot) (ha : n ≠ IdleCDOEpochVariant.lastEpochApr.slot) :
    (lossCashBeforeFinalState s strat tok apr pending pendingFees gross).readSlot n =
      (stopCashAccountingState (stopLossCashFundingState s strat pending pendingFees gross) strat tok gross pendingFees).readSlot n := by
  unfold lossCashBeforeFinalState lossCashSettlementState
  rw [stopCashFinishState_eq]
  apply stopFinishWithDepositState_other _ _ _ _ _ ?_ n hf hi ha
  change (lossCashSettlementState s strat tok pending pendingFees gross).thisAddress ≠ strat
  rw [(keep_lossCashSettlement pending pendingFees gross hI hUT).this_eq]
  exact hI.base.this_ne_strat

theorem lossCashBefore_cdo_values {strat tok aa : Address} {s : ContractState} (apr pending pendingFees gross : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    LossCashBeforeValues s strat tok apr pending pendingFees gross (lossCashBeforeFinalState s strat tok apr pending pendingFees gross) := by
  have hk := keep_lossCashSettlement pending pendingFees gross hI hUT
  have hn : (lossCashSettlementState s strat tok pending pendingFees gross).thisAddress ≠ strat := by
    rw [hk.this_eq]; exact hI.base.this_ne_strat
  have hf := keep_stopLossCashFunding pending pendingFees gross hI hUT
  have hnt : (stopLossCashFundingState s strat pending pendingFees gross).thisAddress ≠
      (stopLossCashFundingState s strat pending pendingFees gross).readAddrSlot tokenAddrSlot := by
    rw [hf.this_eq]
    change s.thisAddress ≠ wordToAddress _
    rw [hf.keys (.addr tokenAddrSlot) trivial]
    change s.thisAddress ≠ s.readAddrSlot tokenSlot
    rw [hI.base.tok_eq]
    exact hI.base.this_ne_tok
  unfold LossCashBeforeValues
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lossCashBeforeFinalState
    rw [stopCashFinishState_eq]
    exact stopFinishWithDepositState_lastInterest _ _ _ _ _ hn
  · rw [lossCashBefore_finish_other apr pending pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_unclaimedFees _ _ _ _ _
  · rw [lossCashBefore_finish_other apr pending pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_navAA _ _ _ _ _ hnt
  · rw [lossCashBefore_finish_other apr pending pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_navBB _ _ _ _ _ hnt
  · rw [lossCashBefore_finish_other apr pending pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_priceAA _ _ _ _ _ hnt
  · rw [lossCashBefore_finish_other apr pending pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_priceBB _ _ _ _ _ hnt
  · unfold lossCashBeforeFinalState
    rw [stopCashFinishState_eq]
    exact stopFinishWithDepositState_pendingFees _ _ _ _ _
  · unfold lossCashBeforeFinalState
    rw [stopCashFinishState_eq]
    unfold stopFinishWithDepositState
    simp only [stopCashFlagsState]
    split <;> simp [ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
      IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees,
      IdleCDOEpochVariant.allowInstantWithdraw, IdleCDOEpochVariant.allowAAWithdrawRequest,
      IdleCDOEpochVariant.allowBBWithdrawRequest, IdleCDOEpochVariant._paused]
def LossCashStrategyBeforeValues (s : ContractState) (strat tok : Address) (apr pending pendingFees gross epoch : Uint256)
    (t : ContractState) : Prop :=
  let settled := lossCashSettlementState s strat tok pending pendingFees gross
  strategySlot t strat IdleCreditVault.pendingWithdraws.slot = lossPendingValue s strat pending ∧
  strategySlot t strat IdleCreditVault.unscaledApr.slot = apr ∧
  strategySlot t strat IdleCreditVault.lastApr.slot = stopScaledAprValue apr
    (settled.readSlot IdleCDOEpochVariant.epochDuration.slot) (settled.readSlot IdleCDOEpochVariant.bufferPeriod.slot) ∧
  strategySlot t strat IdleCreditVault.apr0TotalPrincipal.slot = strategySlot s strat IdleCreditVault.apr0TotalPrincipal.slot ∧
  strategyRate t strat epoch = strategyRate s strat epoch

theorem lossCashBefore_strategy_other {strat tok aa : Address} {s : ContractState} (apr pending pendingFees gross : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (n : Nat) (h1 : n ≠ IdleCreditVault.unscaledApr.slot) (h2 : n ≠ IdleCreditVault.lastApr.slot)
    (h3 : n ≠ 213) (h4 : n ≠ 216) (h5 : n ≠ 103) :
    strategySlot (lossCashBeforeFinalState s strat tok apr pending pendingFees gross) strat n =
      strategySlot (stopLossCollectHopState s strat pending) strat n := by
  have hf := keep_stopLossCashFunding pending pendingFees gross hI hUT
  have hc := keep_stopLossCollectHop pending hI hUT
  unfold lossCashBeforeFinalState
  rw [stopCashFinishState_eq, finish_other _ _ _ _ _ n h1 h2 h3 h4 h5]
  unfold lossCashSettlementState
  rw [cashAccounting_strategySlot _ _ _ _ _ (by rw [hf.this_eq]; exact hI.base.this_ne_strat) n]
  unfold stopLossCashFundingState stopPerfChargeState stopLossCashPayState
  rw [writeSlot_strategySlot, transferFee_strategySlot _ strat _ (by rw [hc.this_eq]; exact hI.base.this_ne_strat) n]

theorem lossCashBefore_strategy_values {strat tok aa : Address} {s : ContractState} (apr pending pendingFees gross epoch : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    LossCashStrategyBeforeValues s strat tok apr pending pendingFees gross epoch
      (lossCashBeforeFinalState s strat tok apr pending pendingFees gross) := by
  have hk := keep_lossCashSettlement pending pendingFees gross hI hUT
  have hn : (lossCashSettlementState s strat tok pending pendingFees gross).thisAddress ≠ strat := by
    rw [hk.this_eq]; exact hI.base.this_ne_strat
  have hf := keep_stopLossCashFunding pending pendingFees gross hI hUT
  have hc := keep_stopLossCollectHop pending hI hUT
  unfold LossCashStrategyBeforeValues
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lossCashBefore_strategy_other apr pending pendingFees gross hI hUT _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact lossCollectHop_pending s strat pending hUT
  · unfold lossCashBeforeFinalState
    rw [stopCashFinishState_eq]
    exact finish_unscaled _ _ _ _ _
  · unfold lossCashBeforeFinalState
    rw [stopCashFinishState_eq]
    exact finish_scaled _ _ _ _ _ hn
  · rw [lossCashBefore_strategy_other apr pending pendingFees gross hI hUT _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact lossCollectHop_other s strat pending hUT _ (by decide)
  · unfold lossCashBeforeFinalState
    rw [stopCashFinishState_eq, finish_rate]
    unfold lossCashSettlementState
    rw [cashAccounting_strategyRate _ _ _ _ _ epoch (by rw [hf.this_eq]; exact hI.base.this_ne_strat)]
    unfold stopLossCashFundingState stopPerfChargeState stopLossCashPayState
    rw [writeSlot_strategyRate, transferFee_strategyRate _ strat _ epoch (by rw [hc.this_eq]; exact hI.base.this_ne_strat)]
    exact lossCollectHop_rate s strat pending epoch

theorem lossCashStrategyBeforeValues_jrnl {s X t : ContractState} {strat tok : Address}
    {apr pending pendingFees gross epoch : Uint256}
    (hv : LossCashStrategyBeforeValues s strat tok apr pending pendingFees gross epoch X) (hj : Jrnl X t) :
    LossCashStrategyBeforeValues s strat tok apr pending pendingFees gross epoch t := by
  have sw (k : StorageKey) : t.storageWords k = X.storageWords k := by
    rw [hj]
  unfold LossCashStrategyBeforeValues at hv ⊢
  dsimp only at hv ⊢
  exact ⟨(sw _).trans hv.1, (sw _).trans hv.2.1, (sw _).trans hv.2.2.1,
    (sw _).trans hv.2.2.2.1, (sw _).trans hv.2.2.2.2⟩
def LossMintBeforeValues (s : ContractState) (strat tok aa : Address) (apr pending pendingFees gross epoch : Uint256)
    (t : ContractState) : Prop :=
  let funded := stopLossMintFundingState s strat pending pendingFees gross
  let fees := uaUnclaimedFees funded strat tok
  let received := stopFeeReceiverValue (updateAccountingState sdEpoch funded strat tok) fees
  let settled := stopMintAccountingState funded strat tok aa
  t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot = stopMintNetValue gross fees ∧
  t.readSlot IdleCDOEpochVariant.unclaimedFees.slot = 0 ∧
  t.readSlot IdleCDOEpochVariant.lastNAVAA.slot =
    (if fees != 0 then EVM.Uint256.add
      (if received != 0 then EVM.Uint256.add (uaNewNavAA funded strat tok) received else uaNewNavAA funded strat tok)
      (EVM.Uint256.sub fees received) else uaNewNavAA funded strat tok) ∧
  t.readSlot IdleCDOEpochVariant.lastNAVBB.slot = uaNewNavBB funded strat tok ∧
  t.readSlot IdleCDOEpochVariant.priceAA.slot =
    (if uaShutdown funded strat tok && uaNav funded strat tok == 0 then 0 else (uaAA funded strat tok).1) ∧
  t.readSlot IdleCDOEpochVariant.priceBB.slot = (uaBB funded strat tok).1 ∧
  t.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot = 0 ∧
  strategySlot t strat IdleCreditVault.pendingWithdraws.slot = lossPendingValue s strat pending ∧
  strategySlot t strat IdleCreditVault.unscaledApr.slot = apr ∧
  strategySlot t strat IdleCreditVault.lastApr.slot = stopScaledAprValue apr
    (settled.readSlot IdleCDOEpochVariant.epochDuration.slot) (settled.readSlot IdleCDOEpochVariant.bufferPeriod.slot) ∧
  strategySlot t strat IdleCreditVault.apr0TotalPrincipal.slot = strategySlot s strat IdleCreditVault.apr0TotalPrincipal.slot ∧
  strategyRate t strat epoch = strategyRate s strat epoch

theorem lossMintBefore_finish_other {strat tok aa : Address} {s : ContractState} (apr pending pendingFees gross : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (n : Nat) (hf : n ∉ stopCashFlagSlots)
    (hi : n ≠ IdleCDOEpochVariant.lastEpochInterest.slot) (ha : n ≠ IdleCDOEpochVariant.lastEpochApr.slot) :
    (lossMintBeforeFinalState s strat tok aa apr pending pendingFees gross).readSlot n =
      (stopMintAccountingState (stopLossMintFundingState s strat pending pendingFees gross) strat tok aa).readSlot n := by
  have hk := keep_stopLossMintFunding pending pendingFees gross hI hUT
  have hAA : (stopLossMintFundingState s strat pending pendingFees gross).thisAddress ≠ aa := by
    rw [hk.this_eq]; exact hI.this_ne_aa
  have ha' := keep_stopMintAccounting (stopLossMintFundingState s strat pending pendingFees gross) strat tok aa hAA
  have hn : (stopMintAccountingState (stopLossMintFundingState s strat pending pendingFees gross) strat tok aa).thisAddress ≠ strat := by
    rw [ha'.this_eq, hk.this_eq]; exact hI.base.this_ne_strat
  unfold lossMintBeforeFinalState stopMintAccountingFinishState
  exact stopFinishWithDepositState_other _ _ _ _ _ hn n hf hi ha

theorem lossMintBefore_values {strat tok aa : Address} {s : ContractState} (apr pending pendingFees gross epoch : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    LossMintBeforeValues s strat tok aa apr pending pendingFees gross epoch (lossMintBeforeFinalState s strat tok aa apr pending pendingFees gross) := by
  let funded := stopLossMintFundingState s strat pending pendingFees gross
  have hk := keep_stopLossMintFunding pending pendingFees gross hI hUT
  have hAA : funded.thisAddress ≠ aa := by rw [hk.this_eq]; exact hI.this_ne_aa
  have hST : funded.thisAddress ≠ strat := by rw [hk.this_eq]; exact hI.base.this_ne_strat
  have hAE : funded.readAddrSlot aaTrancheSlot = aa := by
    change wordToAddress _ = aa
    rw [hk.keys (.addr aaTrancheSlot) trivial]
    exact hI.aa_eq
  have ha' := keep_stopMintAccounting funded strat tok aa hAA
  have hn : (stopMintAccountingState funded strat tok aa).thisAddress ≠ strat := by
    rw [ha'.this_eq, hk.this_eq]; exact hI.base.this_ne_strat
  unfold LossMintBeforeValues
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lossMintBeforeFinalState stopMintAccountingFinishState
    rw [stopFinishWithDepositState_lastInterest _ _ _ _ _ hn]
    change stopMintNetValue gross ((updateAccountingState sdEpoch funded strat tok).readSlot unclaimedFeesSlot) = _
    rw [updateAccounting_unclaimedFees sdEpoch sdEpoch_unclaimedFees]
  · rw [lossMintBefore_finish_other apr pending pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact (mintAccounting_unclaimed _ _ _ _ hAA).trans (Core.Uint256.sub_self _)
  · rw [lossMintBefore_finish_other apr pending pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact mintAccounting_navAA _ _ _ _ hAA hAE
  · rw [lossMintBefore_finish_other apr pending pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact mintAccounting_navBB _ _ _ _ hAA hAE
  · rw [lossMintBefore_finish_other apr pending pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact mintAccounting_priceAA _ _ _ _ hAA
  · rw [lossMintBefore_finish_other apr pending pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact mintAccounting_priceBB _ _ _ _ hAA
  · unfold lossMintBeforeFinalState stopMintAccountingFinishState
    exact stopFinishWithDepositState_pendingFees _ _ _ _ _
  · unfold lossMintBeforeFinalState stopMintAccountingFinishState
    rw [finish_other _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      mintAccounting_strategySlot _ _ _ _ hST hAA hI.aa_ne_strat]
    unfold funded stopLossMintFundingState
    rw [writeSlot_strategySlot, mintInterest_other _ _ _ _ (by decide)]
    exact lossCollectHop_pending s strat pending hUT
  · unfold lossMintBeforeFinalState stopMintAccountingFinishState
    exact finish_unscaled _ _ _ _ _
  · unfold lossMintBeforeFinalState stopMintAccountingFinishState
    exact finish_scaled _ _ _ _ _ hn
  · unfold lossMintBeforeFinalState stopMintAccountingFinishState
    rw [finish_other _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      mintAccounting_strategySlot _ _ _ _ hST hAA hI.aa_ne_strat]
    unfold funded stopLossMintFundingState
    rw [writeSlot_strategySlot, mintInterest_other _ _ _ _ (by decide)]
    exact lossCollectHop_other s strat pending hUT _ (by decide)
  · unfold lossMintBeforeFinalState stopMintAccountingFinishState
    rw [finish_rate, mintAccounting_strategyRate _ _ _ _ hST hAA hI.aa_ne_strat]
    unfold funded stopLossMintFundingState
    rw [writeSlot_strategyRate, mintInterest_rate]
    exact lossCollectHop_rate s strat pending epoch

theorem lossMintBeforeValues_jrnl {s X t : ContractState} {strat tok aa : Address}
    {apr pending pendingFees gross epoch : Uint256}
    (hv : LossMintBeforeValues s strat tok aa apr pending pendingFees gross epoch X) (hj : Jrnl X t) :
    LossMintBeforeValues s strat tok aa apr pending pendingFees gross epoch t := by
  have sw (k : StorageKey) : t.storageWords k = X.storageWords k := by rw [hj]
  unfold LossMintBeforeValues at hv ⊢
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
