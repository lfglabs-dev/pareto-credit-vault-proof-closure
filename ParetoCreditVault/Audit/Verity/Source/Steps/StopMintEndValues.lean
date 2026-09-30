import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintScalarValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintScopeValues
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def MintEndValues (s : ContractState) (strat tok aa : Address) (apr pendingFees gross epoch : Uint256)
    (t : ContractState) : Prop :=
  let funded := stopMintFundingState s strat pendingFees gross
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
  strategySlot t strat IdleCreditVault.pendingWithdraws.slot = 0 ∧
  strategySlot t strat IdleCreditVault.unscaledApr.slot = apr ∧
  strategySlot t strat IdleCreditVault.lastApr.slot = stopScaledAprValue apr
    (settled.readSlot IdleCDOEpochVariant.epochDuration.slot) (settled.readSlot IdleCDOEpochVariant.bufferPeriod.slot) ∧
  strategySlot t strat IdleCreditVault.apr0TotalPrincipal.slot = strategySlot s strat IdleCreditVault.apr0TotalPrincipal.slot ∧
  strategyRate t strat epoch = strategyRate s strat epoch

theorem mintTail_finish_other {strat tok aa : Address} {s : ContractState} (apr pendingFees gross : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (n : Nat) (hf : n ∉ stopCashFlagSlots)
    (hi : n ≠ IdleCDOEpochVariant.lastEpochInterest.slot) (ha : n ≠ IdleCDOEpochVariant.lastEpochApr.slot) :
    (stopMintTailState s strat tok aa apr pendingFees gross).readSlot n =
      (stopMintAccountingState (stopMintFundingState s strat pendingFees gross) strat tok aa).readSlot n := by
  have hk := keep_stopMintFunding pendingFees gross hI hUT
  have hAA : (stopMintFundingState s strat pendingFees gross).thisAddress ≠ aa := by
    rw [hk.this_eq]; exact hI.this_ne_aa
  have ha' := keep_stopMintAccounting (stopMintFundingState s strat pendingFees gross) strat tok aa hAA
  have hn : (stopMintAccountingState (stopMintFundingState s strat pendingFees gross) strat tok aa).thisAddress ≠ strat := by
    rw [ha'.this_eq, hk.this_eq]; exact hI.base.this_ne_strat
  unfold stopMintTailState stopMintAccountingFinishState
  exact stopFinishWithDepositState_other _ _ _ _ _ hn n hf hi ha

theorem mintTail_values {strat tok aa : Address} {s : ContractState} (apr pendingFees gross epoch : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    MintEndValues s strat tok aa apr pendingFees gross epoch (stopMintTailState s strat tok aa apr pendingFees gross) := by
  let funded := stopMintFundingState s strat pendingFees gross
  have hk := keep_stopMintFunding pendingFees gross hI hUT
  have hAA : funded.thisAddress ≠ aa := by rw [hk.this_eq]; exact hI.this_ne_aa
  have hST : funded.thisAddress ≠ strat := by rw [hk.this_eq]; exact hI.base.this_ne_strat
  have hAE : funded.readAddrSlot aaTrancheSlot = aa := by
    change wordToAddress _ = aa
    rw [hk.keys (.addr aaTrancheSlot) trivial]
    exact hI.aa_eq
  have ha' := keep_stopMintAccounting funded strat tok aa hAA
  have hn : (stopMintAccountingState funded strat tok aa).thisAddress ≠ strat := by
    rw [ha'.this_eq, hk.this_eq]; exact hI.base.this_ne_strat
  unfold MintEndValues
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stopMintTailState stopMintAccountingFinishState
    rw [stopFinishWithDepositState_lastInterest _ _ _ _ _ hn]
    change stopMintNetValue gross ((updateAccountingState sdEpoch funded strat tok).readSlot unclaimedFeesSlot) = _
    rw [updateAccounting_unclaimedFees sdEpoch sdEpoch_unclaimedFees]
  · rw [mintTail_finish_other apr pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact (mintAccounting_unclaimed _ _ _ _ hAA).trans (Core.Uint256.sub_self _)
  · rw [mintTail_finish_other apr pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact mintAccounting_navAA _ _ _ _ hAA hAE
  · rw [mintTail_finish_other apr pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact mintAccounting_navBB _ _ _ _ hAA hAE
  · rw [mintTail_finish_other apr pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact mintAccounting_priceAA _ _ _ _ hAA
  · rw [mintTail_finish_other apr pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact mintAccounting_priceBB _ _ _ _ hAA
  · unfold stopMintTailState stopMintAccountingFinishState
    exact stopFinishWithDepositState_pendingFees _ _ _ _ _
  · unfold stopMintTailState stopMintAccountingFinishState
    rw [finish_other _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      mintAccounting_strategySlot _ _ _ _ hST hAA hI.aa_ne_strat]
    unfold funded stopMintFundingState
    rw [writeSlot_strategySlot, mintInterest_other _ _ _ _ (by decide)]
    exact collectHop_pending s strat hUT
  · unfold stopMintTailState stopMintAccountingFinishState
    exact finish_unscaled _ _ _ _ _
  · unfold stopMintTailState stopMintAccountingFinishState
    exact finish_scaled _ _ _ _ _ hn
  · unfold stopMintTailState stopMintAccountingFinishState
    rw [finish_other _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      mintAccounting_strategySlot _ _ _ _ hST hAA hI.aa_ne_strat]
    unfold funded stopMintFundingState
    rw [writeSlot_strategySlot, mintInterest_other _ _ _ _ (by decide)]
    exact collectHop_other s strat hUT _ (by decide)
  · unfold stopMintTailState stopMintAccountingFinishState
    rw [finish_rate, mintAccounting_strategyRate _ _ _ _ hST hAA hI.aa_ne_strat]
    unfold funded stopMintFundingState
    rw [writeSlot_strategyRate, mintInterest_rate]
    exact collectHop_rate s strat epoch

theorem mintEndValues_jrnl {s X t : ContractState} {strat tok aa : Address}
    {apr pendingFees gross epoch : Uint256}
    (hv : MintEndValues s strat tok aa apr pendingFees gross epoch X) (hj : Jrnl X t) :
    MintEndValues s strat tok aa apr pendingFees gross epoch t := by
  have sw (k : StorageKey) : t.storageWords k = X.storageWords k := by rw [hj]
  unfold MintEndValues at hv ⊢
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
