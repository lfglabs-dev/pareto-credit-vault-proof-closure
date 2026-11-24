import ParetoCreditVault.Audit.Verity.Source.Steps.StopFinalSlots
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def CashEndValues (s : ContractState) (strat tok : Address) (apr pendingFees gross : Uint256)
    (t : ContractState) : Prop :=
  let funded := stopCashFundingState s strat pendingFees gross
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

theorem cashTail_finish_other {strat tok aa : Address} {s : ContractState} (apr pendingFees gross : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (n : Nat) (hf : n ∉ stopCashFlagSlots)
    (hi : n ≠ IdleCDOEpochVariant.lastEpochInterest.slot) (ha : n ≠ IdleCDOEpochVariant.lastEpochApr.slot) :
    (stopCashTailState s strat tok apr pendingFees gross).readSlot n =
      (stopCashAccountingState (stopCashFundingState s strat pendingFees gross) strat tok gross pendingFees).readSlot n := by
  unfold stopCashTailState stopCashSettlementState
  rw [stopCashFinishState_eq]
  apply stopFinishWithDepositState_other _ _ _ _ _ ?_ n hf hi ha
  change (stopCashSettlementState s strat tok pendingFees gross).thisAddress ≠ strat
  rw [(keep_stopCashSettlement pendingFees gross hI hUT).this_eq]
  exact hI.base.this_ne_strat

theorem cashTail_cdo_values {strat tok aa : Address} {s : ContractState} (apr pendingFees gross : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    CashEndValues s strat tok apr pendingFees gross (stopCashTailState s strat tok apr pendingFees gross) := by
  have hk := keep_stopCashSettlement pendingFees gross hI hUT
  have hn : (stopCashSettlementState s strat tok pendingFees gross).thisAddress ≠ strat := by
    rw [hk.this_eq]; exact hI.base.this_ne_strat
  have hf := keep_stopCashFunding pendingFees gross hI hUT
  have hnt : (stopCashFundingState s strat pendingFees gross).thisAddress ≠
      (stopCashFundingState s strat pendingFees gross).readAddrSlot tokenAddrSlot := by
    rw [hf.this_eq]
    change s.thisAddress ≠ wordToAddress _
    rw [hf.keys (.addr tokenAddrSlot) trivial]
    change s.thisAddress ≠ s.readAddrSlot tokenSlot
    rw [hI.base.tok_eq]
    exact hI.base.this_ne_tok
  unfold CashEndValues
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stopCashTailState
    rw [stopCashFinishState_eq]
    exact stopFinishWithDepositState_lastInterest _ _ _ _ _ hn
  · rw [cashTail_finish_other apr pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_unclaimedFees _ _ _ _ _
  · rw [cashTail_finish_other apr pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_navAA _ _ _ _ _ hnt
  · rw [cashTail_finish_other apr pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_navBB _ _ _ _ _ hnt
  · rw [cashTail_finish_other apr pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_priceAA _ _ _ _ _ hnt
  · rw [cashTail_finish_other apr pendingFees gross hI hUT _ (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_priceBB _ _ _ _ _ hnt
  · unfold stopCashTailState
    rw [stopCashFinishState_eq]
    exact stopFinishWithDepositState_pendingFees _ _ _ _ _
  · unfold stopCashTailState
    rw [stopCashFinishState_eq]
    unfold stopFinishWithDepositState
    simp only [stopCashFlagsState]
    split <;> simp [ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
      IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees,
      IdleCDOEpochVariant.allowInstantWithdraw, IdleCDOEpochVariant.allowAAWithdrawRequest,
      IdleCDOEpochVariant.allowBBWithdrawRequest, IdleCDOEpochVariant._paused]
end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
