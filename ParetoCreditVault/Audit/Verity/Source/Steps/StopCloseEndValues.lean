import ParetoCreditVault.Audit.Verity.Source.Steps.StopCashFinalValues
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo


theorem closeFlags_readSlot (s : ContractState) (n : Nat)
    (h1 : n ≠ IdleCDOEpochVariant.allowInstantWithdraw.slot)
    (h2 : n ≠ IdleCDOEpochVariant.disableInstantWithdraw.slot)
    (h3 : n ≠ IdleCDOEpochVariant.epochDuration.slot)
    (h4 : n ≠ IdleCDOEpochVariant.epochEndDate.slot)
    (h5 : n ≠ IdleCDOEpochVariant.managementFee.slot) :
    (stopCloseFlagsState s).readSlot n = (stopCashFlagsState s).readSlot n := by
  simp only [stopCloseFlagsState, stopCashFlagsState]
  split <;> simp only [ContractState.readSlot_writeSlot_other _ h1,
    ContractState.readSlot_writeSlot_other _ h2, ContractState.readSlot_writeSlot_other _ h3,
    ContractState.readSlot_writeSlot_other _ h4, ContractState.readSlot_writeSlot_other _ h5]

theorem closeFinish_readSlot (s : ContractState) (strat : Address) (apr net deposit : Uint256) (n : Nat)
    (h1 : n ≠ IdleCDOEpochVariant.allowInstantWithdraw.slot)
    (h2 : n ≠ IdleCDOEpochVariant.disableInstantWithdraw.slot)
    (h3 : n ≠ IdleCDOEpochVariant.epochDuration.slot)
    (h4 : n ≠ IdleCDOEpochVariant.epochEndDate.slot)
    (h5 : n ≠ IdleCDOEpochVariant.managementFee.slot) :
    (stopCloseFinishState s strat apr net deposit).readSlot n =
      (stopFinishWithDepositState s strat apr net deposit).readSlot n :=
  closeFlags_readSlot _ n h1 h2 h3 h4 h5

theorem closeFinish_strategySlot (s : ContractState) (strat : Address) (apr net deposit : Uint256) (n : Nat) :
    strategySlot (stopCloseFinishState s strat apr net deposit) strat n =
      strategySlot (stopFinishWithDepositState s strat apr net deposit) strat n := by
  unfold stopCloseFinishState stopFinishWithDepositState
  simp only [stopCloseFlagsState, stopCashFlagsState]
  split <;> simp only [writeSlot_strategySlot]

theorem closeFinish_strategyRate (s : ContractState) (strat : Address) (apr net deposit epoch : Uint256) :
    strategyRate (stopCloseFinishState s strat apr net deposit) strat epoch =
      strategyRate (stopFinishWithDepositState s strat apr net deposit) strat epoch := by
  unfold stopCloseFinishState stopFinishWithDepositState
  simp only [stopCloseFlagsState, stopCashFlagsState]
  split <;> simp only [writeSlot_strategyRate]
def CloseEndValues (s : ContractState) (strat tok : Address) (apr pendingFees borrowed gross : Uint256)
    (t : ContractState) : Prop :=
  let funded := stopCloseFundingState s strat pendingFees borrowed gross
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

theorem closeTail_finish_other {strat tok aa : Address} {s : ContractState} (apr pendingFees borrowed gross : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (n : Nat) (hf : n ∉ stopCashFlagSlots)
    (h1 : n ≠ IdleCDOEpochVariant.allowInstantWithdraw.slot)
    (h2 : n ≠ IdleCDOEpochVariant.disableInstantWithdraw.slot)
    (h3 : n ≠ IdleCDOEpochVariant.epochDuration.slot)
    (h4 : n ≠ IdleCDOEpochVariant.epochEndDate.slot)
    (h5 : n ≠ IdleCDOEpochVariant.managementFee.slot)
    (hi : n ≠ IdleCDOEpochVariant.lastEpochInterest.slot) (ha : n ≠ IdleCDOEpochVariant.lastEpochApr.slot) :
    (stopCloseTailState s strat tok apr pendingFees borrowed gross).readSlot n =
      (stopCashAccountingState (stopCloseFundingState s strat pendingFees borrowed gross) strat tok gross pendingFees).readSlot n := by
  unfold stopCloseTailState stopCloseSettlementState
  rw [closeFinish_readSlot _ _ _ _ _ _ h1 h2 h3 h4 h5]
  apply stopFinishWithDepositState_other _ _ _ _ _ ?_ n hf hi ha
  change (stopCloseSettlementState s strat tok pendingFees borrowed gross).thisAddress ≠ strat
  rw [(keep_stopCloseSettlement pendingFees borrowed gross hI hUT).this_eq]
  exact hI.base.this_ne_strat

theorem closeTail_cdo_values {strat tok aa : Address} {s : ContractState} (apr pendingFees borrowed gross : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    CloseEndValues s strat tok apr pendingFees borrowed gross (stopCloseTailState s strat tok apr pendingFees borrowed gross) := by
  have hk := keep_stopCloseSettlement pendingFees borrowed gross hI hUT
  have hn : (stopCloseSettlementState s strat tok pendingFees borrowed gross).thisAddress ≠ strat := by
    rw [hk.this_eq]; exact hI.base.this_ne_strat
  have hf := keep_stopCloseFunding pendingFees borrowed gross hI hUT
  have hnt : (stopCloseFundingState s strat pendingFees borrowed gross).thisAddress ≠
      (stopCloseFundingState s strat pendingFees borrowed gross).readAddrSlot tokenAddrSlot := by
    rw [hf.this_eq]
    change s.thisAddress ≠ wordToAddress _
    rw [hf.keys (.addr tokenAddrSlot) trivial]
    change s.thisAddress ≠ s.readAddrSlot tokenSlot
    rw [hI.base.tok_eq]
    exact hI.base.this_ne_tok
  unfold CloseEndValues
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stopCloseTailState
    rw [closeFinish_readSlot _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact stopFinishWithDepositState_lastInterest _ _ _ _ _ hn
  · rw [closeTail_finish_other apr pendingFees borrowed gross hI hUT _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_unclaimedFees _ _ _ _ _
  · rw [closeTail_finish_other apr pendingFees borrowed gross hI hUT _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_navAA _ _ _ _ _ hnt
  · rw [closeTail_finish_other apr pendingFees borrowed gross hI hUT _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_navBB _ _ _ _ _ hnt
  · rw [closeTail_finish_other apr pendingFees borrowed gross hI hUT _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_priceAA _ _ _ _ _ hnt
  · rw [closeTail_finish_other apr pendingFees borrowed gross hI hUT _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact stopCashAccountingState_priceBB _ _ _ _ _ hnt
  · unfold stopCloseTailState
    rw [closeFinish_readSlot _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact stopFinishWithDepositState_pendingFees _ _ _ _ _
  · unfold stopCloseTailState
    rw [closeFinish_readSlot _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    unfold stopFinishWithDepositState
    simp only [stopCashFlagsState]
    split <;> simp [ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
      IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees,
      IdleCDOEpochVariant.allowInstantWithdraw, IdleCDOEpochVariant.allowAAWithdrawRequest,
      IdleCDOEpochVariant.allowBBWithdrawRequest, IdleCDOEpochVariant._paused]
end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
