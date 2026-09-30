import ParetoCreditVault.Audit.Verity.Source.Steps.StopFinishValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseNormal
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossPrices
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Values
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem stopFinishWithDepositState_other (s : ContractState) (strat : Address)
    (apr net deposit : Uint256) (hne : s.thisAddress ≠ strat) (n : Nat)
    (hf : n ∉ stopCashFlagSlots) (hi : n ≠ IdleCDOEpochVariant.lastEpochInterest.slot)
    (ha : n ≠ IdleCDOEpochVariant.lastEpochApr.slot) :
    (stopFinishWithDepositState s strat apr net deposit).readSlot n = s.readSlot n := by
  unfold stopFinishWithDepositState
  rw [stopCashFlagsState_readSlot _ _ hf, stopSetScaledAprState_readSlot _ _ _ (by change s.thisAddress ≠ strat; exact hne),
    ContractState.readSlot_writeSlot_other _ ha, stopStrategyDepositState_readSlot
      (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot net) strat deposit hne,
    ContractState.readSlot_writeSlot_other _ hi]

theorem stopCashFlagsState_pendingFees (s : ContractState) :
    (stopCashFlagsState s).readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot = 0 := by
  simp only [stopCashFlagsState]
  split <;> simp only [ContractState.readSlot_writeSlot_other _ (by decide : IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ IdleCDOEpochVariant.allowInstantWithdraw.slot),
    ContractState.readSlot_writeSlot_other _ (by decide : IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ IdleCDOEpochVariant.allowBBWithdrawRequest.slot),
    ContractState.readSlot_writeSlot_other _ (by decide : IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ IdleCDOEpochVariant.allowAAWithdrawRequest.slot),
    ContractState.readSlot_writeSlot_other _ (by decide : IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ IdleCDOEpochVariant._paused.slot), ContractState.readSlot_writeSlot_same]

theorem stopFinishWithDepositState_pendingFees (s : ContractState) (strat : Address)
    (apr net deposit : Uint256) :
    (stopFinishWithDepositState s strat apr net deposit).readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot = 0 := by
  exact stopCashFlagsState_pendingFees _

theorem stopCashFinishState_eq (s : ContractState) (strat : Address) (apr net : Uint256) :
    stopCashFinishState s strat apr net = stopFinishWithDepositState s strat apr net net := rfl

theorem stopCashAccountingState_priceAA (s : ContractState) (strat tok : Address) (gross fees : Uint256)
    (hne : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) :
    (stopCashAccountingState s strat tok gross fees).readSlot priceAASlot =
      if uaShutdown s strat tok && uaNav s strat tok == 0 then 0 else (uaAA s strat tok).1 := by
  unfold stopCashAccountingState
  rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  rw [stopTransferFeeState_readSlot]
  · exact updateAccounting_priceAA sdEpoch s strat tok
  · have hk := keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
    rw [hk.this_eq]
    change s.thisAddress ≠ wordToAddress _
    rw [hk.keys (.addr tokenAddrSlot) trivial]
    exact hne
theorem stopCashAccountingState_priceBB (s : ContractState) (strat tok : Address) (gross fees : Uint256)
    (hne : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) :
    (stopCashAccountingState s strat tok gross fees).readSlot priceBBSlot =
      (uaBB s strat tok).1 := by
  unfold stopCashAccountingState
  rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  rw [stopTransferFeeState_readSlot]
  · exact updateAccounting_priceBB sdEpoch s strat tok
  · have hk := keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
    rw [hk.this_eq]
    change s.thisAddress ≠ wordToAddress _
    rw [hk.keys (.addr tokenAddrSlot) trivial]
    exact hne
theorem stopCashAccountingState_navAA (s : ContractState) (strat tok : Address) (gross fees : Uint256)
    (hne : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) :
    (stopCashAccountingState s strat tok gross fees).readSlot lastNAVAASlot =
      uaNewNavAA s strat tok := by
  unfold stopCashAccountingState
  rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  rw [stopTransferFeeState_readSlot]
  · exact updateAccounting_lastNAVAA sdEpoch sdEpoch_nav_aa s strat tok
  · have hk := keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
    rw [hk.this_eq]
    change s.thisAddress ≠ wordToAddress _
    rw [hk.keys (.addr tokenAddrSlot) trivial]
    exact hne
theorem stopCashAccountingState_navBB (s : ContractState) (strat tok : Address) (gross fees : Uint256)
    (hne : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) :
    (stopCashAccountingState s strat tok gross fees).readSlot lastNAVBBSlot =
      uaNewNavBB s strat tok := by
  unfold stopCashAccountingState
  rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  rw [stopTransferFeeState_readSlot]
  · exact updateAccounting_lastNAVBB sdEpoch sdEpoch_nav_bb s strat tok
  · have hk := keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
    rw [hk.this_eq]
    change s.thisAddress ≠ wordToAddress _
    rw [hk.keys (.addr tokenAddrSlot) trivial]
    exact hne
end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
