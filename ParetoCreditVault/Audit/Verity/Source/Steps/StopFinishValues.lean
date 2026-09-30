import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintFinish
import ParetoCreditVault.Audit.Verity.Source.Steps.Projections
import ParetoCreditVault.Audit.Verity.Source.Steps.HopFrame
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem stopStrategyDepositState_readSlot (s : ContractState) (strat : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ strat) (n : Nat) :
    (stopStrategyDepositState s strat amount).readSlot n = s.readSlot n := by
  unfold stopStrategyDepositState
  change (hopEffect s strat (fun u => strategyDepositState u amount)).storageWords (.slot n) = s.storageWords (.slot n)
  refine hopEffect_sw (.slot n) (by simp [OwnAlias]) trivial ?_
  apply strategyDepositState_sw
  · change ¬ s.thisAddress.toNat = strat.toNat
    exact natne hne
  · trivial
  all_goals simp [toInner]

theorem stopSetScaledAprState_readSlot (s : ContractState) (strat : Address) (apr : Uint256)
    (hne : s.thisAddress ≠ strat) (n : Nat) :
    (stopSetScaledAprState s strat apr).readSlot n = s.readSlot n := by
  unfold stopSetScaledAprState
  apply hopEffect_readSlot (natne hne)
  unfold stopAprState
  exact ClaimCore.ownWorld_trans (ownWorld_writeSlot _ _ _) (ownWorld_writeSlot _ _ _)

def stopCashFlagSlots : List Nat :=
  [IdleCDOEpochVariant.isEpochRunning.slot, IdleCDOEpochVariant.expectedEpochInterest.slot,
    IdleCDOEpochVariant.pendingWithdrawFees.slot, IdleCDOEpochVariant._paused.slot,
    IdleCDOEpochVariant.allowAAWithdrawRequest.slot, IdleCDOEpochVariant.allowBBWithdrawRequest.slot,
    IdleCDOEpochVariant.allowInstantWithdraw.slot]

theorem stopCashFlagsState_readSlot (s : ContractState) (n : Nat) (hn : n ∉ stopCashFlagSlots) :
    (stopCashFlagsState s).readSlot n = s.readSlot n := by
  simp [stopCashFlagSlots] at hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hn
  simp only [stopCashFlagsState]
  split <;> simp only [ContractState.readSlot_writeSlot_other _ h1,
    ContractState.readSlot_writeSlot_other _ h2, ContractState.readSlot_writeSlot_other _ h3,
    ContractState.readSlot_writeSlot_other _ h4, ContractState.readSlot_writeSlot_other _ h5,
    ContractState.readSlot_writeSlot_other _ h6, ContractState.readSlot_writeSlot_other _ h7]

theorem stopFinishWithDepositState_lastInterest (s : ContractState) (strat : Address)
    (apr net deposit : Uint256) (hne : s.thisAddress ≠ strat) :
    (stopFinishWithDepositState s strat apr net deposit).readSlot IdleCDOEpochVariant.lastEpochInterest.slot = net := by
  unfold stopFinishWithDepositState
  rw [stopCashFlagsState_readSlot _ _ (by decide), stopSetScaledAprState_readSlot _ _ _
      (by change s.thisAddress ≠ strat; exact hne),
    ContractState.readSlot_writeSlot_other _ (by decide), stopStrategyDepositState_readSlot
      (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot net) strat deposit hne,
    ContractState.readSlot_writeSlot_same]

theorem stopCashFees_eq (s : ContractState) (strat tok : Address) (gross pendingFees : Uint256) :
    stopCashFees s strat tok gross pendingFees =
      if uaUnclaimedFees s strat tok > stopCashAvailable gross pendingFees then stopCashAvailable gross pendingFees
      else uaUnclaimedFees s strat tok := by
  unfold stopCashFees
  dsimp only
  change (if (updateAccountingState sdEpoch s strat tok).readSlot unclaimedFeesSlot > stopCashAvailable gross pendingFees
    then stopCashAvailable gross pendingFees else (updateAccountingState sdEpoch s strat tok).readSlot unclaimedFeesSlot) = _
  rw [updateAccounting_unclaimedFees sdEpoch sdEpoch_unclaimedFees]

theorem stopCashAccountingState_unclaimedFees (s : ContractState) (strat tok : Address) (gross pendingFees : Uint256) :
    (stopCashAccountingState s strat tok gross pendingFees).readSlot unclaimedFeesSlot =
      EVM.Uint256.sub (uaUnclaimedFees s strat tok) (stopCashFees s strat tok gross pendingFees) := by
  unfold stopCashAccountingState
  dsimp only
  change ((stopTransferFeeState (updateAccountingState sdEpoch s strat tok) (stopCashFees s strat tok gross pendingFees)).writeSlot
    unclaimedFeesSlot (EVM.Uint256.sub ((updateAccountingState sdEpoch s strat tok).readSlot unclaimedFeesSlot)
      (stopCashFees s strat tok gross pendingFees))).readSlot unclaimedFeesSlot = _
  rw [ContractState.readSlot_writeSlot_same, updateAccounting_unclaimedFees sdEpoch sdEpoch_unclaimedFees]


theorem stopAprState_unscaled (s : ContractState) (apr duration buffer : Uint256) :
    (stopAprState s apr duration buffer).readSlot IdleCreditVault.unscaledApr.slot = apr := by
  unfold stopAprState
  rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_same]

theorem stopAprState_scaled (s : ContractState) (apr duration buffer : Uint256) :
    (stopAprState s apr duration buffer).readSlot IdleCreditVault.lastApr.slot = stopScaledAprValue apr duration buffer := by
  unfold stopAprState
  exact ContractState.readSlot_writeSlot_same _ _ _

theorem stopFeeReceiverValue_split (s : ContractState) (amount : Uint256) :
    stopFeeReceiverValue s amount = EVM.Uint256.div
      (EVM.Uint256.mul amount (s.readSlot IdleCDOEpochVariant.feeSplit.slot)) IdleCDOEpochVariant.FULL_ALLOC := rfl

end ParetoCreditVault.Audit.Verity.Source.Steps
