import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintEndValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossNormal
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def lossPendingValue (s : ContractState) (strat : Address) (amount : Uint256) : Uint256 :=
  if amount < strategySlot s strat IdleCreditVault.pendingWithdraws.slot then 0
  else EVM.Uint256.sub (strategySlot s strat IdleCreditVault.pendingWithdraws.slot) amount

theorem lossBasis_other (s : ContractState) (amount : Uint256) (n : Nat)
    (hn : n ≠ IdleCreditVault.pendingWithdraws.slot) :
    (lossCollectBasisState s amount).readSlot n = s.readSlot n := by
  simp only [lossCollectBasisState]
  split <;> simp [lossRecoveryCommitState, ContractState.readSlot, ContractState.storage,
    ContractState.writeSlot, ContractState.writeMapUint, hn]

theorem lossBasis_rate (s : ContractState) (amount epoch : Uint256) :
    (lossCollectBasisState s amount).readMapUint IdleCreditVault.apr0RateByEpoch.slot epoch =
      s.readMapUint IdleCreditVault.apr0RateByEpoch.slot epoch := by
  simp only [lossCollectBasisState]
  split <;> simp [lossRecoveryCommitState, ContractState.readMapUint,
    ContractState.storageMapUint, ContractState.writeSlot, ContractState.writeMapUint,
    IdleCreditVault.apr0RateByEpoch, IdleCreditVault.lossRecoveryPriceByEpoch]

theorem lossTransfer_readSlot (s : ContractState) (amount : Uint256)
    (hne : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot) (n : Nat) :
    (lossTransferState s amount).readSlot n = s.readSlot n := by
  unfold lossTransferState
  split
  · exact hopEffect_readSlot (natne hne) (erc20TransferFromState_ownWorld _ _ _ _) n
  · rfl

theorem lossTransfer_rate (s : ContractState) (amount epoch : Uint256) :
    (lossTransferState s amount).readMapUint IdleCreditVault.apr0RateByEpoch.slot epoch =
      s.readMapUint IdleCreditVault.apr0RateByEpoch.slot epoch := by
  unfold lossTransferState
  split
  · apply hopEffect_sw (.mapUint IdleCreditVault.apr0RateByEpoch.slot epoch)
      (by simp [OwnAlias]) trivial
    apply erc20TransferFromState_sw <;> simp [toInner]
  · rfl

theorem lossCollectHop_pending (s : ContractState) (strat : Address) (amount : Uint256)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    strategySlot (stopLossCollectHopState s strat amount) strat IdleCreditVault.pendingWithdraws.slot =
      lossPendingValue s strat amount := by
  unfold stopLossCollectHopState
  rw [hop_strategySlot]
  unfold lossCollectState
  rw [lossTransfer_readSlot _ amount (by
    change (lossCollectBasisState _ amount).thisAddress ≠ (lossCollectBasisState _ amount).readAddrSlot _
    simp only [lossCollectBasisState]
    split <;> exact hUT), lossCollectBasisState_pending]
  rfl

theorem lossCollectHop_other (s : ContractState) (strat : Address) (amount : Uint256)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) (n : Nat)
    (hn : n ≠ IdleCreditVault.pendingWithdraws.slot) :
    strategySlot (stopLossCollectHopState s strat amount) strat n = strategySlot s strat n := by
  unfold stopLossCollectHopState
  rw [hop_strategySlot]
  unfold lossCollectState
  rw [lossTransfer_readSlot _ amount (by
    simp only [lossCollectBasisState]
    split <;> exact hUT), lossBasis_other _ _ n hn]
  rfl

theorem lossCollectHop_rate (s : ContractState) (strat : Address) (amount epoch : Uint256) :
    strategyRate (stopLossCollectHopState s strat amount) strat epoch = strategyRate s strat epoch := by
  unfold stopLossCollectHopState
  rw [hop_strategyRate]
  unfold lossCollectState
  rw [lossTransfer_rate, lossBasis_rate]
  rfl

theorem lossBurn_readSlot (s : ContractState) (strat : Address) (loss : Uint256)
    (hne : s.thisAddress ≠ strat) (n : Nat) :
    (stopLossBurnState s strat loss).readSlot n = s.readSlot n := by
  unfold stopLossBurnState
  apply hopEffect_readSlot (natne hne)
  unfold strategyBurn
  exact ClaimCore.ownWorld_trans (ownWorld_mapState _ _ _ _) (ownWorld_writeSlot _ _ _)

theorem lossBurn_strategySlot (s : ContractState) (strat : Address) (loss : Uint256)
    (n : Nat) (hn : n ≠ 103) :
    strategySlot (stopLossBurnState s strat loss) strat n = strategySlot s strat n := by
  unfold stopLossBurnState
  rw [hop_strategySlot]
  simp [strategyBurn, ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
    mapState, ContractState.writeMap, hn, strategySlot, ContractState.enterHop,
    ContractState.switchSlotWorld, ContractState.withStorageWords]

theorem lossBurn_strategyRate (s : ContractState) (strat : Address) (loss epoch : Uint256) :
    strategyRate (stopLossBurnState s strat loss) strat epoch = strategyRate s strat epoch := by
  unfold stopLossBurnState
  rw [hop_strategyRate]
  simp [strategyBurn, ContractState.readMapUint, ContractState.storageMapUint, ContractState.writeSlot,
    mapState, ContractState.writeMap, strategyRate, ContractState.enterHop,
    ContractState.switchSlotWorld, ContractState.withStorageWords]

theorem force_readSlot (s : ContractState) (strat tok : Address) (n : Nat)
    (hn : ¬ AccW (.slot n)) : (stopForceState s strat tok).readSlot n = s.readSlot n := by
  have hs : n ≠ IdleCDOEpochVariant.skipDefaultCheck.slot := by
    intro he; apply hn; subst n; simp [AccW, skipDefaultCheckSlot, IdleCDOEpochVariant.skipDefaultCheck, IdleCDOCreditVault.skipDefaultCheck]
  have hu : (updateAccountingState sdEpoch (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1)
      strat tok).readSlot n = (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1).readSlot n :=
    updateAccounting_sw sdEpoch sdEpoch_sw _ _ _ (.slot n) hn
  simp only [stopForceState]
  split
  · exact hu.trans (ContractState.readSlot_writeSlot_other _ hs _)
  · rw [ContractState.readSlot_writeSlot_other _ hs, hu,
      ContractState.readSlot_writeSlot_other _ hs]

theorem force_strategySlot (s : ContractState) (strat tok : Address) (n : Nat) :
    strategySlot (stopForceState s strat tok) strat n = strategySlot s strat n := by
  simp only [stopForceState]
  split <;> simp only [writeSlot_strategySlot, accounting_strategySlot]

theorem force_strategyRate (s : ContractState) (strat tok : Address) (epoch : Uint256) :
    strategyRate (stopForceState s strat tok) strat epoch = strategyRate s strat epoch := by
  simp only [stopForceState]
  split <;> simp only [writeSlot_strategyRate, accounting_strategyRate]

theorem lossFinal_readSlot (s : ContractState) (strat tok : Address) (loss : Uint256)
    (hne : s.thisAddress ≠ strat) (n : Nat) (hn : ¬ AccW (.slot n)) :
    (stopLossFinalState s strat tok loss).readSlot n = s.readSlot n := by
  unfold stopLossFinalState
  split
  · rw [force_readSlot _ _ _ n hn, lossBurn_readSlot _ _ _ hne n]
  · rfl

theorem lossFinal_strategySlot (s : ContractState) (strat tok : Address) (loss : Uint256)
    (n : Nat) (hn : n ≠ 103) :
    strategySlot (stopLossFinalState s strat tok loss) strat n = strategySlot s strat n := by
  unfold stopLossFinalState
  split
  · rw [force_strategySlot, lossBurn_strategySlot _ _ _ n hn]
  · rfl

theorem lossFinal_strategyRate (s : ContractState) (strat tok : Address) (loss epoch : Uint256) :
    strategyRate (stopLossFinalState s strat tok loss) strat epoch = strategyRate s strat epoch := by
  unfold stopLossFinalState
  split
  · rw [force_strategyRate, lossBurn_strategyRate]
  · rfl
end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
