import ParetoCreditVault.Audit.Verity.Source.Steps.StopScopeCarry
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem hop_strategyRate (s : ContractState) (strat : Address) (f : ContractState → ContractState) (epoch : Uint256) :
    strategyRate (hopEffect s strat f) strat epoch =
      (f (s.enterHop s.thisAddress strat)).readMapUint IdleCreditVault.apr0RateByEpoch.slot epoch := by
  exact ContractState.exitHop_scoped_callee s _ s.thisAddress strat _ (by rfl)

theorem writeSlot_strategyRate (s : ContractState) (strat : Address) (epoch : Uint256) (m : Nat) (v : Uint256) :
    strategyRate (s.writeSlot m v) strat epoch = strategyRate s strat epoch := by
  simp [strategyRate, ContractState.writeSlot]

theorem flags_strategyRate (s : ContractState) (strat : Address) (epoch : Uint256) :
    strategyRate (stopCashFlagsState s) strat epoch = strategyRate s strat epoch := by
  simp only [stopCashFlagsState]
  split <;> simp only [writeSlot_strategyRate]

theorem setApr_rate (s : ContractState) (strat : Address) (apr epoch : Uint256) :
    strategyRate (stopSetScaledAprState s strat apr) strat epoch = strategyRate s strat epoch := by
  unfold stopSetScaledAprState
  rw [hop_strategyRate]
  simp [stopAprState, ContractState.readMapUint, ContractState.storageMapUint,
    ContractState.writeSlot, ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords, strategyRate]

theorem deposit_rate (s : ContractState) (strat : Address) (amount epoch : Uint256) :
    strategyRate (stopStrategyDepositState s strat amount) strat epoch = strategyRate s strat epoch := by
  unfold stopStrategyDepositState
  rw [hop_strategyRate]
  have hp := strategyDepositState_sw (s.enterHop s.thisAddress strat) amount
    (.mapUint IdleCreditVault.apr0RateByEpoch.slot epoch) (by simp [OwnAlias]) trivial
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  exact hp

theorem finish_rate (s : ContractState) (strat : Address) (apr net deposit epoch : Uint256) :
    strategyRate (stopFinishWithDepositState s strat apr net deposit) strat epoch = strategyRate s strat epoch := by
  unfold stopFinishWithDepositState
  rw [flags_strategyRate, setApr_rate, writeSlot_strategyRate, deposit_rate, writeSlot_strategyRate]

theorem underlying_strategyRate (s : ContractState) (strat dst : Address) (amount epoch : Uint256)
    (hne : s.thisAddress ≠ strat) :
    strategyRate (underlyingsToState s dst amount) strat epoch = strategyRate s strat epoch := by
  unfold underlyingsToState strategyRate
  split
  · rfl
  · apply hopEffect_sw (.scoped strat.toNat (.mapUint IdleCreditVault.apr0RateByEpoch.slot epoch))
      (by simp [OwnAlias, natne hne.symm]) (by simp [HopKey, StorageKey.isPlainNonSlot])
    by_cases hc : strat.toNat = (s.readAddrSlot tokenAddrSlot).toNat
    all_goals simp only [toInner, hc, if_true, if_false]
    all_goals apply erc20TransferState_sw <;> simp

theorem transferFee_strategyRate (s : ContractState) (strat : Address) (amount epoch : Uint256)
    (hne : s.thisAddress ≠ strat) :
    strategyRate (stopTransferFeeState s amount) strat epoch = strategyRate s strat epoch := by
  unfold stopTransferFeeState
  dsimp only
  rw [underlying_strategyRate _ strat _ _ epoch (by rw [stopUnderlyingsTo_thisAddress]; exact hne),
    underlying_strategyRate _ strat _ _ epoch hne]

theorem accounting_strategyRate (s : ContractState) (strat tok : Address) (epoch : Uint256) :
    strategyRate (updateAccountingState sdEpoch s strat tok) strat epoch = strategyRate s strat epoch := by
  apply updateAccounting_sw sdEpoch sdEpoch_sw
  simp [AccW]

theorem cashAccounting_strategyRate (s : ContractState) (strat tok : Address) (gross pendingFees epoch : Uint256)
    (hne : s.thisAddress ≠ strat) :
    strategyRate (stopCashAccountingState s strat tok gross pendingFees) strat epoch = strategyRate s strat epoch := by
  unfold stopCashAccountingState
  rw [writeSlot_strategyRate, transferFee_strategyRate]
  · exact accounting_strategyRate _ _ _ _
  · rw [(keep_updateAccounting sdEpoch keep_sdEpoch s strat tok).this_eq]
    exact hne

theorem collectFull_rate (s : ContractState) (epoch : Uint256) :
    (stopCollectFullState s).readMapUint IdleCreditVault.apr0RateByEpoch.slot epoch =
      s.readMapUint IdleCreditVault.apr0RateByEpoch.slot epoch := by
  simp only [stopCollectFullState]
  split
  · have hp := hopEffect_sw (s := s.writeSlot IdleCreditVault.pendingWithdraws.slot 0)
      (callee := s.readAddrSlot IdleCreditVault.underlyingToken.slot)
      (f := fun w => erc20TransferFromState w (s.readAddrSlot IdleCreditVault.idleCDO.slot) s.thisAddress
        (s.readSlot IdleCreditVault.pendingWithdraws.slot))
      (.mapUint IdleCreditVault.apr0RateByEpoch.slot epoch) (by simp [OwnAlias]) trivial
      (by apply erc20TransferFromState_sw <;> simp [toInner])
    exact hp
  · simp [ContractState.readMapUint, ContractState.storageMapUint, ContractState.writeSlot]

theorem collectHop_rate (s : ContractState) (strat : Address) (epoch : Uint256) :
    strategyRate (stopCollectFullHopState s strat) strat epoch = strategyRate s strat epoch := by
  unfold stopCollectFullHopState
  rw [hop_strategyRate, collectFull_rate]
  rfl
end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
