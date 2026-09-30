import ParetoCreditVault.Audit.Verity.Source.Steps.StopStrategySlots
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem underlying_strategySlot (s : ContractState) (strat dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ strat) (n : Nat) :
    strategySlot (underlyingsToState s dst amount) strat n = strategySlot s strat n := by
  unfold underlyingsToState strategySlot
  split
  · rfl
  · apply hopEffect_sw (.contractSlot strat.toNat n)
      (by simp [OwnAlias, natne hne.symm]) trivial
    by_cases hc : strat.toNat = (s.readAddrSlot tokenAddrSlot).toNat
    all_goals simp only [toInner, hc, if_true, if_false]
    all_goals apply erc20TransferState_sw <;> simp

theorem transferFee_strategySlot (s : ContractState) (strat : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ strat) (n : Nat) :
    strategySlot (stopTransferFeeState s amount) strat n = strategySlot s strat n := by
  unfold stopTransferFeeState
  dsimp only
  rw [underlying_strategySlot _ strat _ _ (by rw [stopUnderlyingsTo_thisAddress]; exact hne) n, underlying_strategySlot _ strat _ _ hne n]

theorem accounting_strategySlot (s : ContractState) (strat tok : Address) (n : Nat) :
    strategySlot (updateAccountingState sdEpoch s strat tok) strat n = strategySlot s strat n := by
  apply updateAccounting_sw sdEpoch sdEpoch_sw
  simp [AccW]

theorem cashAccounting_strategySlot (s : ContractState) (strat tok : Address) (gross pendingFees : Uint256)
    (hne : s.thisAddress ≠ strat) (n : Nat) :
    strategySlot (stopCashAccountingState s strat tok gross pendingFees) strat n = strategySlot s strat n := by
  unfold stopCashAccountingState
  rw [writeSlot_strategySlot]
  rw [transferFee_strategySlot]
  · exact accounting_strategySlot _ _ _ _
  · rw [(keep_updateAccounting sdEpoch keep_sdEpoch s strat tok).this_eq]
    exact hne

theorem collectFull_pending (s : ContractState) (hne : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot) :
    (stopCollectFullState s).readSlot IdleCreditVault.pendingWithdraws.slot = 0 := by
  simp only [stopCollectFullState]
  split
  · rw [hopEffect_readSlot (s := s.writeSlot IdleCreditVault.pendingWithdraws.slot 0)
      (by change s.thisAddress.toNat ≠ (s.readAddrSlot IdleCreditVault.underlyingToken.slot).toNat; exact natne hne)
      (erc20TransferFromState_ownWorld _ _ _ _)]
    exact ContractState.readSlot_writeSlot_same _ _ _
  · exact ContractState.readSlot_writeSlot_same _ _ _

theorem collectHop_pending (s : ContractState) (strat : Address)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    strategySlot (stopCollectFullHopState s strat) strat IdleCreditVault.pendingWithdraws.slot = 0 := by
  unfold stopCollectFullHopState
  rw [hop_strategySlot]
  apply collectFull_pending
  exact hUT

theorem pull_readSlot {strat tok aa : Address} {s : ContractState} (amount : Uint256)
    (hI : StopInv strat tok aa s) (n : Nat) :
    (stopPullState s strat amount).readSlot n = s.readSlot n := by
  unfold stopPullState
  change (underlyingsFromState {s with sender := s.thisAddress, msgValue := 0, returndata := []}
    (strategyBorrowerValue s strat) s.thisAddress amount).readSlot n = s.readSlot n
  unfold underlyingsFromState
  split
  · rfl
  · apply hopEffect_readSlot
    · change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
      rw [hI.base.tok_eq]
      exact natne hI.base.this_ne_tok
    · exact erc20TransferFromState_ownWorld _ _ _ _


theorem pull_stopInv {strat tok aa : Address} {s : ContractState} (amount : Uint256)
    (hI : StopInv strat tok aa s) : StopInv strat tok aa (stopPullState s strat amount) := by
  apply stopInv_of_keep hI (keep_stopPull amount hI)
  rw [pull_readSlot amount hI, hI.base.pb0]


theorem collectFull_other (s : ContractState) (hne : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot)
    (n : Nat) (hn : n ≠ IdleCreditVault.pendingWithdraws.slot) :
    (stopCollectFullState s).readSlot n = s.readSlot n := by
  simp only [stopCollectFullState]
  split
  · rw [hopEffect_readSlot (s := s.writeSlot IdleCreditVault.pendingWithdraws.slot 0)
      (by change s.thisAddress.toNat ≠ (s.readAddrSlot IdleCreditVault.underlyingToken.slot).toNat; exact natne hne)
      (erc20TransferFromState_ownWorld _ _ _ _)]
    exact ContractState.readSlot_writeSlot_other _ hn _
  · exact ContractState.readSlot_writeSlot_other _ hn _


theorem collectHop_other (s : ContractState) (strat : Address)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) (n : Nat)
    (hn : n ≠ IdleCreditVault.pendingWithdraws.slot) :
    strategySlot (stopCollectFullHopState s strat) strat n = strategySlot s strat n := by
  unfold stopCollectFullHopState
  rw [hop_strategySlot, collectFull_other _ hUT n hn]
  rfl

end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
