import ParetoCreditVault.Audit.Verity.Source.Steps.StopRateCarry
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintCompose
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem mintAtPrice_strategySlot (s : ContractState) (strat aa dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ strat) (hAS : aa ≠ strat) (n : Nat) :
    strategySlot (mintAtPriceState s amount dst aa) strat n = strategySlot s strat n := by
  unfold mintAtPriceState strategySlot
  apply mintShares_frame
  · simp [OwnAlias, natne hne.symm]
  · trivial
  · simp [natne hAS.symm]

theorem mintReceiver_strategySlot (s : ContractState) (strat aa dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ strat) (hAS : aa ≠ strat) (n : Nat) :
    strategySlot (stopMintReceiverState s amount dst aa) strat n = strategySlot s strat n := by
  simp only [stopMintReceiverState]
  split
  · exact mintAtPrice_strategySlot _ _ _ _ _ hne hAS n
  · rfl

theorem updateSplit_strategySlot (s : ContractState) (strat : Address) (ratio : Uint256) (n : Nat) :
    strategySlot (updateSplitState s ratio) strat n = strategySlot s strat n := by
  simp only [updateSplitState]
  split
  · exact writeSlot_strategySlot _ _ _ _ _
  · rfl

theorem mintFeeShares_strategySlot (s : ContractState) (strat aa : Address) (fees : Uint256)
    (hne : s.thisAddress ≠ strat) (hAA : s.thisAddress ≠ aa) (hAS : aa ≠ strat) (n : Nat) :
    strategySlot (stopMintFeeSharesState s aa fees) strat n = strategySlot s strat n := by
  have hk := keep_stopMintReceiver s (stopFeeReceiverValue s fees)
    (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa hAA
  have hn : (stopMintReceiverState s (stopFeeReceiverValue s fees)
    (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa).thisAddress ≠ strat := by
    rw [hk.this_eq]; exact hne
  unfold stopMintFeeSharesState
  rw [updateSplit_strategySlot, mintAtPrice_strategySlot _ _ _ _ _ hn hAS n,
    mintReceiver_strategySlot _ _ _ _ _ hne hAS n]

theorem mintFeePayment_strategySlot (s : ContractState) (strat aa : Address) (fees : Uint256)
    (hne : s.thisAddress ≠ strat) (hAA : s.thisAddress ≠ aa) (hAS : aa ≠ strat) (n : Nat) :
    strategySlot (stopMintFeePaymentState s aa fees) strat n = strategySlot s strat n := by
  simp only [stopMintFeePaymentState]
  split
  · exact mintFeeShares_strategySlot _ _ _ _ hne hAA hAS n
  · rfl

theorem mintAccounting_strategySlot (s : ContractState) (strat tok aa : Address)
    (hne : s.thisAddress ≠ strat) (hAA : s.thisAddress ≠ aa) (hAS : aa ≠ strat) (n : Nat) :
    strategySlot (stopMintAccountingState s strat tok aa) strat n = strategySlot s strat n := by
  have hk := keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
  unfold stopMintAccountingState
  rw [writeSlot_strategySlot, mintFeePayment_strategySlot]
  · exact accounting_strategySlot _ _ _ _
  · rw [hk.this_eq]; exact hne
  · rw [hk.this_eq]; exact hAA
  · exact hAS

theorem mintInterest_other (s : ContractState) (strat : Address) (gross : Uint256) (n : Nat) (hn : n ≠ 103) :
    strategySlot (stopMintInterestState s strat gross) strat n = strategySlot s strat n := by
  simp only [stopMintInterestState]
  split
  · rw [hop_strategySlot]
    simp [strategyMint, ContractState.readSlot, ContractState.storage,
      ContractState.writeSlot, mapState, ContractState.writeMap, hn, strategySlot,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
  · rfl
theorem mintAtPrice_strategyRate (s : ContractState) (strat aa dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ strat) (hAS : aa ≠ strat) (epoch : Uint256) :
    strategyRate (mintAtPriceState s amount dst aa) strat epoch = strategyRate s strat epoch := by
  unfold mintAtPriceState strategyRate
  apply mintShares_frame
  · simp [OwnAlias, natne hne.symm]
  · trivial
  · simp

theorem mintReceiver_strategyRate (s : ContractState) (strat aa dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ strat) (hAS : aa ≠ strat) (epoch : Uint256) :
    strategyRate (stopMintReceiverState s amount dst aa) strat epoch = strategyRate s strat epoch := by
  simp only [stopMintReceiverState]
  split
  · exact mintAtPrice_strategyRate _ _ _ _ _ hne hAS epoch
  · rfl

theorem updateSplit_strategyRate (s : ContractState) (strat : Address) (ratio : Uint256) (epoch : Uint256) :
    strategyRate (updateSplitState s ratio) strat epoch = strategyRate s strat epoch := by
  simp only [updateSplitState]
  split
  · exact writeSlot_strategyRate _ _ _ _ _
  · rfl

theorem mintFeeShares_strategyRate (s : ContractState) (strat aa : Address) (fees : Uint256)
    (hne : s.thisAddress ≠ strat) (hAA : s.thisAddress ≠ aa) (hAS : aa ≠ strat) (epoch : Uint256) :
    strategyRate (stopMintFeeSharesState s aa fees) strat epoch = strategyRate s strat epoch := by
  have hk := keep_stopMintReceiver s (stopFeeReceiverValue s fees)
    (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa hAA
  have hn : (stopMintReceiverState s (stopFeeReceiverValue s fees)
    (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa).thisAddress ≠ strat := by
    rw [hk.this_eq]; exact hne
  unfold stopMintFeeSharesState
  rw [updateSplit_strategyRate, mintAtPrice_strategyRate _ _ _ _ _ hn hAS epoch,
    mintReceiver_strategyRate _ _ _ _ _ hne hAS epoch]

theorem mintFeePayment_strategyRate (s : ContractState) (strat aa : Address) (fees : Uint256)
    (hne : s.thisAddress ≠ strat) (hAA : s.thisAddress ≠ aa) (hAS : aa ≠ strat) (epoch : Uint256) :
    strategyRate (stopMintFeePaymentState s aa fees) strat epoch = strategyRate s strat epoch := by
  simp only [stopMintFeePaymentState]
  split
  · exact mintFeeShares_strategyRate _ _ _ _ hne hAA hAS epoch
  · rfl

theorem mintAccounting_strategyRate (s : ContractState) (strat tok aa : Address)
    (hne : s.thisAddress ≠ strat) (hAA : s.thisAddress ≠ aa) (hAS : aa ≠ strat) (epoch : Uint256) :
    strategyRate (stopMintAccountingState s strat tok aa) strat epoch = strategyRate s strat epoch := by
  have hk := keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
  unfold stopMintAccountingState
  rw [writeSlot_strategyRate, mintFeePayment_strategyRate]
  · exact accounting_strategyRate _ _ _ _
  · rw [hk.this_eq]; exact hne
  · rw [hk.this_eq]; exact hAA
  · exact hAS


theorem mintInterest_rate (s : ContractState) (strat : Address) (gross epoch : Uint256) :
    strategyRate (stopMintInterestState s strat gross) strat epoch = strategyRate s strat epoch := by
  simp only [stopMintInterestState]
  split
  · rw [hop_strategyRate]
    simp [strategyMint, ContractState.readMapUint, ContractState.storageMapUint,
      ContractState.writeSlot, mapState, ContractState.writeMap, strategyRate,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
  · rfl

end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
