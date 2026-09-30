import ParetoCreditVault.Audit.Verity.Source.Steps.StopCashFinalValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintCompose
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem mintAtPrice_other (s : ContractState) (aa dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ aa) (n : Nat) (h1 : n ≠ lastNAVAASlot) (h2 : n ≠ lastNAVBBSlot) :
    (mintAtPriceState s amount dst aa).readSlot n = s.readSlot n := by
  unfold mintAtPriceState mintSharesState
  split <;> rw [ContractState.readSlot_writeSlot_other _ (by assumption)]
  all_goals apply hopEffect_readSlot (natne hne) (trancheMintState_ownWorld _ _ _)

theorem updateSplit_other (s : ContractState) (ratio : Uint256) (n : Nat) (hn : n ≠ trancheAPRSplitRatioSlot) :
    (updateSplitState s ratio).readSlot n = s.readSlot n := by
  simp only [updateSplitState]
  split
  · exact ContractState.readSlot_writeSlot_other _ hn _
  · rfl

theorem mintReceiver_other (s : ContractState) (aa dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ aa) (n : Nat) (h1 : n ≠ lastNAVAASlot) (h2 : n ≠ lastNAVBBSlot) :
    (stopMintReceiverState s amount dst aa).readSlot n = s.readSlot n := by
  simp only [stopMintReceiverState]
  split
  · exact mintAtPrice_other _ _ _ _ hne n h1 h2
  · rfl

theorem mintFeeShares_other (s : ContractState) (aa : Address) (fees : Uint256)
    (hne : s.thisAddress ≠ aa) (n : Nat) (h1 : n ≠ lastNAVAASlot) (h2 : n ≠ lastNAVBBSlot)
    (h3 : n ≠ trancheAPRSplitRatioSlot) :
    (stopMintFeeSharesState s aa fees).readSlot n = s.readSlot n := by
  have hk := keep_stopMintReceiver s (stopFeeReceiverValue s fees)
    (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa hne
  have hn : (stopMintReceiverState s (stopFeeReceiverValue s fees)
      (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa).thisAddress ≠ aa := by
    rw [hk.this_eq]; exact hne
  unfold stopMintFeeSharesState
  rw [updateSplit_other _ _ n h3, mintAtPrice_other _ _ _ _ hn n h1 h2,
    mintReceiver_other _ _ _ _ hne n h1 h2]

theorem mintFeePayment_other (s : ContractState) (aa : Address) (fees : Uint256)
    (hne : s.thisAddress ≠ aa) (n : Nat) (h1 : n ≠ lastNAVAASlot) (h2 : n ≠ lastNAVBBSlot)
    (h3 : n ≠ trancheAPRSplitRatioSlot) :
    (stopMintFeePaymentState s aa fees).readSlot n = s.readSlot n := by
  simp only [stopMintFeePaymentState]
  split
  · exact mintFeeShares_other _ _ _ hne n h1 h2 h3
  · rfl

theorem mintAccounting_unclaimed (s : ContractState) (strat tok aa : Address)
    (hne : s.thisAddress ≠ aa) :
    (stopMintAccountingState s strat tok aa).readSlot unclaimedFeesSlot =
      EVM.Uint256.sub (uaUnclaimedFees s strat tok) (uaUnclaimedFees s strat tok) := by
  have hk := keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
  have hn : (updateAccountingState sdEpoch s strat tok).thisAddress ≠ aa := by
    rw [hk.this_eq]; exact hne
  unfold stopMintAccountingState
  dsimp only
  change ((stopMintFeePaymentState (updateAccountingState sdEpoch s strat tok) aa
    ((updateAccountingState sdEpoch s strat tok).readSlot unclaimedFeesSlot)).writeSlot unclaimedFeesSlot
    (EVM.Uint256.sub ((stopMintFeePaymentState (updateAccountingState sdEpoch s strat tok) aa
      ((updateAccountingState sdEpoch s strat tok).readSlot unclaimedFeesSlot)).readSlot unclaimedFeesSlot)
      ((updateAccountingState sdEpoch s strat tok).readSlot unclaimedFeesSlot))).readSlot unclaimedFeesSlot = _
  rw [ContractState.readSlot_writeSlot_same,
    mintFeePayment_other _ aa _ hn _ (by decide) (by decide) (by decide),
    updateAccounting_unclaimedFees sdEpoch sdEpoch_unclaimedFees]

theorem mintAccounting_priceAA (s : ContractState) (strat tok aa : Address) (hne : s.thisAddress ≠ aa) :
    (stopMintAccountingState s strat tok aa).readSlot priceAASlot =
      if uaShutdown s strat tok && uaNav s strat tok == 0 then 0 else (uaAA s strat tok).1 := by
  have hk := keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
  have hn : (updateAccountingState sdEpoch s strat tok).thisAddress ≠ aa := by
    rw [hk.this_eq]; exact hne
  unfold stopMintAccountingState
  rw [ContractState.readSlot_writeSlot_other _ (by decide),
    mintFeePayment_other _ aa _ hn _ (by decide) (by decide) (by decide)]
  exact updateAccounting_priceAA sdEpoch s strat tok

theorem mintAccounting_priceBB (s : ContractState) (strat tok aa : Address) (hne : s.thisAddress ≠ aa) :
    (stopMintAccountingState s strat tok aa).readSlot priceBBSlot = (uaBB s strat tok).1 := by
  have hk := keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
  have hn : (updateAccountingState sdEpoch s strat tok).thisAddress ≠ aa := by
    rw [hk.this_eq]; exact hne
  unfold stopMintAccountingState
  rw [ContractState.readSlot_writeSlot_other _ (by decide),
    mintFeePayment_other _ aa _ hn _ (by decide) (by decide) (by decide)]
  exact updateAccounting_priceBB sdEpoch s strat tok

theorem mintAtPrice_navAA (s : ContractState) (aa dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ aa) (ha : s.readAddrSlot aaTrancheSlot = aa) :
    (mintAtPriceState s amount dst aa).readSlot lastNAVAASlot = EVM.Uint256.add (s.readSlot lastNAVAASlot) amount := by
  unfold mintAtPriceState
  rw [mintShares_lastNAVAA _ _ _ _ _ hne, ha, beq_self_eq_true]
  rfl

theorem mintAtPrice_navBB (s : ContractState) (aa dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ aa) (ha : s.readAddrSlot aaTrancheSlot = aa) :
    (mintAtPriceState s amount dst aa).readSlot lastNAVBBSlot = s.readSlot lastNAVBBSlot := by
  unfold mintAtPriceState
  rw [mintShares_lastNAVBB _ _ _ _ _ hne, ha, beq_self_eq_true]
  rfl

theorem mintReceiver_navAA (s : ContractState) (aa dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ aa) (ha : s.readAddrSlot aaTrancheSlot = aa) :
    (stopMintReceiverState s amount dst aa).readSlot lastNAVAASlot =
      if amount != 0 then EVM.Uint256.add (s.readSlot lastNAVAASlot) amount else s.readSlot lastNAVAASlot := by
  simp only [stopMintReceiverState]
  split
  · exact mintAtPrice_navAA _ _ _ _ hne ha
  · rfl

theorem mintReceiver_navBB (s : ContractState) (aa dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ aa) (ha : s.readAddrSlot aaTrancheSlot = aa) :
    (stopMintReceiverState s amount dst aa).readSlot lastNAVBBSlot = s.readSlot lastNAVBBSlot := by
  simp only [stopMintReceiverState]
  split
  · exact mintAtPrice_navBB _ _ _ _ hne ha
  · rfl

theorem mintFeeShares_navAA (s : ContractState) (aa : Address) (fees : Uint256)
    (hne : s.thisAddress ≠ aa) (ha : s.readAddrSlot aaTrancheSlot = aa) :
    (stopMintFeeSharesState s aa fees).readSlot lastNAVAASlot =
      let received := stopFeeReceiverValue s fees
      EVM.Uint256.add (if received != 0 then EVM.Uint256.add (s.readSlot lastNAVAASlot) received
        else s.readSlot lastNAVAASlot) (EVM.Uint256.sub fees received) := by
  have hk := keep_stopMintReceiver s (stopFeeReceiverValue s fees)
    (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa hne
  have hn : (stopMintReceiverState s (stopFeeReceiverValue s fees)
      (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa).thisAddress ≠ aa := by
    rw [hk.this_eq]; exact hne
  have ha' : (stopMintReceiverState s (stopFeeReceiverValue s fees)
      (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa).readAddrSlot aaTrancheSlot = aa := by
    change wordToAddress _ = aa
    rw [hk.keys (.addr aaTrancheSlot) trivial]
    exact ha
  unfold stopMintFeeSharesState
  rw [updateSplit_other _ _ _ (by decide), mintAtPrice_navAA _ _ _ _ hn ha', mintReceiver_navAA _ _ _ _ hne ha]

theorem mintFeeShares_navBB (s : ContractState) (aa : Address) (fees : Uint256)
    (hne : s.thisAddress ≠ aa) (ha : s.readAddrSlot aaTrancheSlot = aa) :
    (stopMintFeeSharesState s aa fees).readSlot lastNAVBBSlot = s.readSlot lastNAVBBSlot := by
  have hk := keep_stopMintReceiver s (stopFeeReceiverValue s fees)
    (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa hne
  have hn : (stopMintReceiverState s (stopFeeReceiverValue s fees)
      (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa).thisAddress ≠ aa := by
    rw [hk.this_eq]; exact hne
  have ha' : (stopMintReceiverState s (stopFeeReceiverValue s fees)
      (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa).readAddrSlot aaTrancheSlot = aa := by
    change wordToAddress _ = aa
    rw [hk.keys (.addr aaTrancheSlot) trivial]
    exact ha
  unfold stopMintFeeSharesState
  rw [updateSplit_other _ _ _ (by decide), mintAtPrice_navBB _ _ _ _ hn ha', mintReceiver_navBB _ _ _ _ hne ha]


theorem mintAccounting_navAA (s : ContractState) (strat tok aa : Address)
    (hne : s.thisAddress ≠ aa) (ha : s.readAddrSlot aaTrancheSlot = aa) :
    (stopMintAccountingState s strat tok aa).readSlot lastNAVAASlot =
      let fees := uaUnclaimedFees s strat tok
      let received := stopFeeReceiverValue (updateAccountingState sdEpoch s strat tok) fees
      if fees != 0 then EVM.Uint256.add
        (if received != 0 then EVM.Uint256.add (uaNewNavAA s strat tok) received else uaNewNavAA s strat tok)
        (EVM.Uint256.sub fees received) else uaNewNavAA s strat tok := by
  let u := updateAccountingState sdEpoch s strat tok
  have hk := keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
  have hn : u.thisAddress ≠ aa := by rw [hk.this_eq]; exact hne
  have ha' : u.readAddrSlot aaTrancheSlot = aa := by
    change wordToAddress _ = aa
    rw [hk.keys (.addr aaTrancheSlot) trivial]
    exact ha
  have huf : u.readSlot unclaimedFeesSlot = uaUnclaimedFees s strat tok :=
    updateAccounting_unclaimedFees sdEpoch sdEpoch_unclaimedFees s strat tok
  have hnav : u.readSlot lastNAVAASlot = uaNewNavAA s strat tok :=
    updateAccounting_lastNAVAA sdEpoch sdEpoch_nav_aa s strat tok
  change ((stopMintFeePaymentState u aa (u.readSlot unclaimedFeesSlot)).writeSlot unclaimedFeesSlot _).readSlot lastNAVAASlot = _
  rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  simp only [stopMintFeePaymentState]
  rw [huf]
  split
  · rw [mintFeeShares_navAA _ _ _ hn ha', hnav]
  · exact hnav

theorem mintAccounting_navBB (s : ContractState) (strat tok aa : Address)
    (hne : s.thisAddress ≠ aa) (ha : s.readAddrSlot aaTrancheSlot = aa) :
    (stopMintAccountingState s strat tok aa).readSlot lastNAVBBSlot = uaNewNavBB s strat tok := by
  let u := updateAccountingState sdEpoch s strat tok
  have hk := keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
  have hn : u.thisAddress ≠ aa := by rw [hk.this_eq]; exact hne
  have ha' : u.readAddrSlot aaTrancheSlot = aa := by
    change wordToAddress _ = aa
    rw [hk.keys (.addr aaTrancheSlot) trivial]
    exact ha
  have hnav : u.readSlot lastNAVBBSlot = uaNewNavBB s strat tok :=
    updateAccounting_lastNAVBB sdEpoch sdEpoch_nav_bb s strat tok
  change ((stopMintFeePaymentState u aa (u.readSlot unclaimedFeesSlot)).writeSlot unclaimedFeesSlot _).readSlot lastNAVBBSlot = _
  rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  simp only [stopMintFeePaymentState]
  split
  · rw [mintFeeShares_navBB _ _ _ hn ha']
    exact hnav
  · exact hnav

end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
