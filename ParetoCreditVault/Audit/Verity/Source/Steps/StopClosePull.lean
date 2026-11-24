import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseEntry
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.StepsCdo ParetoCreditVault.Audit.Verity.Source.Strategy

/-- On a successful borrower pull, the generated try/catch runs S5 on its post-state. -/
theorem stopS4_close_pull_success {ctx : Contracts.ExecutableCallContext}
    {apr pendingFees expected borrowed gross amount pending toPull : Uint256} {strat : Address}
    {s u t : ContractState}
    (hp : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx toPull) s = .success () u)
    (h : stopS4 ctx apr true strat pendingFees expected borrowed gross false amount pending 0 0 toPull s =
      .success () t) :
    stopS5 ctx apr true strat pendingFees expected borrowed gross false pending 0 0 u = .success () t := by
  unfold stopS4 at h
  rcases tryWith_success.mp h with ⟨v, w, hw, ht⟩ | ⟨msg, w, hw, ht⟩
  · rw [hp] at hw
    cases hw
    exact ht
  · rw [hp] at hw
    contradiction

/-- The non-programmable pre-pull stage computes exactly expected plus pending funding. -/
theorem stopS3_close_pb0_success {ctx : Contracts.ExecutableCallContext}
    {apr pendingFees expected borrowed gross amount pending : Uint256} {strat : Address}
    {s t : ContractState}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (h : stopS3 ctx apr true strat pendingFees expected borrowed gross false amount pending 0 s = .success () t) :
    stopS4 ctx apr true strat pendingFees expected borrowed gross false amount pending 0 0
      (EVM.Uint256.add amount pending) s = .success () t := by
  unfold stopS3 at h
  peel pb s1 hread
  obtain ⟨hv, hs1⟩ := getStorage_inv hread
  subst s1
  subst pb
  simp only [hpb, bne_self_eq_false, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel toPull u hadd
  obtain ⟨ha, hu⟩ := addU_success.mp hadd
  subst u
  have hv := request_add_value ha
  subst toPull
  simpa only [bne_self_eq_false, Bool.false_eq_true, if_false] using h

theorem stopCloseTailState_withJ (s : ContractState) e c r (strat tok : Address)
    (apr pendingFees borrowed gross : Uint256) :
    stopCloseTailState (withJ s e c r) strat tok apr pendingFees borrowed gross =
      withJ (stopCloseTailState s strat tok apr pendingFees borrowed gross) e c r := by
  unfold stopCloseTailState stopCloseSettlementState stopCloseFundingState
    stopCashPayState stopCollectFullHopState
  rw [hopEffect_withJ (fun X e c r => by
    unfold stopCollectFullState
    simp only [withJ_readSlot, writeSlot_withJ, withJ_readAddrSlot, withJ_thisAddress]
    split
    · exact hopEffect_withJ (fun X e c r => erc20TransferFromState_withJ X e c r _ _ _) _ _ _ _ _
    · rfl)]
  simp only [stopTransferFeeState_withJ, underlyingsToState_withJ, stopPerfChargeState_withJ, stopCashAccountingState_withJ,
    stopCashFees_withJ, stopCloseFinishState_withJ]

def stopPulledCloseState (s : ContractState) (strat tok : Address)
    (apr pendingFees borrowed gross amount : Uint256) : ContractState :=
  stopCloseTailState (stopPullState s strat amount) strat tok apr pendingFees borrowed gross

set_option maxHeartbeats 2000000 in
theorem stopS3_close_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross amount : Uint256}
    {s u t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hp : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx
      (EVM.Uint256.add amount
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) s = .success () u)
    (h : stopS3 ctx apr true strat pendingFees expected borrowed gross false amount
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 s = .success () t) :
    Jrnl (stopPulledCloseState s strat tok apr pendingFees borrowed gross
      (EVM.Uint256.add amount
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) t := by
  have h4 := stopS3_close_pb0_success hI.base.pb0 h
  have h5 := stopS4_close_pull_success hp h4
  have hj := stopPull_success hI hp
  have hk := (keep_stopPull _ hI).of_jrnl hj
  have hf := stop_selfCall (stop_getFunds_frame ctx _) s () u hI hp
  have hc : stratTok u strat IdleCreditVault.idleCDO.slot = u.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hut : strat ≠ stratTok u strat IdleCreditVault.underlyingToken.slot := by
    rw [hf.1.tok2]
    exact hUT
  have hst : u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat :=
    (hf.1.addr_eq _).trans hST
  have hpending : u.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    obtain ⟨e, c, r, hu⟩ := hj.exists'
    rw [hu, withJ_storageWords]
    exact stopPull_pending _ hI
  rw [← hpending] at h5
  have hout := stopS5_close_success (href_of_keep href hk) hf.2 hst hc hut h5
  unfold stopPulledCloseState
  generalize hX : stopPullState s strat
    (EVM.Uint256.add amount
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))) = X
  rw [hX] at hj
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopCloseTailState_withJ] at hout
  exact hout.of_withJ

end ParetoCreditVault.Audit.Verity.Source.Steps
