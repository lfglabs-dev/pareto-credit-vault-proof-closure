import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossCollect
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopLossCashPayState (s : ContractState) (strat : Address) (pending pendingFees : Uint256) : ContractState :=
  stopTransferFeeState (stopLossCollectHopState s strat pending) pendingFees

def stopLossCashFundingState (s : ContractState) (strat : Address)
    (pending pendingFees gross : Uint256) : ContractState :=
  stopPerfChargeState (stopLossCashPayState s strat pending pendingFees) gross pendingFees

def stopLossMintFundingState (s : ContractState) (strat : Address) (pending pendingFees gross : Uint256) : ContractState :=
  let collected := stopPerfChargeState (stopLossCollectHopState s strat pending) gross pendingFees
  let minted := stopMintInterestState collected strat gross
  minted.writeSlot IdleCDOEpochVariant.unclaimedFees.slot
    (EVM.Uint256.add (minted.readSlot IdleCDOEpochVariant.unclaimedFees.slot) pendingFees)

set_option maxHeartbeats 1500000 in
theorem stopLossCashPay_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {s t : ContractState} {pending pendingFees : Uint256}
    (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopCashPay ctx strat
      pending pendingFees s =
      .success () t) : Jrnl (stopLossCashPayState s strat pending pendingFees) t := by
  unfold stopCashPay at h
  peel ignored u hc
  cases ignored
  have hf := stop_collect_frame ctx
    pending strat
    ⟨s, hI, hI.base.strat_eq.symm⟩ s () u hI hc
  have hj := stopLossCollectHop_success hI hUT hc
  have hx := stopTransferFee_success hf.2 h
  obtain ⟨e, c, r, heq⟩ := hj.exists'
  rw [heq] at hx
  unfold stopTransferFeeState at hx
  simp only [stopFeeReceiverValue, withJ_readSlot, withJ_readAddrSlot,
    underlyingsToState_withJ] at hx
  exact hx.of_withJ

theorem stopLossCashFunding_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {s t : ContractState} {pending pendingFees gross : Uint256}
    (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopCashFunding ctx strat
      pending pendingFees gross s =
      .success () t) : Jrnl (stopLossCashFundingState s strat pending pendingFees gross) t := by
  unfold stopCashFunding at h
  peel ignored u hpay
  cases ignored
  exact stopPerfCharge_jrnl (stopLossCashPay_success hI hUT hpay) h

set_option maxHeartbeats 1500000 in
theorem stopLossMintFunding_success {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {pending pendingFees gross : Uint256} {s t : ContractState} (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopMintFunding ctx strat
      pending pendingFees gross s =
      .success () t) : Jrnl (stopLossMintFundingState s strat pending pendingFees gross) t := by
  unfold stopLossMintFundingState
  dsimp only
  generalize hX : stopPerfChargeState (stopLossCollectHopState s strat pending) gross pendingFees = X
  generalize hY : stopMintInterestState X strat gross = Y
  unfold stopMintFunding at h
  peel collected v0 hcollect
  cases collected
  have hj0 := stopLossCollectHop_success hI hUT hcollect
  have hf0 := stop_collect_frame ctx
    pending strat
    ⟨s, hI, hI.base.strat_eq.symm⟩ s () v0 hI hcollect
  peel charged v hcharge
  cases charged
  have hj := stopPerfCharge_jrnl hj0 hcharge
  have hf := stopPerfCharge_frame (strat := strat) (tok := tok) (aa := aa) gross pendingFees
    v0 () v hf0.2 hcharge
  peel minted u hmint
  cases minted
  have hjm := stopMintInterest_success hf.2 hmint
  rw [hX] at hj
  obtain ⟨e, c, r, hv⟩ := hj.exists'
  rw [hv, stopMintInterestState_withJ, hY] at hjm
  have hju : Jrnl Y u := hjm.of_withJ
  peel fees v1 hfees
  obtain ⟨hfval, hv1⟩ := getStorage_inv hfees
  subst v1
  have hfeesval : fees = Y.readSlot IdleCDOEpochVariant.unclaimedFees.slot :=
    hfval.trans (stopJrnl_readSlot hju _)
  rw [hfeesval] at h
  peel total v2 htotal
  obtain ⟨ha, hv2⟩ := addU_success.mp htotal
  subst v2
  have htotalval := request_add_value ha
  have ht := setStorage_inv h
  subst t
  rw [htotalval]
  exact hju.write _ _

theorem stopLossCashFundingState_withJ (s : ContractState) e c r (strat : Address)
    (pending pendingFees gross : Uint256) :
    stopLossCashFundingState (withJ s e c r) strat pending pendingFees gross =
      withJ (stopLossCashFundingState s strat pending pendingFees gross) e c r := by
  unfold stopLossCashFundingState stopLossCashPayState
  rw [stopLossCollectHopState_withJ, stopTransferFeeState_withJ, stopPerfChargeState_withJ]

theorem stopLossMintFundingState_withJ (s : ContractState) e c r (strat : Address)
    (pending pendingFees gross : Uint256) :
    stopLossMintFundingState (withJ s e c r) strat pending pendingFees gross =
      withJ (stopLossMintFundingState s strat pending pendingFees gross) e c r := by
  unfold stopLossMintFundingState
  dsimp only
  rw [stopLossCollectHopState_withJ, stopPerfChargeState_withJ, stopMintInterestState_withJ]
  simp only [withJ_readSlot, writeSlot_withJ]

theorem keep_stopLossCashFunding {strat tok aa : Address} {s : ContractState}
    (pending pendingFees gross : Uint256)
    (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    AddrKeep s (stopLossCashFundingState s strat pending pendingFees gross) := by
  have hc := keep_stopLossCollectHop pending hI hUT
  unfold stopLossCashFundingState stopPerfChargeState stopLossCashPayState
  refine AddrKeep.trans ?_ (AddrKeep.writeSlot _ _ _)
  exact hc.trans (keep_stopTransferFee _ _ (by
    rw [hc.this_eq]
    have ha := hc.keys (.addr tokenAddrSlot) trivial
    change s.thisAddress.toNat ≠ (wordToAddress _).toNat
    rw [ha]
    change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
    rw [hI.base.tok_eq]
    exact natne hI.base.this_ne_tok))

theorem keep_stopLossMintFunding {strat tok aa : Address} {s : ContractState}
    (pending pendingFees gross : Uint256) (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    AddrKeep s (stopLossMintFundingState s strat pending pendingFees gross) := by
  have hc := (keep_stopLossCollectHop pending hI hUT).trans (AddrKeep.writeSlot _
    IdleCDOEpochVariant.unclaimedFees.slot
    (EVM.Uint256.add ((stopLossCollectHopState s strat pending).readSlot IdleCDOEpochVariant.unclaimedFees.slot)
      (stopPerfFeeValue (stopLossCollectHopState s strat pending) gross pendingFees)))
  unfold stopLossMintFundingState stopPerfChargeState
  dsimp only
  have hm := keep_stopMintInterest _ strat gross
    (by rw [hc.this_eq]; exact hI.base.this_ne_strat)
  exact hc.trans (hm.trans (AddrKeep.writeSlot _ _ _))

end ParetoCreditVault.Audit.Verity.Source.Steps
