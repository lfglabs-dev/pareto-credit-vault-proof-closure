import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintFunding
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintAccounting
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintFinish
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem keep_stopMintFeeShares (s : ContractState) (aa : Address) (fees : Uint256)
    (hne : s.thisAddress ≠ aa) : AddrKeep s (stopMintFeeSharesState s aa fees) := by
  unfold stopMintFeeSharesState
  dsimp only
  have h1 := keep_stopMintReceiver s (stopFeeReceiverValue s fees)
    (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa hne
  have h2 := keep_mintShares
    (stopMintReceiverState s (stopFeeReceiverValue s fees) (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa)
    aa (s.readAddrSlot IdleCDOEpochVariant._owner.slot)
    (mintedValue (stopMintReceiverState s (stopFeeReceiverValue s fees)
      (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa)
      (EVM.Uint256.sub fees (stopFeeReceiverValue s fees)) aa)
    (EVM.Uint256.sub fees (stopFeeReceiverValue s fees)) (by rw [h1.this_eq]; exact natne hne)
  exact h1.trans (h2.trans (keep_updateSplit _ _))

theorem keep_stopMintFeePayment (s : ContractState) (aa : Address) (fees : Uint256)
    (hne : s.thisAddress ≠ aa) : AddrKeep s (stopMintFeePaymentState s aa fees) := by
  unfold stopMintFeePaymentState
  split
  · exact keep_stopMintFeeShares s aa fees hne
  · exact AddrKeep.refl _

theorem keep_stopMintAccounting (s : ContractState) (strat tok aa : Address)
    (hne : s.thisAddress ≠ aa) : AddrKeep s (stopMintAccountingState s strat tok aa) := by
  unfold stopMintAccountingState
  dsimp only
  generalize hX : updateAccountingState sdEpoch s strat tok = X
  have hk : AddrKeep s X := by rw [← hX]; exact keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
  exact hk.trans ((keep_stopMintFeePayment X aa _ (by rw [hk.this_eq]; exact hne)).trans
    (AddrKeep.writeSlot _ _ _))

set_option maxHeartbeats 1500000 in
theorem stopMintAccounting_frame {strat tok aa : Address} (ctx : Contracts.ExecutableCallContext) :
    Hoare (stopFrm strat tok aa stopKeep) (stopMintAccounting ctx) := by
  unfold stopMintAccounting stopMintFeePayment stopMintFeeShares stopMintReceiver
  repeat' (first
    | exact stop_updateAccounting_frame ctx
    | exact stop_of_cdo (stopEpoch_feeReceiverAmount_frame _ _ _ _)
    | (apply stop_mintSharesAtCurrPrice_frame; assumption)
    | exact stop_owner_frame
    | exact stop_getAARatio_frame ctx true
    | exact stop_updateSplitRatio_frame _
    | (apply stop_writeSlot <;> simp [stopKeep] <;> decide)
    | hoare_jp
    | hoare_step)

theorem stopMintAccountingState_withJ (s : ContractState) e c r (strat tok aa : Address) :
    stopMintAccountingState (withJ s e c r) strat tok aa =
      withJ (stopMintAccountingState s strat tok aa) e c r := by
  unfold stopMintAccountingState
  rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ]
  generalize updateAccountingState sdEpoch s strat tok = X
  simp only [withJ_readSlot, stopMintFeePaymentState_withJ, writeSlot_withJ]

def stopMintAccountingFinishState (s : ContractState) (strat tok aa : Address) (apr gross : Uint256) : ContractState :=
  stopFinishWithDepositState (stopMintAccountingState s strat tok aa) strat apr
    (stopMintNetValue gross ((updateAccountingState sdEpoch s strat tok).readSlot IdleCDOEpochVariant.unclaimedFees.slot)) 0

set_option maxHeartbeats 2000000 in
theorem stopS6_minted_success {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr pendingFees expected borrowed gross : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopS6 ctx apr false strat pendingFees expected borrowed gross true 0 s = .success () t) :
    Jrnl (stopMintAccountingFinishState s strat tok aa apr gross) t := by
  unfold stopMintAccountingFinishState
  generalize hX : stopMintAccountingState s strat tok aa = X
  generalize hF : (updateAccountingState sdEpoch s strat tok).readSlot IdleCDOEpochVariant.unclaimedFees.slot = F
  rw [stopS6_minted_factor] at h
  peel fees u hacct
  obtain ⟨hfees, hj⟩ := stopMintAccounting_success href hI hST hacct
  have hf := stopMintAccounting_frame (strat := strat) (tok := tok) (aa := aa) ctx s fees u hI hacct
  have hk := (keep_stopMintAccounting s strat tok aa hI.this_ne_aa).of_jrnl hj
  have hc : stratTok u strat IdleCreditVault.idleCDO.slot = u.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hut : strat ≠ stratTok u strat IdleCreditVault.underlyingToken.slot := by
    rw [hf.1.tok2]
    exact hUT
  rw [hF] at hfees
  rw [hfees] at h
  have hout := stopS7_minted_success (href_of_keep href hk) hf.2 hc hut h
  rw [hX] at hj
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopFinishWithDepositState_withJ] at hout
  exact hout.of_withJ

theorem keep_stopCollectFullHop {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    AddrKeep s (stopCollectFullHopState s strat) := by
  unfold stopCollectFullHopState
  apply AddrKeep.hop (natne hI.base.this_ne_strat)
  apply keep_stopCollectFull
  change strat.toNat ≠ (stratTok s strat IdleCreditVault.underlyingToken.slot).toNat
  exact natne hUT

theorem keep_stopMintInterest (s : ContractState) (strat : Address) (gross : Uint256)
    (hne : s.thisAddress ≠ strat) : AddrKeep s (stopMintInterestState s strat gross) := by
  unfold stopMintInterestState
  split
  · exact keep_strategyMintHop s strat gross (natne hne)
  · exact AddrKeep.refl _

theorem keep_stopMintFunding {strat tok aa : Address} {s : ContractState}
    (pendingFees gross : Uint256) (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    AddrKeep s (stopMintFundingState s strat pendingFees gross) := by
  have hc := (keep_stopCollectFullHop hI hUT).trans
    (AddrKeep.writeSlot (stopCollectFullHopState s strat) IdleCDOEpochVariant.unclaimedFees.slot
      (EVM.Uint256.add ((stopCollectFullHopState s strat).readSlot IdleCDOEpochVariant.unclaimedFees.slot)
        (stopPerfFeeValue (stopCollectFullHopState s strat) gross pendingFees)))
  unfold stopMintFundingState stopPerfChargeState
  dsimp only
  have hm := keep_stopMintInterest _ strat gross
    (by rw [hc.this_eq]; exact hI.base.this_ne_strat)
  exact hc.trans (hm.trans (AddrKeep.writeSlot _ _ _))

theorem stopMintFunding_frame {strat tok aa : Address} (ctx : Contracts.ExecutableCallContext)
    (strat0 : Address) (pending pendingFees gross : Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ strat0 = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep) (stopMintFunding ctx strat0 pending pendingFees gross) := by
  unfold stopMintFunding stopMintInterest
  refine Hoare.bind' (stop_collect_frame ctx pending strat0 ha) (fun _ => ?_)
  refine Hoare.bind' (stopPerfCharge_frame gross pendingFees) (fun _ => ?_)
  repeat' (first
    | (apply stop_mintStrategy_frame; exact ha)
    | (apply stop_writeSlot <;> simp [stopKeep] <;> decide)
    | hoare_jp
    | hoare_step)

theorem stopCollectFullHopState_withJ (s : ContractState) e c r (strat : Address) :
    stopCollectFullHopState (withJ s e c r) strat = withJ (stopCollectFullHopState s strat) e c r := by
  unfold stopCollectFullHopState
  apply hopEffect_withJ
  intro X e c r
  unfold stopCollectFullState
  simp only [withJ_readSlot, writeSlot_withJ, withJ_readAddrSlot, withJ_thisAddress]
  split
  · exact hopEffect_withJ (fun X e c r => erc20TransferFromState_withJ X e c r _ _ _) _ _ _ _ _
  · rfl

theorem stopMintFundingState_withJ (s : ContractState) e c r (strat : Address)
    (pendingFees gross : Uint256) :
    stopMintFundingState (withJ s e c r) strat pendingFees gross =
      withJ (stopMintFundingState s strat pendingFees gross) e c r := by
  unfold stopMintFundingState
  dsimp only
  rw [stopCollectFullHopState_withJ, stopPerfChargeState_withJ, stopMintInterestState_withJ]
  simp only [withJ_readSlot, writeSlot_withJ]

theorem stopMintAccountingFinishState_withJ (s : ContractState) e c r (strat tok aa : Address)
    (apr gross : Uint256) :
    stopMintAccountingFinishState (withJ s e c r) strat tok aa apr gross =
      withJ (stopMintAccountingFinishState s strat tok aa apr gross) e c r := by
  unfold stopMintAccountingFinishState
  rw [stopMintAccountingState_withJ, updateAccountingState_withJ sdEpoch sdEpoch_withJ,
    withJ_readSlot, stopFinishWithDepositState_withJ]

def stopMintTailState (s : ContractState) (strat tok aa : Address) (apr pendingFees gross : Uint256) : ContractState :=
  stopMintAccountingFinishState (stopMintFundingState s strat pendingFees gross) strat tok aa apr gross

set_option maxHeartbeats 2000000 in
theorem stopS5_minted_success {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr pendingFees expected borrowed gross : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopS5 ctx apr false strat pendingFees expected borrowed gross true
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 0 s = .success () t) :
    Jrnl (stopMintTailState s strat tok aa apr pendingFees gross) t := by
  unfold stopMintTailState
  generalize hX : stopMintFundingState s strat pendingFees gross = X
  rw [stopS5_minted_factor] at h
  peel funded u hfund
  cases funded
  have hj := stopMintFunding_success hI hUT hfund
  have hf := stopMintFunding_frame ctx strat
    (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees gross
    ⟨s, hI, hI.base.strat_eq.symm⟩ s () u hI hfund
  have hk := (keep_stopMintFunding pendingFees gross hI hUT).of_jrnl hj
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
  have hout := stopS6_minted_success (href_of_keep href hk) hf.2 hst hc hut h
  rw [hX] at hj
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopMintAccountingFinishState_withJ] at hout
  exact hout.of_withJ

end ParetoCreditVault.Audit.Verity.Source.Steps


