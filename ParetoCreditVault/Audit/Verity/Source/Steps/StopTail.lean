import ParetoCreditVault.Audit.Verity.Source.Steps.StopFinish
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

set_option maxHeartbeats 2000000 in
theorem stopS7_cash_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross fees : Uint256}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopS7 ctx apr false strat pendingFees expected borrowed gross false 0 fees s = .success () t) :
    Jrnl (stopCashFinishState s strat apr (stopCashNetValue gross pendingFees fees)) t := by
  rw [stopS7_cash_factor] at h
  peel result u hnet
  obtain ⟨hr, hu⟩ := stopCashNet_success hnet
  subst u
  subst result
  exact stopCashFinish_success href hI hC hUT h

theorem stopCashFinishState_withJ (s : ContractState) e c r (strat : Address)
    (apr netInterest : Uint256) :
    stopCashFinishState (withJ s e c r) strat apr netInterest =
      withJ (stopCashFinishState s strat apr netInterest) e c r := by
  unfold stopCashFinishState
  simp only [writeSlot_withJ, stopStrategyDepositState_withJ]
  generalize stopStrategyDepositState (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest)
    strat netInterest = u
  have hv : strategyUnscaledAprValue (withJ u e c r) strat = strategyUnscaledAprValue u strat := rfl
  simp only [hv, stopSetScaledAprState_withJ, stopCashFlagsState_withJ]

theorem stopCashSettlement_frame {strat tok aa : Address} (ctx : Contracts.ExecutableCallContext)
    (strategy : Address) (pending pendingFees gross : Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ strategy = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep) (stopCashSettlement ctx strategy pending pendingFees gross) := by
  unfold stopCashSettlement stopCashAccounting stopCashAvailability
  refine Hoare.bind' (stopCashFunding_frame ctx strategy pending pendingFees gross ha) (fun _ => ?_)
  repeat' (first
    | exact stop_updateAccounting_frame ctx
    | exact stop_transferFeeUnderlyings_frame ctx _
    | (apply stop_writeSlot <;> simp [stopKeep] <;> decide)
    | hoare_jp
    | hoare_step)



theorem keep_stopTransferFee (s : ContractState) (amount : Uint256)
    (hne : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat) :
    AddrKeep s (stopTransferFeeState s amount) := by
  unfold stopTransferFeeState
  dsimp only
  have h1 := keep_underlyingsTo s (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot)
    (stopFeeReceiverValue s amount) hne
  exact h1.trans (keep_underlyingsTo _ _ _ (by
    rw [h1.this_eq]
    have ha := h1.keys (.addr tokenAddrSlot) trivial
    change s.thisAddress.toNat ≠ (wordToAddress _).toNat
    rw [ha]
    exact hne))

theorem keep_stopCollectFull (s : ContractState)
    (hne : s.thisAddress.toNat ≠ (s.readAddrSlot IdleCreditVault.underlyingToken.slot).toNat) :
    AddrKeep s (stopCollectFullState s) := by
  unfold stopCollectFullState
  dsimp only
  split
  · exact (AddrKeep.writeSlot _ _ _).trans
      (AddrKeep.hop hne (keep_erc20TransferFrom _ _ _ _))
  · exact AddrKeep.writeSlot _ _ _

theorem keep_stopCashPay {strat tok aa : Address} {s : ContractState} (pendingFees : Uint256)
    (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    AddrKeep s (stopCashPayState s strat pendingFees) := by
  have hc : AddrKeep s (stopCollectFullHopState s strat) := by
    unfold stopCollectFullHopState
    apply AddrKeep.hop (natne hI.base.this_ne_strat)
    apply keep_stopCollectFull
    change strat.toNat ≠ (stratTok s strat IdleCreditVault.underlyingToken.slot).toNat
    exact natne hUT
  unfold stopCashPayState
  exact hc.trans (keep_stopTransferFee _ _ (by
    rw [hc.this_eq]
    have ha := hc.keys (.addr tokenAddrSlot) trivial
    change s.thisAddress.toNat ≠ (wordToAddress _).toNat
    rw [ha]
    change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
    rw [hI.base.tok_eq]
    exact natne hI.base.this_ne_tok))

theorem keep_stopCashFunding {strat tok aa : Address} {s : ContractState} (pendingFees gross : Uint256)
    (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    AddrKeep s (stopCashFundingState s strat pendingFees gross) := by
  unfold stopCashFundingState stopPerfChargeState
  exact (keep_stopCashPay pendingFees hI hUT).trans (AddrKeep.writeSlot _ _ _)

theorem keep_stopCashAccounting (s : ContractState) (strat tok : Address)
    (gross pendingFees : Uint256)
    (hne : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat) :
    AddrKeep s (stopCashAccountingState s strat tok gross pendingFees) := by
  unfold stopCashAccountingState
  dsimp only
  generalize hX : updateAccountingState sdEpoch s strat tok = X
  have hx : AddrKeep s X := by
    rw [← hX]
    exact keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
  have hf := keep_stopTransferFee X (stopCashFees s strat tok gross pendingFees) (by
    rw [hx.this_eq]
    have ha := hx.keys (.addr tokenAddrSlot) trivial
    change s.thisAddress.toNat ≠ (wordToAddress _).toNat
    rw [ha]
    exact hne)
  exact hx.trans (hf.trans (AddrKeep.writeSlot _ _ _))

theorem keep_stopCashSettlement {strat tok aa : Address} {s : ContractState}
    (pendingFees gross : Uint256) (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    AddrKeep s (stopCashSettlementState s strat tok pendingFees gross) := by
  have hf := keep_stopCashFunding pendingFees gross hI hUT
  unfold stopCashSettlementState
  exact hf.trans (keep_stopCashAccounting _ strat tok gross pendingFees (by
    rw [hf.this_eq]
    have ha := hf.keys (.addr tokenAddrSlot) trivial
    change s.thisAddress.toNat ≠ (wordToAddress _).toNat
    rw [ha]
    change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
    rw [hI.base.tok_eq]
    exact natne hI.base.this_ne_tok))

/-- Complete storage effect from the cash funding point through the end of stop. -/
def stopCashTailState (s : ContractState) (strat tok : Address)
    (apr pendingFees gross : Uint256) : ContractState :=
  let settled := stopCashSettlementState s strat tok pendingFees gross
  let fees := stopCashFees (stopCashFundingState s strat pendingFees gross) strat tok gross pendingFees
  stopCashFinishState settled strat apr (stopCashNetValue gross pendingFees fees)

set_option maxHeartbeats 2500000 in
theorem stopS5_cash_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross : Uint256}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopS5 ctx apr false strat pendingFees expected borrowed gross false
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 0 s = .success () t) :
    Jrnl (stopCashTailState s strat tok apr pendingFees gross) t := by
  unfold stopCashTailState
  dsimp only
  generalize hX : stopCashSettlementState s strat tok pendingFees gross = X
  generalize hF : stopCashFees (stopCashFundingState s strat pendingFees gross) strat tok gross pendingFees = F
  rw [stopS5_cash_settlement_factor] at h
  peel fees u hsettle
  obtain ⟨hfees, hj⟩ := stopCashSettlement_success href hI hST hUT hsettle
  rw [hF] at hfees
  subst fees
  have hf := stopCashSettlement_frame ctx strat
    (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees gross
    ⟨s, hI, hI.base.strat_eq.symm⟩ s F u hI hsettle
  have hk := (keep_stopCashSettlement pendingFees gross hI hUT).of_jrnl hj
  have hcu : stratTok u strat IdleCreditVault.idleCDO.slot = u.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hutu : strat ≠ stratTok u strat IdleCreditVault.underlyingToken.slot := by
    rw [hf.1.tok2]
    exact hUT
  have hout := stopS7_cash_success (href_of_keep href hk) hf.2 hcu hutu h
  rw [hX] at hj
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopCashFinishState_withJ] at hout
  exact hout.of_withJ

end ParetoCreditVault.Audit.Verity.Source.Steps
