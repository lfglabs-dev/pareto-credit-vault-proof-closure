import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseFunding
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopCloseSettlement (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (pending pendingFees borrowed gross : Uint256) : Contract Uint256 := do
  stopCloseFunding ctx strat pending pendingFees borrowed gross
  stopCashAccounting ctx gross pendingFees

def stopCloseSettlementState (s : ContractState) (strat tok : Address)
    (pendingFees borrowed gross : Uint256) : ContractState :=
  stopCashAccountingState (stopCloseFundingState s strat pendingFees borrowed gross) strat tok gross pendingFees

set_option maxHeartbeats 1000000 in
theorem stopS5_close_settlement_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross pending : Uint256) :
    stopS5 ctx apr true strat pendingFees expected borrowed gross false pending 0 0 =
      (stopCloseSettlement ctx strat pending pendingFees borrowed gross >>= fun fees =>
        stopS7 ctx apr true strat pendingFees expected borrowed gross false 0 fees) := by
  rw [stopS5_close_factor]
  simp only [stopS6_close_factor, stopCloseSettlement, bind_assoc_c]

set_option maxHeartbeats 1000000 in
theorem stopCloseSettlement_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {pendingFees borrowed gross : Uint256} {s t : ContractState} {fees : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopCloseSettlement ctx strat
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees borrowed gross s =
      .success fees t) :
    fees = stopCashFees (stopCloseFundingState s strat pendingFees borrowed gross) strat tok gross pendingFees ∧
      Jrnl (stopCloseSettlementState s strat tok pendingFees borrowed gross) t := by
  unfold stopCloseSettlement at h
  peel ignored u hfunding
  cases ignored
  have hj := stopCloseFunding_success hI hUT hfunding
  have hf := stopCloseFunding_frame ctx strat
    (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees borrowed gross
    ⟨s, hI, hI.base.strat_eq.symm⟩ s () u hI hfunding
  have href' : RefinesPareto ctx u.thisAddress strat tok := by
    rw [hf.1.this_eq]
    exact href
  have hST' : u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat :=
    (hf.1.addr_eq _).trans hST
  obtain ⟨hfees, hout⟩ := stopCashAccounting_success href' hf.2 hST' h
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopCashFees_withJ] at hfees
  rw [hu, stopCashAccountingState_withJ] at hout
  exact ⟨hfees, hout.of_withJ⟩

theorem stopCloseSettlement_frame {strat tok aa : Address} (ctx : Contracts.ExecutableCallContext)
    (strategy : Address) (pending pendingFees borrowed gross : Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ strategy = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep) (stopCloseSettlement ctx strategy pending pendingFees borrowed gross) := by
  unfold stopCloseSettlement stopCashAccounting stopCashAvailability
  refine Hoare.bind' (stopCloseFunding_frame ctx strategy pending pendingFees borrowed gross ha) (fun _ => ?_)
  repeat' (first
    | exact stop_updateAccounting_frame ctx
    | exact stop_transferFeeUnderlyings_frame ctx _
    | (apply stop_writeSlot <;> simp [stopKeep] <;> decide)
    | hoare_jp
    | hoare_step)

theorem keep_stopCloseFunding {strat tok aa : Address} {s : ContractState}
    (pendingFees borrowed gross : Uint256) (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    AddrKeep s (stopCloseFundingState s strat pendingFees borrowed gross) := by
  have hf := keep_stopCashPay pendingFees hI hUT
  unfold stopCloseFundingState stopPerfChargeState
  refine AddrKeep.trans ?_ (AddrKeep.writeSlot _ _ _)
  exact hf.trans (keep_underlyingsTo _ strat borrowed (by
    rw [hf.this_eq]
    have ha := hf.keys (.addr tokenAddrSlot) trivial
    change s.thisAddress.toNat ≠ (wordToAddress _).toNat
    rw [ha]
    change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
    rw [hI.base.tok_eq]
    exact natne hI.base.this_ne_tok))

theorem keep_stopCloseSettlement {strat tok aa : Address} {s : ContractState}
    (pendingFees borrowed gross : Uint256) (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    AddrKeep s (stopCloseSettlementState s strat tok pendingFees borrowed gross) := by
  have hf := keep_stopCloseFunding pendingFees borrowed gross hI hUT
  unfold stopCloseSettlementState
  exact hf.trans (keep_stopCashAccounting _ strat tok gross pendingFees (by
    rw [hf.this_eq]
    have ha := hf.keys (.addr tokenAddrSlot) trivial
    change s.thisAddress.toNat ≠ (wordToAddress _).toNat
    rw [ha]
    change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
    rw [hI.base.tok_eq]
    exact natne hI.base.this_ne_tok))

/-- Complete storage effect from the close funding point through the end of stop. -/
def stopCloseTailState (s : ContractState) (strat tok : Address)
    (apr pendingFees borrowed gross : Uint256) : ContractState :=
  let settled := stopCloseSettlementState s strat tok pendingFees borrowed gross
  let fees := stopCashFees (stopCloseFundingState s strat pendingFees borrowed gross) strat tok gross pendingFees
  stopCloseFinishState settled strat apr (stopCashNetValue gross pendingFees fees) (stopCashNetValue gross pendingFees fees)

set_option maxHeartbeats 2500000 in
theorem stopS5_close_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross : Uint256}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopS5 ctx apr true strat pendingFees expected borrowed gross false
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 0 s = .success () t) :
    Jrnl (stopCloseTailState s strat tok apr pendingFees borrowed gross) t := by
  unfold stopCloseTailState
  dsimp only
  generalize hX : stopCloseSettlementState s strat tok pendingFees borrowed gross = X
  generalize hF : stopCashFees (stopCloseFundingState s strat pendingFees borrowed gross) strat tok gross pendingFees = F
  rw [stopS5_close_settlement_factor] at h
  peel fees u hsettle
  obtain ⟨hfees, hj⟩ := stopCloseSettlement_success href hI hST hUT hsettle
  rw [hF] at hfees
  subst fees
  have hf := stopCloseSettlement_frame ctx strat
    (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees borrowed gross
    ⟨s, hI, hI.base.strat_eq.symm⟩ s F u hI hsettle
  have hk := (keep_stopCloseSettlement pendingFees borrowed gross hI hUT).of_jrnl hj
  have hcu : stratTok u strat IdleCreditVault.idleCDO.slot = u.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hutu : strat ≠ stratTok u strat IdleCreditVault.underlyingToken.slot := by
    rw [hf.1.tok2]
    exact hUT
  have hout := stopS7_close_success (href_of_keep href hk) hf.2 hcu hutu h
  rw [hX] at hj
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopCloseFinishState_withJ] at hout
  exact hout.of_withJ

end ParetoCreditVault.Audit.Verity.Source.Steps
