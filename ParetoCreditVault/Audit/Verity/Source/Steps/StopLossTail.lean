import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossSettlement
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopLossCashTailState (s : ContractState) (strat tok : Address)
    (apr pending pendingFees gross loss : Uint256) : ContractState :=
  stopLossCashAccountingFinishState (stopLossCashFundingState s strat pending pendingFees gross)
    strat tok apr pendingFees gross loss

set_option maxHeartbeats 1500000 in
theorem stopS5_loss_cash_success {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr pending pendingFees expected borrowed gross loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopS5 ctx apr false strat pendingFees expected borrowed gross false pending loss 0 s = .success () t) :
    Jrnl (stopLossCashTailState s strat tok apr pending pendingFees gross loss) t := by
  unfold stopLossCashTailState
  generalize hX : stopLossCashFundingState s strat pending pendingFees gross = X
  rw [stopS5_loss_cash_factor] at h
  peel funded u hfund
  cases funded
  have hj := stopLossCashFunding_success hI hUT hfund
  have hf := stopCashFunding_frame ctx strat pending pendingFees gross
    ⟨s, hI, hI.base.strat_eq.symm⟩ s () u hI hfund
  have hk := (keep_stopLossCashFunding pending pendingFees gross hI hUT).of_jrnl hj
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
  have hout := stopS6_loss_cash_success (href_of_keep href hk) hf.2 hst hc hut h
  rw [hX] at hj
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopLossCashAccountingFinishState_withJ] at hout
  exact hout.of_withJ

theorem stopLossCashTailState_withJ (s : ContractState) e c r (strat tok : Address)
    (apr pending pendingFees gross loss : Uint256) :
    stopLossCashTailState (withJ s e c r) strat tok apr pending pendingFees gross loss =
      withJ (stopLossCashTailState s strat tok apr pending pendingFees gross loss) e c r := by
  unfold stopLossCashTailState
  rw [stopLossCashFundingState_withJ, stopLossCashAccountingFinishState_withJ]

def stopLossMintTailState (s : ContractState) (strat tok aa : Address)
    (apr pending pendingFees gross loss : Uint256) : ContractState :=
  stopLossMintAccountingFinishState (stopLossMintFundingState s strat pending pendingFees gross)
    strat tok aa apr gross loss

set_option maxHeartbeats 1500000 in
theorem stopS5_loss_minted_success {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr pending pendingFees expected borrowed gross loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopS5 ctx apr false strat pendingFees expected borrowed gross true pending loss 0 s = .success () t) :
    Jrnl (stopLossMintTailState s strat tok aa apr pending pendingFees gross loss) t := by
  unfold stopLossMintTailState
  generalize hX : stopLossMintFundingState s strat pending pendingFees gross = X
  rw [stopS5_loss_minted_factor] at h
  peel funded u hfund
  cases funded
  have hj := stopLossMintFunding_success hI hUT hfund
  have hf := stopMintFunding_frame ctx strat pending pendingFees gross
    ⟨s, hI, hI.base.strat_eq.symm⟩ s () u hI hfund
  have hk := (keep_stopLossMintFunding pending pendingFees gross hI hUT).of_jrnl hj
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
  have hout := stopS6_loss_minted_success (href_of_keep href hk) hf.2 hst hc hut h
  rw [hX] at hj
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopLossMintAccountingFinishState_withJ] at hout
  exact hout.of_withJ

theorem stopLossMintTailState_withJ (s : ContractState) e c r (strat tok aa : Address)
    (apr pending pendingFees gross loss : Uint256) :
    stopLossMintTailState (withJ s e c r) strat tok aa apr pending pendingFees gross loss =
      withJ (stopLossMintTailState s strat tok aa apr pending pendingFees gross loss) e c r := by
  unfold stopLossMintTailState
  rw [stopLossMintFundingState_withJ, stopLossMintAccountingFinishState_withJ]

end ParetoCreditVault.Audit.Verity.Source.Steps
