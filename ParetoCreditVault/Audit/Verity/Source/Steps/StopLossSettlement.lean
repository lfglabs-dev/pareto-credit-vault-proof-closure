import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossFunding
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossFinish
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo
theorem stopS5_loss_cash_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross pending loss : Uint256) :
    stopS5 ctx apr false strat pendingFees expected borrowed gross false pending loss 0 =
      (stopCashFunding ctx strat pending pendingFees gross >>= fun _ =>
        stopS6 ctx apr false strat pendingFees expected borrowed gross false loss) := by
  simp only [stopS5, stopCashFunding, stopCashPay, stopPerfCharge, Bool.false_and, Bool.false_eq_true,
    if_false, pure_bind_c, bind_assoc_c]


theorem stopS6_loss_cash_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross loss : Uint256) :
    stopS6 ctx apr false strat pendingFees expected borrowed gross false loss =
      (stopCashAccounting ctx gross pendingFees >>= fun fees =>
        stopS7 ctx apr false strat pendingFees expected borrowed gross false loss fees) := by
  simp only [stopS6, stopCashAccounting, stopCashAvailability, Bool.false_eq_true, if_false,
    pure_bind_c, bind_assoc_c, ite_bind_c]
  congr 1
  funext accounting
  congr 1
  funext initialFees
  by_cases hgt : gross > pendingFees
  · simp only [if_pos hgt]
    congr 1
    funext available
    by_cases hcap : initialFees > available
    · simp only [if_pos hcap]
    · simp only [if_neg hcap]
  · simp only [if_neg hgt]
    by_cases hcap : initialFees > 0
    · simp only [if_pos hcap]
    · simp only [if_neg hcap]


theorem stopS5_loss_minted_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross pending loss : Uint256) :
    stopS5 ctx apr false strat pendingFees expected borrowed gross true pending loss 0 =
      (stopMintFunding ctx strat pending pendingFees gross >>= fun _ =>
        stopS6 ctx apr false strat pendingFees expected borrowed gross true loss) := by
  simp only [stopS5, stopMintFunding, stopMintInterest, stopPerfCharge, Bool.false_eq_true,
    Bool.true_and, bne_self_eq_false, if_false, if_true, pure_bind_c, bind_assoc_c, ite_bind_c]

theorem stopS6_loss_minted_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross loss : Uint256) :
    stopS6 ctx apr false strat pendingFees expected borrowed gross true loss =
      (stopMintAccounting ctx >>= fun fees => stopS7 ctx apr false strat pendingFees expected borrowed gross true loss fees) := by
  simp only [stopS6, stopMintAccounting, stopMintFeePayment, stopMintFeeShares, stopMintReceiver,
    if_true, pure_bind_c, bind_assoc_c, ite_bind_c]


def stopLossCashAccountingFinishState (s : ContractState) (strat tok : Address)
    (apr pendingFees gross loss : Uint256) : ContractState :=
  stopLossCashFinishState (stopCashAccountingState s strat tok gross pendingFees) strat tok apr gross pendingFees
    (stopCashFees s strat tok gross pendingFees) loss

def stopLossMintAccountingFinishState (s : ContractState) (strat tok aa : Address)
    (apr gross loss : Uint256) : ContractState :=
  stopLossMintFinishState (stopMintAccountingState s strat tok aa) strat tok apr gross
    ((updateAccountingState sdEpoch s strat tok).readSlot IdleCDOEpochVariant.unclaimedFees.slot) loss

theorem stopLossCashFinishState_withJ (s : ContractState) e c r (strat tok : Address)
    (apr gross pendingFees fees loss : Uint256) :
    stopLossCashFinishState (withJ s e c r) strat tok apr gross pendingFees fees loss =
      withJ (stopLossCashFinishState s strat tok apr gross pendingFees fees loss) e c r := by
  unfold stopLossCashFinishState
  rw [stopFinishWithDepositState_withJ, stopLossFinalState_withJ]

theorem stopLossMintFinishState_withJ (s : ContractState) e c r (strat tok : Address)
    (apr gross fees loss : Uint256) :
    stopLossMintFinishState (withJ s e c r) strat tok apr gross fees loss =
      withJ (stopLossMintFinishState s strat tok apr gross fees loss) e c r := by
  unfold stopLossMintFinishState
  rw [stopFinishWithDepositState_withJ, stopLossFinalState_withJ]

theorem stopLossCashAccounting_frame {strat tok aa : Address} (ctx : Contracts.ExecutableCallContext)
    (gross pendingFees : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep) (stopCashAccounting ctx gross pendingFees) := by
  unfold stopCashAccounting stopCashAvailability
  repeat' (first
    | exact stop_updateAccounting_frame ctx
    | exact stop_transferFeeUnderlyings_frame ctx _
    | (apply stop_writeSlot <;> simp [stopKeep] <;> decide)
    | hoare_jp
    | hoare_step)

set_option maxHeartbeats 1500000 in
theorem stopS6_loss_cash_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopS6 ctx apr false strat pendingFees expected borrowed gross false loss s = .success () t) :
    Jrnl (stopLossCashAccountingFinishState s strat tok apr pendingFees gross loss) t := by
  unfold stopLossCashAccountingFinishState
  generalize hX : stopCashAccountingState s strat tok gross pendingFees = X
  generalize hF : stopCashFees s strat tok gross pendingFees = F
  rw [stopS6_loss_cash_factor] at h
  peel fees u hacct
  obtain ⟨hfees, hj⟩ := stopCashAccounting_success href hI hST hacct
  have hf := stopLossCashAccounting_frame (strat := strat) (tok := tok) (aa := aa) ctx gross pendingFees s fees u hI hacct
  have hk := (keep_stopCashAccounting s strat tok gross pendingFees (by
    change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
    rw [hI.base.tok_eq]
    exact natne hI.base.this_ne_tok)).of_jrnl hj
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
  rw [hF] at hfees
  rw [hfees] at h
  have hout := stopS7_loss_cash_success (href_of_keep href hk) hf.2 hc hut hst h
  rw [hX] at hj
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopLossCashFinishState_withJ] at hout
  exact hout.of_withJ

set_option maxHeartbeats 1500000 in
theorem stopS6_loss_minted_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopS6 ctx apr false strat pendingFees expected borrowed gross true loss s = .success () t) :
    Jrnl (stopLossMintAccountingFinishState s strat tok aa apr gross loss) t := by
  unfold stopLossMintAccountingFinishState
  generalize hX : stopMintAccountingState s strat tok aa = X
  generalize hF : (updateAccountingState sdEpoch s strat tok).readSlot IdleCDOEpochVariant.unclaimedFees.slot = F
  rw [stopS6_loss_minted_factor] at h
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
  have hst : u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat :=
    (hf.1.addr_eq _).trans hST
  rw [hF] at hfees
  rw [hfees] at h
  have hout := stopS7_loss_minted_success (href_of_keep href hk) hf.2 hc hut hst h
  rw [hX] at hj
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopLossMintFinishState_withJ] at hout
  exact hout.of_withJ

theorem stopLossCashAccountingFinishState_withJ (s : ContractState) e c r (strat tok : Address)
    (apr pendingFees gross loss : Uint256) :
    stopLossCashAccountingFinishState (withJ s e c r) strat tok apr pendingFees gross loss =
      withJ (stopLossCashAccountingFinishState s strat tok apr pendingFees gross loss) e c r := by
  unfold stopLossCashAccountingFinishState
  rw [stopCashAccountingState_withJ, stopCashFees_withJ, stopLossCashFinishState_withJ]

theorem stopLossMintAccountingFinishState_withJ (s : ContractState) e c r (strat tok aa : Address)
    (apr gross loss : Uint256) :
    stopLossMintAccountingFinishState (withJ s e c r) strat tok aa apr gross loss =
      withJ (stopLossMintAccountingFinishState s strat tok aa apr gross loss) e c r := by
  unfold stopLossMintAccountingFinishState
  rw [stopMintAccountingState_withJ, updateAccountingState_withJ sdEpoch sdEpoch_withJ,
    withJ_readSlot, stopLossMintFinishState_withJ]

end ParetoCreditVault.Audit.Verity.Source.Steps
