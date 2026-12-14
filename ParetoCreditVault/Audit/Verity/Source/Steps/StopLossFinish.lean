import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossBurn
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossForce
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopLossFinal (ctx : Contracts.ExecutableCallContext) (strat : Address) (loss : Uint256) : Contract Unit :=
  if loss != 0 then do
    IdleCDOEpochVariant._strategyBurnStrategyTokens ctx strat loss
    IdleCDOEpochVariant._forceUpdateAccounting ctx
  else Pure.pure ()

def stopLossFinalState (s : ContractState) (strat tok : Address) (loss : Uint256) : ContractState :=
  if loss != 0 then stopForceState (stopLossBurnState s strat loss) strat tok else s

theorem keep_stopLossBurn {strat : Address} {s : ContractState} (loss : Uint256)
    (hne : s.thisAddress ≠ strat) : AddrKeep s (stopLossBurnState s strat loss) := by
  unfold stopLossBurnState
  apply AddrKeep.hop (natne hne)
  unfold strategyBurn
  exact (AddrKeep.mapState _ _ _ _).trans (AddrKeep.writeSlot _ _ _)

theorem stopForceState_withJ (s : ContractState) e c r (strat tok : Address) :
    stopForceState (withJ s e c r) strat tok = withJ (stopForceState s strat tok) e c r := by
  simp only [stopForceState, writeSlot_withJ, withJ_readSlot,
    updateAccountingState_withJ sdEpoch sdEpoch_withJ, uaShutdown_withJ]
  split <;> rfl

set_option maxHeartbeats 1500000 in
theorem stopLossFinal_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopLossFinal ctx strat loss s = .success () t) :
    Jrnl (stopLossFinalState s strat tok loss) t := by
  unfold stopLossFinal stopLossFinalState at *
  split at h
  · rename_i hp
    rw [if_pos hp]
    generalize hX : stopLossBurnState s strat loss = X
    peel ignored u hb
    cases ignored
    have hj := stopLossBurn_success hI.base.this_ne_strat hb
    have hf := stop_burnStrategy_frame (strat := strat) (tok := tok) (aa := aa) ctx loss strat
      ⟨s, hI, hI.base.strat_eq.symm⟩ s () u hI hb
    have hk := (keep_stopLossBurn loss hI.base.this_ne_strat).of_jrnl hj
    have hst : u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat :=
      by
        unfold ContractState.readAddrSlot ContractState.storageAddr
        rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
        exact hST
    have hjf := stopForce_success (by rw [hk.this_eq]; exact href) hf.2 hst h
    obtain ⟨e, c, r, hu⟩ := hj.exists'
    rw [hu] at hjf
    rw [stopForceState_withJ] at hjf
    rw [← hX]
    exact hjf.of_withJ
  · rename_i hp
    rw [if_neg hp]
    obtain ⟨-, ht⟩ := pure_success.mp h
    subst t
    exact Jrnl.refl _

set_option maxHeartbeats 1000000 in
theorem stopS7_loss_cash_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross loss fees : Uint256) :
    stopS7 ctx apr false strat pendingFees expected borrowed gross false loss fees =
      (stopCashNet gross pendingFees fees >>= fun result =>
        stopCashFinish ctx apr strat expected borrowed result.1 result.2 >>= fun _ =>
          stopLossFinal ctx strat loss) := by
  simp only [stopS7, stopCashNet, stopCashFinish, stopCashFlags, stopLossFinal,
    Bool.false_eq_true, if_false, pure_bind_c, bind_assoc_c, ite_bind_c]

set_option maxHeartbeats 1000000 in
theorem stopS7_loss_minted_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross loss fees : Uint256) :
    stopS7 ctx apr false strat pendingFees expected borrowed gross true loss fees =
      (stopMintNet gross fees >>= fun net =>
        stopFinishWithDeposit ctx apr strat expected borrowed fees net 0 >>= fun _ =>
          stopLossFinal ctx strat loss) := by
  simp only [stopS7, stopMintNet, stopFinishWithDeposit, stopCashFlags, stopLossFinal,
    Bool.false_eq_true, if_false, if_true, pure_bind_c, bind_assoc_c, ite_bind_c]

set_option maxHeartbeats 1000000 in
theorem stopFinishWithDeposit_frame {strat tok aa : Address} (ctx : Contracts.ExecutableCallContext)
    (apr : Uint256) (strategy : Address) (expected borrowed fees net deposit : Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ strategy = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep)
      (stopFinishWithDeposit ctx apr strategy expected borrowed fees net deposit) := by
  simp -zeta only [stopFinishWithDeposit, stopCashFlags]
  repeat' (first
    | exact stop_depositInStrategy_frame _ _
    | exact stop_getUnscaledApr_frame _
    | exact stop_of_cdo (stopEpoch_setScaledApr_frame _ _ _ _ _)
    | exact stop_unpause_frame
    | stop_slot
    | hoare_jp
    | apply_assumption
    | hoare_step)

theorem stopLossFinalState_withJ (s : ContractState) e c r (strat tok : Address) (loss : Uint256) :
    stopLossFinalState (withJ s e c r) strat tok loss =
      withJ (stopLossFinalState s strat tok loss) e c r := by
  unfold stopLossFinalState
  split
  · rw [stopLossBurnState_withJ, stopForceState_withJ]
  · rfl

set_option maxHeartbeats 1500000 in
theorem stopFinishThenLoss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr expected borrowed fees net deposit loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : (stopFinishWithDeposit ctx apr strat expected borrowed fees net deposit >>= fun _ =>
      stopLossFinal ctx strat loss) s = .success () t) :
    Jrnl (stopLossFinalState (stopFinishWithDepositState s strat apr net deposit) strat tok loss) t := by
  generalize hX : stopFinishWithDepositState s strat apr net deposit = X
  peel ignored u hfinish
  cases ignored
  have hj := stopFinishWithDeposit_success href hI hC hUT hfinish
  rw [hX] at hj
  have hf := stopFinishWithDeposit_frame (strat := strat) (tok := tok) (aa := aa)
    ctx apr strat expected borrowed fees net deposit ⟨s, hI, hI.base.strat_eq.symm⟩ s () u hI hfinish
  have hst : u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat :=
    (hf.1.addr_eq _).trans hST
  have hjl := stopLossFinal_success (by rw [hf.1.this_eq]; exact href) hf.2 hst h
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopLossFinalState_withJ] at hjl
  exact hjl.of_withJ

def stopLossCashFinishState (s : ContractState) (strat tok : Address)
    (apr gross pendingFees fees loss : Uint256) : ContractState :=
  stopLossFinalState (stopFinishWithDepositState s strat apr (stopCashNetValue gross pendingFees fees)
    (stopCashNetValue gross pendingFees fees)) strat tok loss

def stopLossMintFinishState (s : ContractState) (strat tok : Address)
    (apr gross fees loss : Uint256) : ContractState :=
  stopLossFinalState (stopFinishWithDepositState s strat apr (stopMintNetValue gross fees) 0) strat tok loss

set_option maxHeartbeats 1000000 in
theorem stopS7_loss_cash_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross loss fees : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopS7 ctx apr false strat pendingFees expected borrowed gross false loss fees s = .success () t) :
    Jrnl (stopLossCashFinishState s strat tok apr gross pendingFees fees loss) t := by
  rw [stopS7_loss_cash_factor] at h
  peel result u hn
  obtain ⟨hv, hu⟩ := stopCashNet_success hn
  subst u
  rw [hv] at h
  exact stopFinishThenLoss_success href hI hC hUT hST h

set_option maxHeartbeats 1000000 in
theorem stopS7_loss_minted_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross loss fees : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopS7 ctx apr false strat pendingFees expected borrowed gross true loss fees s = .success () t) :
    Jrnl (stopLossMintFinishState s strat tok apr gross fees loss) t := by
  rw [stopS7_loss_minted_factor] at h
  peel net u hn
  obtain ⟨hv, hu⟩ := stopMintNet_success hn
  subst u
  rw [hv] at h
  exact stopFinishThenLoss_success href hI hC hUT hST h

end ParetoCreditVault.Audit.Verity.Source.Steps
