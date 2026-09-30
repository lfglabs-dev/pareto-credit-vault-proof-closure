import ParetoCreditVault.Audit.Verity.Source.Steps.StopNormal
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopFinishWithDepositState (s : ContractState) (strat : Address)
    (apr netInterest depositAmount : Uint256) : ContractState :=
  let s1 := s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest
  let s2 := stopStrategyDepositState s1 strat depositAmount
  let unscaled := strategyUnscaledAprValue s2 strat
  let s3 := s2.writeSlot IdleCDOEpochVariant.lastEpochApr.slot unscaled
  stopCashFlagsState (stopSetScaledAprState s3 strat apr)

def stopFinishWithDeposit (ctx : Contracts.ExecutableCallContext) (apr : Uint256) (strat : Address)
    (expected borrowed totalFees netInterest depositAmount : Uint256) : Contract Unit := do
  setStorage IdleCDOEpochVariant.lastEpochInterest netInterest
  let _ ← IdleCDOEpochVariant._strategyDeposit ctx strat depositAmount
  let unscaled ← IdleCDOEpochVariant._strategyUnscaledApr strat
  setStorage IdleCDOEpochVariant.lastEpochApr unscaled
  IdleCDOEpochVariant._setScaledApr ctx apr
  stopCashFlags
  let accrued ← Verity.Stdlib.Math.SubPanic.subPanic expected borrowed
  Contracts.emit "AccrueInterest"
    [Contracts.EventArg.word (Pure.pure accrued), Contracts.EventArg.word (Pure.pure totalFees)]
  Pure.pure ()

set_option maxHeartbeats 2000000 in
theorem stopFinishWithDeposit_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr expected borrowed totalFees netInterest depositAmount : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopFinishWithDeposit ctx apr strat expected borrowed totalFees netInterest depositAmount s = .success () t) :
    Jrnl (stopFinishWithDepositState s strat apr netInterest depositAmount) t := by
  unfold stopFinishWithDepositState
  dsimp only
  generalize hX : stopStrategyDepositState
    (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest) strat depositAmount = X
  generalize hY : stopSetScaledAprState
    (X.writeSlot IdleCDOEpochVariant.lastEpochApr.slot (strategyUnscaledAprValue X strat)) strat apr = Y
  generalize hZ : stopCashFlagsState Y = Z
  unfold stopFinishWithDeposit at h
  peel written s1 hw
  have hs1 := setStorage_inv hw
  subst s1
  have hi1 := (stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
    IdleCDOEpochVariant.lastEpochInterest.slot netInterest (by simp [stopKeep]) (by decide) s hI).2
  peel deposited u hd
  have hc1 : stratTok (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest)
      strat IdleCreditVault.idleCDO.slot =
      (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest).thisAddress := by
    simpa [stratTok, ContractState.writeSlot] using hC
  have hut1 : strat ≠ stratTok (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest)
      strat IdleCreditVault.underlyingToken.slot := by
    simpa [stratTok, ContractState.writeSlot] using hUT
  have hj := (stopStrategyDeposit_success (ctx := ctx) (by simpa [ContractState.writeSlot] using href) hi1 hc1 hut1 hd).2
  rw [hX] at hj
  have hf := stop_stratDeposit_frame ctx depositAmount strat
    ⟨_, hi1, hi1.base.strat_eq.symm⟩ _ deposited u hi1 hd
  peel unscaled v hvread
  obtain ⟨hv, hjv⟩ := strategyUnscaledApr_value hf.2.base.this_ne_strat hvread
  have hfv := stop_stratUnscaled_frame (strat := strat) (tok := tok) (aa := aa)
    strat u unscaled v hf.2 hvread
  obtain ⟨e1, c1, r1, hu⟩ := hj.exists'
  rw [hu] at hv hjv
  change unscaled = strategyUnscaledAprValue X strat at hv
  subst unscaled
  have hjv' : Jrnl X v := hjv.of_withJ
  peel saved s2 hsaved
  have hs2 := setStorage_inv hsaved
  subst s2
  have hisaved := (stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
    IdleCDOEpochVariant.lastEpochApr.slot (strategyUnscaledAprValue X strat)
    (by simp [stopKeep]) (by decide) v hfv.2).2
  have hjsaved := hjv'.write IdleCDOEpochVariant.lastEpochApr.slot (strategyUnscaledAprValue X strat)
  peel updated w hscaled
  have hjapr := stopSetScaledApr_success hisaved hscaled
  obtain ⟨e2, c2, r2, hsavedJ⟩ := hjsaved.exists'
  rw [hsavedJ, stopSetScaledAprState_withJ] at hjapr
  have hjw : Jrnl Y w := by
    have hx := hjapr.of_withJ
    rw [hY] at hx
    exact hx
  peel flags z hflags
  have hjflags := stopCashFlags_success hflags
  obtain ⟨e3, c3, r3, hwJ⟩ := hjw.exists'
  rw [hwJ, stopCashFlagsState_withJ] at hjflags
  have hjz : Jrnl Z z := by
    have hx := hjflags.of_withJ
    rw [hZ] at hx
    exact hx
  peel accrued s3 haccrued
  obtain ⟨-, hs3⟩ := subU_success.mp haccrued
  subst s3
  obtain ⟨e4, c4, r4, hzJ⟩ := hjz.exists'
  rw [hzJ] at h
  simp only [Contracts.emit] at h
  request_run
  all_goals simp [Jrnl, withJ]


def stopMintNet (gross fees : Uint256) : Contract Uint256 :=
  if gross > fees then Verity.Stdlib.Math.SubPanic.subPanic gross fees else Pure.pure 0

def stopMintNetValue (gross fees : Uint256) : Uint256 :=
  if gross > fees then EVM.Uint256.sub gross fees else 0

theorem stopMintNet_success {gross fees : Uint256} {s t : ContractState} {v : Uint256}
    (h : stopMintNet gross fees s = .success v t) : v = stopMintNetValue gross fees ∧ t = s := by
  unfold stopMintNet stopMintNetValue at *
  split at h
  · rename_i hgt
    rw [if_pos hgt]
    obtain ⟨ha, ht⟩ := subU_success.mp h
    exact ⟨request_sub_value ha, ht⟩
  · rename_i hle
    rw [if_neg hle]
    obtain ⟨hv, ht⟩ := pure_success.mp h
    exact ⟨hv.symm, ht.symm⟩

set_option maxHeartbeats 1000000 in
theorem stopS7_minted_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross fees : Uint256) :
    stopS7 ctx apr false strat pendingFees expected borrowed gross true 0 fees =
      (stopMintNet gross fees >>= fun net => stopFinishWithDeposit ctx apr strat expected borrowed fees net 0) := by
  simp only [stopS7, stopMintNet, stopFinishWithDeposit, stopCashFlags, Bool.false_eq_true,
    bne_self_eq_false, if_false, if_true, pure_bind_c, bind_assoc_c, ite_bind_c]

theorem stopS7_minted_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross fees : Uint256}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopS7 ctx apr false strat pendingFees expected borrowed gross true 0 fees s = .success () t) :
    Jrnl (stopFinishWithDepositState s strat apr (stopMintNetValue gross fees) 0) t := by
  rw [stopS7_minted_factor] at h
  peel net u hnet
  obtain ⟨hn, hu⟩ := stopMintNet_success hnet
  subst u
  rw [hn] at h
  exact stopFinishWithDeposit_success href hI hC hUT h

theorem stopFinishWithDepositState_withJ (s : ContractState) e c r (strat : Address)
    (apr netInterest depositAmount : Uint256) :
    stopFinishWithDepositState (withJ s e c r) strat apr netInterest depositAmount =
      withJ (stopFinishWithDepositState s strat apr netInterest depositAmount) e c r := by
  unfold stopFinishWithDepositState
  simp only [writeSlot_withJ, stopStrategyDepositState_withJ]
  generalize stopStrategyDepositState (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest)
    strat depositAmount = u
  have hv : strategyUnscaledAprValue (withJ u e c r) strat = strategyUnscaledAprValue u strat := rfl
  simp only [hv, stopSetScaledAprState_withJ, stopCashFlagsState_withJ]

end ParetoCreditVault.Audit.Verity.Source.Steps
