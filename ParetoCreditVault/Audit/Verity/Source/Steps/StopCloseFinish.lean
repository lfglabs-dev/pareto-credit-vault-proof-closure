import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintNormal
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo
/-- The final close-path bookkeeping, after the APR setter. -/
def stopCloseFlags : Contract Unit := do
  setStorage IdleCDOEpochVariant.isEpochRunning 0
  setStorage IdleCDOEpochVariant.expectedEpochInterest 0
  setStorage IdleCDOEpochVariant.pendingWithdrawFees 0
  let skip ← getStorage IdleCDOEpochVariant.skipDefaultCheck
  if skip == 0 then
    IdleCDOEpochVariant._unpause
    setStorage IdleCDOEpochVariant.allowAAWithdrawRequest 1
    setStorage IdleCDOEpochVariant.allowBBWithdrawRequest 1
  else Pure.pure ()
  setStorage IdleCDOEpochVariant.allowInstantWithdraw 1
  setStorage IdleCDOEpochVariant.disableInstantWithdraw 1
  setStorage IdleCDOEpochVariant.epochDuration 0
  setStorage IdleCDOEpochVariant.epochEndDate 0
  setStorage IdleCDOEpochVariant.managementFee 0

def stopCloseFlagsState (s : ContractState) : ContractState :=
  let u := ((s.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0).writeSlot
    IdleCDOEpochVariant.expectedEpochInterest.slot 0).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot 0
  let t := if u.readSlot IdleCDOEpochVariant.skipDefaultCheck.slot == 0 then
    ((u.writeSlot IdleCDOEpochVariant._paused.slot 0).writeSlot
      IdleCDOEpochVariant.allowAAWithdrawRequest.slot 1).writeSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot 1
    else u
  ((((t.writeSlot IdleCDOEpochVariant.allowInstantWithdraw.slot 1).writeSlot
    IdleCDOEpochVariant.disableInstantWithdraw.slot 1).writeSlot IdleCDOEpochVariant.epochDuration.slot 0).writeSlot
    IdleCDOEpochVariant.epochEndDate.slot 0).writeSlot IdleCDOEpochVariant.managementFee.slot 0

set_option maxHeartbeats 1000000 in
theorem stopCloseFlags_success {s t : ContractState}
    (h : stopCloseFlags s = .success () t) : Jrnl (stopCloseFlagsState s) t := by
  unfold stopCloseFlags at h
  peel written s1 hwrite
  have hs1 := setStorage_inv hwrite
  subst s1
  peel written2 s2 hwrite2
  have hs2 := setStorage_inv hwrite2
  subst s2
  peel written3 s3 hwrite3
  have hs3 := setStorage_inv hwrite3
  subst s3
  peel skip s4 hskip
  obtain ⟨hv, hs4⟩ := getStorage_inv hskip
  subst s4
  subst skip
  unfold stopCloseFlagsState
  dsimp only
  split at h
  · rename_i hskip0
    rw [if_pos hskip0]
    peel ignored u hunpause
    have hj := stopUnpause_success hunpause
    peel written4 s5 hwrite4
    have hs5 := setStorage_inv hwrite4
    subst s5
    peel written5 s6 hwrite5
    have hs6 := setStorage_inv hwrite5
    subst s6
    peel instant s7 hi
    have hs7 := setStorage_inv hi
    subst s7
    peel disabled s8 hd
    have hs8 := setStorage_inv hd
    subst s8
    peel duration s9 hdur
    have hs9 := setStorage_inv hdur
    subst s9
    peel endDate s10 hend
    have hs10 := setStorage_inv hend
    subst s10
    have ht := setStorage_inv h
    subst t
    exact ((((((hj.write _ 1).write _ 1).write _ 1).write _ 1).write _ 0).write _ 0).write _ 0
  · rename_i hskipNe
    rw [if_neg hskipNe]
    peelu
    peel instant s7 hi
    have hs7 := setStorage_inv hi
    subst s7
    peel disabled s8 hd
    have hs8 := setStorage_inv hd
    subst s8
    peel duration s9 hdur
    have hs9 := setStorage_inv hdur
    subst s9
    peel endDate s10 hend
    have hs10 := setStorage_inv hend
    subst s10
    have ht := setStorage_inv h
    subst t
    exact Jrnl.refl _

theorem stopCloseFlagsState_withJ (s : ContractState) e c r :
    stopCloseFlagsState (withJ s e c r) = withJ (stopCloseFlagsState s) e c r := by
  simp only [stopCloseFlagsState, writeSlot_withJ, withJ_readSlot]
  split <;> rfl

def stopCloseFinishState (s : ContractState) (strat : Address)
    (apr netInterest depositAmount : Uint256) : ContractState :=
  let s1 := s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest
  let s2 := stopStrategyDepositState s1 strat depositAmount
  let unscaled := strategyUnscaledAprValue s2 strat
  let s3 := s2.writeSlot IdleCDOEpochVariant.lastEpochApr.slot unscaled
  stopCloseFlagsState (stopSetScaledAprState s3 strat apr)

def stopCloseFinish (ctx : Contracts.ExecutableCallContext) (apr : Uint256) (strat : Address)
    (expected borrowed totalFees netInterest depositAmount : Uint256) : Contract Unit := do
  setStorage IdleCDOEpochVariant.lastEpochInterest netInterest
  IdleCDOEpochVariant._depositInStrategy ctx depositAmount
  let unscaled ← IdleCDOEpochVariant._getUnscaledApr strat
  setStorage IdleCDOEpochVariant.lastEpochApr unscaled
  IdleCDOEpochVariant._setScaledApr ctx apr
  stopCloseFlags
  let accrued ← Verity.Stdlib.Math.SubPanic.subPanic expected borrowed
  Contracts.emit "AccrueInterest"
    [Contracts.EventArg.word (Pure.pure accrued), Contracts.EventArg.word (Pure.pure totalFees)]
  Pure.pure ()

set_option maxHeartbeats 2000000 in
theorem stopCloseFinish_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr expected borrowed totalFees netInterest depositAmount : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopCloseFinish ctx apr strat expected borrowed totalFees netInterest depositAmount s = .success () t) :
    Jrnl (stopCloseFinishState s strat apr netInterest depositAmount) t := by
  unfold stopCloseFinishState
  dsimp only
  generalize hX : stopStrategyDepositState
    (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest) strat depositAmount = X
  generalize hY : stopSetScaledAprState
    (X.writeSlot IdleCDOEpochVariant.lastEpochApr.slot (strategyUnscaledAprValue X strat)) strat apr = Y
  generalize hZ : stopCloseFlagsState Y = Z
  unfold stopCloseFinish at h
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
  have hj := stopDepositInStrategy_success (ctx := ctx) (by simpa [ContractState.writeSlot] using href) hi1 hc1 hut1 hd
  rw [hX] at hj
  have hf := stop_depositInStrategy_frame ctx depositAmount _ deposited u hi1 hd
  peel unscaled v hvread
  obtain ⟨hv, hjv⟩ := stopGetUnscaledApr_value hf.2.base.this_ne_strat hvread
  have hfv := stop_getUnscaledApr_frame (strat := strat) (tok := tok) (aa := aa)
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
  have hjflags := stopCloseFlags_success hflags
  obtain ⟨e3, c3, r3, hwJ⟩ := hjw.exists'
  rw [hwJ, stopCloseFlagsState_withJ] at hjflags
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



set_option maxHeartbeats 1000000 in
theorem stopS7_close_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross fees : Uint256) :
    stopS7 ctx apr true strat pendingFees expected borrowed gross false 0 fees =
      (stopCashNet gross pendingFees fees >>= fun result =>
        stopCloseFinish ctx apr strat expected borrowed result.1 result.2 result.2) := by
  simp only [stopS7, stopCashNet, stopCloseFinish, stopCloseFlags, Bool.false_eq_true,
    bne_self_eq_false, if_false, if_true, pure_bind_c, bind_assoc_c, ite_bind_c]

theorem stopS7_close_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross fees : Uint256}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopS7 ctx apr true strat pendingFees expected borrowed gross false 0 fees s = .success () t) :
    Jrnl (stopCloseFinishState s strat apr (stopCashNetValue gross pendingFees fees)
      (stopCashNetValue gross pendingFees fees)) t := by
  rw [stopS7_close_factor] at h
  peel result u hnet
  obtain ⟨hn, hu⟩ := stopCashNet_success hnet
  subst u
  rw [hn] at h
  exact stopCloseFinish_success href hI hC hUT h

theorem stopCloseFinishState_withJ (s : ContractState) e c r (strat : Address)
    (apr netInterest depositAmount : Uint256) :
    stopCloseFinishState (withJ s e c r) strat apr netInterest depositAmount =
      withJ (stopCloseFinishState s strat apr netInterest depositAmount) e c r := by
  unfold stopCloseFinishState
  simp only [writeSlot_withJ, stopStrategyDepositState_withJ]
  generalize stopStrategyDepositState (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest)
    strat depositAmount = u
  have hv : strategyUnscaledAprValue (withJ u e c r) strat = strategyUnscaledAprValue u strat := rfl
  simp only [hv, stopSetScaledAprState_withJ, stopCloseFlagsState_withJ]

end ParetoCreditVault.Audit.Verity.Source.Steps
