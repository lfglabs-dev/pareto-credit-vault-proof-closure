import ParetoCreditVault.Audit.Verity.Source.Steps.StopValues

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.StepsCdo

/-- The exact source multiplication/division order for next-epoch APR scaling. -/
def stopScaledAprValue (apr duration buffer : Uint256) : Uint256 :=
  if duration == 0 then apr else
    EVM.Uint256.div (EVM.Uint256.mul apr (EVM.Uint256.add duration buffer)) duration

/-- The strategy's two APR writes, in strategy coordinates. -/
def stopAprState (s : ContractState) (apr duration buffer : Uint256) : ContractState :=
  (s.writeSlot IdleCreditVault.unscaledApr.slot apr).writeSlot IdleCreditVault.lastApr.slot
    (stopScaledAprValue apr duration buffer)

set_option maxHeartbeats 1000000 in
theorem stopApr_success {ctx : Contracts.ExecutableCallContext}
    {apr duration buffer : Uint256} {s t : ContractState}
    (h : IdleCreditVault.setAprsWithBuffer ctx apr duration buffer s = .success () t) :
    ∃ c r, t = withCallsRd (stopAprState s apr duration buffer) c r := by
  simp only [IdleCreditVault.setAprsWithBuffer] at h
  peel sender s0 h0
  obtain ⟨rfl, rfl⟩ := msgSender_inv h0
  peel cdo s1 h1
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h1
  unfold stopAprState stopScaledAprValue
  split at h
  · peel running s2 h2
    obtain ⟨c0, r0, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h2
    peel ok s3 h3
    obtain ⟨_, rfl⟩ := require_inv h3
    peel written s4 hw
    have hs4 := setStorage_inv hw
    subst s4
    split at h
    · rename_i hzero
      rw [if_pos hzero]
      obtain ⟨c1, r1, ht⟩ := stopEpoch_setApr_success _ _ _ _ h
      exact ⟨c1, r1, ht⟩
    · rename_i hnonzero
      rw [if_neg hnonzero]
      peel period s5 hperiod
      obtain ⟨ha, hs5⟩ := addU_success.mp hperiod
      subst s5
      have hp := request_add_value ha
      subst period
      peel product s6 hproduct
      obtain ⟨hm, hs6⟩ := mulU_success.mp hproduct
      subst s6
      have hmul := request_mul_value hm
      subst product
      peel scaled s7 hscaled
      obtain ⟨hd, hs7⟩ := divU_success.mp hscaled
      subst s7
      have hdiv := request_div_value hd
      subst scaled
      obtain ⟨c1, r1, ht⟩ := stopEpoch_setApr_success _ _ _ _ h
      exact ⟨c1, r1, ht⟩
  · peel skip s2 h2
    obtain ⟨_, rfl⟩ := pure_success.mp h2
    peel written s4 hw
    have hs4 := setStorage_inv hw
    subst s4
    split at h
    · rename_i hzero
      rw [if_pos hzero]
      exact stopEpoch_setApr_success _ _ _ _ h
    · rename_i hnonzero
      rw [if_neg hnonzero]
      peel period s5 hperiod
      obtain ⟨ha, hs5⟩ := addU_success.mp hperiod
      subst s5
      have hp := request_add_value ha
      subst period
      peel product s6 hproduct
      obtain ⟨hm, hs6⟩ := mulU_success.mp hproduct
      subst s6
      have hmul := request_mul_value hm
      subst product
      peel scaled s7 hscaled
      obtain ⟨hd, hs7⟩ := divU_success.mp hscaled
      subst s7
      have hdiv := request_div_value hd
      subst scaled
      exact stopEpoch_setApr_success _ _ _ _ h

/-- The generated strategy deposit's complete storage effect in the CDO world. -/
def stopStrategyDepositState (s : ContractState) (strat : Address) (amount : Uint256) : ContractState :=
  hopEffect s strat (fun u => strategyDepositState u amount)

set_option maxHeartbeats 1500000 in
theorem stopStrategyDeposit_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : IdleCDOEpochVariant._strategyDeposit ctx strat amount s = .success v t) :
    v = amount ∧ Jrnl (stopStrategyDepositState s strat amount) t := by
  unfold IdleCDOEpochVariant._strategyDeposit at h
  peel result u hh
  obtain ⟨hv, hs⟩ := pure_success.mp h
  subst u
  obtain ⟨post, hpost, ht⟩ := (hopCall_success hI.base.this_ne_strat).mp hh
  have hcd : (s.enterHop s.thisAddress strat).readAddrSlot 205 = s.thisAddress := by
    change stratTok s strat 205 = s.thisAddress at hC
    simpa [stratTok, ContractState.readAddrSlot, ContractState.storageAddr,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords] using hC
  have hne : (s.enterHop s.thisAddress strat).thisAddress ≠ s.thisAddress :=
    hI.base.this_ne_strat.symm
  have hut : (s.enterHop s.thisAddress strat).thisAddress ≠
      (s.enterHop s.thisAddress strat).readAddrSlot 204 := by
    change strat ≠ stratTok s strat 204 at hUT
    simpa [stratTok, ContractState.readAddrSlot, ContractState.storageAddr,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords] using hUT
  obtain ⟨-, hresult, hj⟩ := strategy_deposit_success (ctx := ctx) href hcd hne hut hpost
  refine ⟨hv.symm.trans hresult, ?_⟩
  apply hopCall_effect' hI.base.this_ne_strat ?_ hh
  intro p w hp
  have heq : p = post ∧ w = result := by
    rw [hpost] at hp
    exact ⟨(ContractResult.success.inj hp).2.symm, (ContractResult.success.inj hp).1.symm⟩
  rcases heq with ⟨rfl, rfl⟩
  exact hj

/-- `_setScaledApr` modifies only the parked strategy's APR words. -/
def stopSetScaledAprState (s : ContractState) (strat : Address) (apr : Uint256) : ContractState :=
  hopEffect s strat (fun u => stopAprState u apr
    (s.readSlot IdleCDOEpochVariant.epochDuration.slot) (s.readSlot IdleCDOEpochVariant.bufferPeriod.slot))

set_option maxHeartbeats 1000000 in
theorem stopSetScaledApr_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (hI : StopInv strat tok aa s)
    (h : IdleCDOEpochVariant._setScaledApr ctx apr s = .success () t) :
    Jrnl (stopSetScaledAprState s strat apr) t := by
  simp only [IdleCDOEpochVariant._setScaledApr, IdleCDOEpochVariant._strategySetAprsWithBuffer] at h
  gaddrK strategy hstrategy
  have hst : strategy = strat := hstrategy.trans hI.base.strat_eq
  subst strategy
  peel duration s1 hduration
  obtain ⟨hv, hs1⟩ := getStorage_inv hduration
  subst s1
  subst duration
  peel buffer s2 hbuffer
  obtain ⟨hv, hs2⟩ := getStorage_inv hbuffer
  subst s2
  subst buffer
  rw [hI.base.strat_eq] at h
  exact hopCall_effect hI.base.this_ne_strat (fun u t v hh => by
    cases v
    obtain ⟨c, r, rfl⟩ := stopApr_success hh
    exact jrnl_withCallsRd _ c r) h

set_option maxHeartbeats 1000000 in
theorem stopUnpause_success {s t : ContractState}
    (h : IdleCDOEpochVariant._unpause s = .success () t) :
    Jrnl (s.writeSlot IdleCDOEpochVariant._paused.slot 0) t := by
  simp only [IdleCDOEpochVariant._unpause, IdleCDOEpochVariant._msgSender, Contracts.emit] at h
  request_run
  all_goals simp [Jrnl, withEvent]


/-- The final normal-path bookkeeping, after the APR setter. -/
def stopCashFlags : Contract Unit := do
  setStorage IdleCDOEpochVariant.isEpochRunning 0
  setStorage IdleCDOEpochVariant.expectedEpochInterest 0
  setStorage IdleCDOEpochVariant.pendingWithdrawFees 0
  let skip ← getStorage IdleCDOEpochVariant.skipDefaultCheck
  if skip == 0 then
    IdleCDOEpochVariant._unpause
    setStorage IdleCDOEpochVariant.allowAAWithdrawRequest 1
    setStorage IdleCDOEpochVariant.allowBBWithdrawRequest 1
  else Pure.pure ()
  setStorage IdleCDOEpochVariant.allowInstantWithdraw 0

def stopCashFlagsState (s : ContractState) : ContractState :=
  let u := ((s.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0).writeSlot
    IdleCDOEpochVariant.expectedEpochInterest.slot 0).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot 0
  let t := if u.readSlot IdleCDOEpochVariant.skipDefaultCheck.slot == 0 then
    ((u.writeSlot IdleCDOEpochVariant._paused.slot 0).writeSlot
      IdleCDOEpochVariant.allowAAWithdrawRequest.slot 1).writeSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot 1
    else u
  t.writeSlot IdleCDOEpochVariant.allowInstantWithdraw.slot 0

set_option maxHeartbeats 1000000 in
theorem stopCashFlags_success {s t : ContractState}
    (h : stopCashFlags s = .success () t) : Jrnl (stopCashFlagsState s) t := by
  unfold stopCashFlags at h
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
  unfold stopCashFlagsState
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
    have ht := setStorage_inv h
    subst t
    exact ((hj.write _ 1).write _ 1).write _ 0
  · rename_i hskipNe
    rw [if_neg hskipNe]
    peelu
    have ht := setStorage_inv h
    subst t
    exact Jrnl.refl _

theorem stopCashFlagsState_withJ (s : ContractState) e c r :
    stopCashFlagsState (withJ s e c r) = withJ (stopCashFlagsState s) e c r := by
  simp only [stopCashFlagsState, writeSlot_withJ, withJ_readSlot]
  split <;> rfl

theorem stopAprState_withJ (s : ContractState) e c r (apr duration buffer : Uint256) :
    stopAprState (withJ s e c r) apr duration buffer = withJ (stopAprState s apr duration buffer) e c r := by
  simp only [stopAprState, writeSlot_withJ]

theorem stopStrategyDepositState_withJ (s : ContractState) e c r (strat : Address) (amount : Uint256) :
    stopStrategyDepositState (withJ s e c r) strat amount =
      withJ (stopStrategyDepositState s strat amount) e c r := by
  unfold stopStrategyDepositState
  exact hopEffect_withJ (fun X e c r => strategyDepositState_withJ X e c r amount) s e c r strat

theorem stopSetScaledAprState_withJ (s : ContractState) e c r (strat : Address) (apr : Uint256) :
    stopSetScaledAprState (withJ s e c r) strat apr = withJ (stopSetScaledAprState s strat apr) e c r := by
  unfold stopSetScaledAprState
  simp only [withJ_readSlot]
  exact hopEffect_withJ (fun X e c r => stopAprState_withJ X e c r apr _ _) s e c r strat

/-- Complete storage effect of the normal cash finish, including the strategy deposit,
saved APR, next APR, epoch flags and unpause. -/
def stopCashFinishState (s : ContractState) (strat : Address) (apr netInterest : Uint256) : ContractState :=
  let s1 := s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest
  let s2 := stopStrategyDepositState s1 strat netInterest
  let unscaled := strategyUnscaledAprValue s2 strat
  let s3 := s2.writeSlot IdleCDOEpochVariant.lastEpochApr.slot unscaled
  stopCashFlagsState (stopSetScaledAprState s3 strat apr)

/-- The normal cash tail, parameterised by its computed net interest and total fees. -/
def stopCashFinish (ctx : Contracts.ExecutableCallContext) (apr : Uint256) (strat : Address)
    (expected borrowed totalFees netInterest : Uint256) : Contract Unit := do
  setStorage IdleCDOEpochVariant.lastEpochInterest netInterest
  let _ ← IdleCDOEpochVariant._strategyDeposit ctx strat netInterest
  let unscaled ← IdleCDOEpochVariant._strategyUnscaledApr strat
  setStorage IdleCDOEpochVariant.lastEpochApr unscaled
  IdleCDOEpochVariant._setScaledApr ctx apr
  stopCashFlags
  let accrued ← Verity.Stdlib.Math.SubPanic.subPanic expected borrowed
  Contracts.emit "AccrueInterest"
    [Contracts.EventArg.word (Pure.pure accrued), Contracts.EventArg.word (Pure.pure totalFees)]
  Pure.pure ()

/-- Checked total fees and residual interest of the cash channel. -/
def stopCashNet (gross pendingFees fees : Uint256) : Contract (Uint256 × Uint256) := do
  let total ← Verity.Stdlib.Math.AddPanic.addPanic fees pendingFees
  if gross > total then
    let net ← Verity.Stdlib.Math.SubPanic.subPanic gross total
    Pure.pure (total, net)
  else Pure.pure (total, 0)

def stopCashNetValue (gross pendingFees fees : Uint256) : Uint256 :=
  let total := EVM.Uint256.add fees pendingFees
  if gross > total then EVM.Uint256.sub gross total else 0

set_option maxHeartbeats 1000000 in
theorem stopS7_cash_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross fees : Uint256) :
    stopS7 ctx apr false strat pendingFees expected borrowed gross false 0 fees =
      (stopCashNet gross pendingFees fees >>= fun result =>
        stopCashFinish ctx apr strat expected borrowed result.1 result.2) := by
  simp only [stopS7, stopCashNet, stopCashFinish, stopCashFlags, Bool.false_eq_true, bne_self_eq_false,
    if_false, pure_bind_c, bind_assoc_c, ite_bind_c]

set_option maxHeartbeats 1000000 in
theorem stopCashNet_success {gross pendingFees fees : Uint256} {s t : ContractState}
    {result : Uint256 × Uint256}
    (h : stopCashNet gross pendingFees fees s = .success result t) :
    result = (EVM.Uint256.add fees pendingFees, stopCashNetValue gross pendingFees fees) ∧ t = s := by
  unfold stopCashNet at h
  peel total s1 htotal
  obtain ⟨ha, hs1⟩ := addU_success.mp htotal
  subst s1
  have ht := request_add_value ha
  subst total
  unfold stopCashNetValue
  split at h
  · rename_i hgt
    rw [if_pos hgt]
    peel net s2 hnet
    obtain ⟨hn, hs2⟩ := subU_success.mp hnet
    subst s2
    have heq := request_sub_value hn
    subst net
    obtain ⟨hv, hs⟩ := pure_success.mp h
    exact ⟨hv.symm, hs.symm⟩
  · rename_i hle
    rw [if_neg hle]
    obtain ⟨hv, hs⟩ := pure_success.mp h
    exact ⟨hv.symm, hs.symm⟩


set_option maxHeartbeats 2000000 in
theorem stopCashFinish_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr expected borrowed totalFees netInterest : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopCashFinish ctx apr strat expected borrowed totalFees netInterest s = .success () t) :
    Jrnl (stopCashFinishState s strat apr netInterest) t := by
  unfold stopCashFinishState
  dsimp only
  generalize hX : stopStrategyDepositState
    (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest) strat netInterest = X
  generalize hY : stopSetScaledAprState
    (X.writeSlot IdleCDOEpochVariant.lastEpochApr.slot (strategyUnscaledAprValue X strat)) strat apr = Y
  generalize hZ : stopCashFlagsState Y = Z
  unfold stopCashFinish at h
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
  have hf := stop_stratDeposit_frame ctx netInterest strat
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

end ParetoCreditVault.Audit.Verity.Source.Steps
