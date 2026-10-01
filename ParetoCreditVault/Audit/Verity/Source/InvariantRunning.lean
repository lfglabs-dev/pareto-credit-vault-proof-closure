import ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem RunningPaused.not_running_of_unpaused {s : ContractState}
    (hi : RunningPaused s) (hp : s.readSlot IdleCDOEpochVariant._paused.slot = 0) :
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 := by
  by_contra hn
  exact hi hn hp

theorem RunningPaused.of_not_running {s : ContractState}
    (hr : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0) : RunningPaused s :=
  fun hn => False.elim (hn hr)

theorem RunningPaused.transport {s t : ContractState} (hi : RunningPaused s)
    (hr : t.readSlot IdleCDOEpochVariant.isEpochRunning.slot =
      s.readSlot IdleCDOEpochVariant.isEpochRunning.slot)
    (hp : t.readSlot IdleCDOEpochVariant._paused.slot =
      s.readSlot IdleCDOEpochVariant._paused.slot) : RunningPaused t := by
  intro hn hz
  exact hi (by simpa only [hr] using hn) (by simpa only [hp] using hz)

theorem CreditDepositRunningCE.excluded_runningPaused : ¬ RunningPaused CreditDepositRunningCE.before := by
  intro hi
  have hr : CreditDepositRunningCE.before.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by decide +kernel
  have hp : CreditDepositRunningCE.before.readSlot IdleCDOEpochVariant._paused.slot = 0 := by decide +kernel
  exact hi hr hp

theorem EpochDepositRunningCE.excluded_runningPaused : ¬ RunningPaused EpochDepositRunningCE.before := by
  intro hi
  have hr : EpochDepositRunningCE.before.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by decide +kernel
  have hp : EpochDepositRunningCE.before.readSlot IdleCDOEpochVariant._paused.slot = 0 := by decide +kernel
  exact hi hr hp

theorem epoch_depositAA_not_running {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) :
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 :=
  hi.2.running_paused.not_running_of_unpaused (epochDepositAA_success href hi.1.deployment.cdo hkey h).1

theorem epoch_depositBB_not_running {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) :
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 :=
  hi.2.running_paused.not_running_of_unpaused (epochDepositBB_success href hi.1.deployment.cdo hkey h).2.1


theorem epoch_depositAA_preserves_runningPaused {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : RunningPaused t := by
  apply RunningPaused.of_not_running
  have hf := epochDepositAA_frame href hi.1.deployment.cdo hkey h
    (.slot IdleCDOEpochVariant.isEpochRunning.slot) (by simp [OwnAlias]) (by trivial)
    (by simp [EpochDepositW,DepositW,AccW,SkimW,IdleCDOEpochVariant.isEpochRunning,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot]
      <;> decide +kernel)
  exact hf.trans (epoch_depositAA_not_running href hkey hi h)

theorem epoch_depositBB_preserves_runningPaused {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : RunningPaused t := by
  apply RunningPaused.of_not_running
  have hf := epochDepositBB_frame href hi.1.deployment.cdo hkey h
    (.slot IdleCDOEpochVariant.isEpochRunning.slot) (by simp [OwnAlias]) (by trivial)
    (by simp [EpochDepositW,DepositW,AccW,SkimW,IdleCDOEpochVariant.isEpochRunning,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot]
      <;> decide +kernel)
  exact hf.trans (epoch_depositBB_not_running href hkey hi h)

open ParetoCreditVault.Audit.Common.Exec Steps.Witness



theorem InvD.ofPhase4 {s : ContractState} (hi : Phase4InvD s) (hr : RunningPaused s) (ht : aaOf s ≠ bbOf s) : InvD s :=
  ⟨hi.1, { toPhase4Inv' := hi.2, running_paused := hr, tranches_distinct := ht }⟩

theorem CreditDepositRunningCE.excluded_InvD : ¬ InvD CreditDepositRunningCE.before :=
  fun h => CreditDepositRunningCE.excluded_runningPaused h.2.running_paused

theorem EpochDepositRunningCE.excluded_InvD : ¬ InvD EpochDepositRunningCE.before :=
  fun h => EpochDepositRunningCE.excluded_runningPaused h.2.running_paused

theorem DepositNonvacuity.before_InvD : InvD DepositNonvacuity.before := by
  apply InvD.ofPhase4 DepositNonvacuity.before_Phase4InvD
  · apply RunningPaused.of_not_running
    simp only [DepositNonvacuity.before,ContractState.readSlot_writeSlot_same]
  · decide +kernel

theorem epoch_depositAA_gate_nonvacuous : ∃ t v,
    InvD DepositNonvacuity.before ∧ RunningPaused DepositNonvacuity.before ∧
    RefinesPareto ctx DepositNonvacuity.before.thisAddress
      (strategyOf DepositNonvacuity.before) (tokenOf DepositNonvacuity.before) ∧
    DepositNonvacuity.before.readAddrSlot keyringSlot = 0 ∧
    IdleCDOEpochVariant.depositAA ctx 1000000 DepositNonvacuity.before = .success v t ∧
    RunningPaused t := by
  have hr0 : DepositNonvacuity.before.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 := by
    simp only [DepositNonvacuity.before, ContractState.readSlot_writeSlot_same]
  have hr := RunningPaused.of_not_running hr0
  have hc : DepositNonvacuity.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf DepositNonvacuity.before = strat := by decide +kernel
  have ht : tokenOf DepositNonvacuity.before = tok := by decide +kernel
  have href : RefinesPareto ctx DepositNonvacuity.before.thisAddress
      (strategyOf DepositNonvacuity.before) (tokenOf DepositNonvacuity.before) := by
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hk : DepositNonvacuity.before.readAddrSlot keyringSlot = 0 := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB DepositNonvacuity.epochAA_succeeds
  have hrun : IdleCDOEpochVariant.depositAA ctx 1000000 DepositNonvacuity.before = .success v t :=
    run_success_iff.mp h
  exact ⟨t,v,DepositNonvacuity.before_InvD,hr,href,hk,hrun,
    epoch_depositAA_preserves_runningPaused href hk DepositNonvacuity.before_InvD hrun⟩


theorem invD_of_cdoShareFrame_strong {s t : ContractState} (hi : InvD s)
    (hd : DeployState t) (hf : CdoShareFrame s t) : InvD t := by
  apply InvD.ofPhase4 (phase4InvD_of_cdoShareFrame_repaired hi.phase4 hd hf)
  · exact hi.2.running_paused.transport (hf.scalar _) (hf.scalar _)
  · have haa : aaOf t = aaOf s := congrArg wordToAddress (hf.addr.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
    have hbb : bbOf t = bbOf s := congrArg wordToAddress (hf.addr.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
    simpa only [haa,hbb] using hi.2.tranches_distinct

theorem mintStrategyTokens_preserves_InvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : InvD s)
    (h : IdleCreditVault.mintStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := mintStrategyTokens_preserves_DeployState hi.1 h
  have hj := (Steps.strategy_mintStrategyTokens_success h).2
  have hj' : Steps.Jrnl
      (Steps.strategyMint (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) t := hj
  have ha := (Steps.keep_strategyMint _ _ _).of_jrnl hj'
  apply invD_of_cdoShareFrame_strong hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj'.sw]
  simp only [Steps.strategyMint, mapState_storageWords, ContractState.storageWords_writeMap]
  rw [if_neg (by simpa [ContractState.enterHop] using hm)]
  rw [ContractState.storageWords_writeSlot, if_neg (by simpa using hn)]

theorem burnStrategyTokens_preserves_InvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : InvD s)
    (h : IdleCreditVault.burnStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := burnStrategyTokens_preserves_DeployState hi.1 h
  have hj := (Steps.strategy_burnStrategyTokens_success h).2
  have ha' : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s))
      (Steps.strategyBurn (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) :=
    (Steps.AddrKeep.mapState _ _ _ _).trans (Steps.AddrKeep.writeSlot _ _ _)
  have ha := ha'.of_jrnl hj
  apply invD_of_cdoShareFrame_strong hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj.sw]
  simp only [Steps.strategyBurn, ContractState.storageWords_writeSlot]
  rw [if_neg (by simpa using hn)]
  rw [mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa [ContractState.enterHop] using hm)]


def strengthenedMintRun := (IdleCreditVault.mintStrategyTokens 1).run
  (DepositNonvacuity.before.enterHop DepositNonvacuity.before.thisAddress
    (strategyOf DepositNonvacuity.before))

theorem strengthenedMint_succeeds : okB strengthenedMintRun = true := by decide +kernel

theorem strengthenedMint_nonvacuous : ∃ s t v, InvD s ∧
    IdleCreditVault.mintStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,t,h⟩ := ok_of_okB strengthenedMint_succeeds
  have hrun : IdleCreditVault.mintStrategyTokens 1
      (DepositNonvacuity.before.enterHop DepositNonvacuity.before.thisAddress
        (strategyOf DepositNonvacuity.before)) = .success v t := run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,DepositNonvacuity.before_InvD,hrun,
    mintStrategyTokens_preserves_InvD DepositNonvacuity.before_InvD hrun⟩

def strengthenedBurnRun := (IdleCreditVault.burnStrategyTokens 1).run
  (DepositNonvacuity.before.enterHop DepositNonvacuity.before.thisAddress
    (strategyOf DepositNonvacuity.before))

theorem strengthenedBurn_succeeds : okB strengthenedBurnRun = true := by decide +kernel

theorem strengthenedBurn_nonvacuous : ∃ s t v, InvD s ∧
    IdleCreditVault.burnStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,t,h⟩ := ok_of_okB strengthenedBurn_succeeds
  have hrun : IdleCreditVault.burnStrategyTokens 1
      (DepositNonvacuity.before.enterHop DepositNonvacuity.before.thisAddress
        (strategyOf DepositNonvacuity.before)) = .success v t := run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,DepositNonvacuity.before_InvD,hrun,
    burnStrategyTokens_preserves_InvD DepositNonvacuity.before_InvD hrun⟩

/-- The generated parent's whenNotPaused modifier is a successful-entry fact. -/
theorem credit_deposit_unpaused {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256} {tr : Address}
    (h : IdleCDOCreditVault._deposit ctx amount tr s = .success v t) :
    s.readSlot IdleCDOCreditVault._paused.slot = 0 := by
  unfold IdleCDOCreditVault._deposit at h
  rw [if_pos rfl] at h
  peel p sp hp
  obtain ⟨hpv, hs⟩ := getStorage_inv hp
  obtain rfl := hs.symm
  peel _r sr hr
  have hb := (require_inv hr).1
  rw [hpv] at hb
  simpa using hb

theorem credit_depositAA_not_running {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256} (hi : InvD s)
    (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) :
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 := by
  unfold IdleCDOCreditVault.depositAA at h
  peel a s1 ha
  obtain ⟨-, hs⟩ := getStorageAddr_inv ha
  obtain rfl := hs.symm
  peel m sm hm
  exact hi.2.running_paused.not_running_of_unpaused (credit_deposit_unpaused hm)

theorem credit_depositBB_not_running {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256} (hi : InvD s)
    (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) :
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 := by
  unfold IdleCDOCreditVault.depositBB at h
  peel en s1 hen
  obtain ⟨-, hs⟩ := getStorage_inv hen
  obtain rfl := hs.symm
  peel _c s2 hc
  have hstate : s2 = s := by
    unfold IdleCDOCreditVault._checkNotAuthorized at hc
    split at hc
    · exact False.elim (revertCustomError_not_success hc)
    · exact (pure_success.mp hc).2.symm
  subst s2
  peel a s3 ha
  obtain ⟨-, hs3⟩ := getStorageAddr_inv ha
  obtain rfl := hs3.symm
  peel m sm hm
  exact hi.2.running_paused.not_running_of_unpaused (credit_deposit_unpaused hm)

theorem credit_depositAA_preserves_runningPaused {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : InvD s)
    (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) : RunningPaused t := by
  apply RunningPaused.of_not_running
  have hf := depositAA_frame href hi.1.deployment.cdo h
    (.slot IdleCDOEpochVariant.isEpochRunning.slot) (by simp [OwnAlias]) (by trivial)
    (by simp [DepositW,AccW,IdleCDOEpochVariant.isEpochRunning,
      trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot]; decide +kernel)
  exact hf.trans (credit_depositAA_not_running hi h)

theorem credit_depositBB_preserves_runningPaused {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : InvD s)
    (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) : RunningPaused t := by
  apply RunningPaused.of_not_running
  have hf := depositBB_frame href hi.1.deployment.cdo h
    (.slot IdleCDOEpochVariant.isEpochRunning.slot) (by simp [OwnAlias]) (by trivial)
    (by simp [DepositW,AccW,IdleCDOEpochVariant.isEpochRunning,
      trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot]; decide +kernel)
  exact hf.trans (credit_depositBB_not_running hi h)

theorem distinct_tranches_of_addrKeep {s t : ContractState} (hi : InvD s)
    (hf : AddrKeep s t) : aaOf t ≠ bbOf t := by
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hf.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hf.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
  simpa only [haa,hbb] using hi.2.tranches_distinct

theorem epoch_depositAA_preserves_distinctTranches {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : aaOf t ≠ bbOf t :=
  distinct_tranches_of_addrKeep hi ((epochDepositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_aa).of_jrnl
    (epochDepositAA_success href hi.1.deployment.cdo hkey h).2.2)

theorem epoch_depositBB_preserves_distinctTranches {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : aaOf t ≠ bbOf t :=
  distinct_tranches_of_addrKeep hi ((epochDepositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_bb).of_jrnl
    (epochDepositBB_success href hi.1.deployment.cdo hkey h).2.2.2)

theorem credit_depositAA_preserves_distinctTranches {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : InvD s)
    (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) : aaOf t ≠ bbOf t :=
  distinct_tranches_of_addrKeep hi ((depositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_aa).of_jrnl
    (depositAA_success href hi.1.deployment.cdo h).2)

theorem credit_depositBB_preserves_distinctTranches {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : InvD s)
    (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) : aaOf t ≠ bbOf t :=
  distinct_tranches_of_addrKeep hi ((depositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_bb).of_jrnl
    (depositBB_success href hi.1.deployment.cdo h).2.2)


theorem epoch_depositAA_strengthened_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧
    IdleCDOEpochVariant.depositAA ctx 1000000 s = .success v t ∧
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  have hi := DepositNonvacuity.before_InvD
  have hc : DepositNonvacuity.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf DepositNonvacuity.before = strat := by decide +kernel
  have ht : tokenOf DepositNonvacuity.before = tok := by decide +kernel
  have href : RefinesPareto ctx DepositNonvacuity.before.thisAddress
      (strategyOf DepositNonvacuity.before) (tokenOf DepositNonvacuity.before) := by
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hk : DepositNonvacuity.before.readAddrSlot keyringSlot = 0 := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB DepositNonvacuity.epochAA_succeeds
  have hrun : IdleCDOEpochVariant.depositAA ctx 1000000 DepositNonvacuity.before = .success v t :=
    run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,hi,href,hk,hrun,
    epoch_depositAA_not_running href hk hi hrun,
    epoch_depositAA_preserves_runningPaused href hk hi hrun,
    epoch_depositAA_preserves_distinctTranches href hk hi hrun⟩

theorem epoch_depositBB_strengthened_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧
    IdleCDOEpochVariant.depositBB ctx 1000000 s = .success v t ∧
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  have hi := DepositNonvacuity.before_InvD
  have hc : DepositNonvacuity.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf DepositNonvacuity.before = strat := by decide +kernel
  have ht : tokenOf DepositNonvacuity.before = tok := by decide +kernel
  have href : RefinesPareto ctx DepositNonvacuity.before.thisAddress
      (strategyOf DepositNonvacuity.before) (tokenOf DepositNonvacuity.before) := by
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hk : DepositNonvacuity.before.readAddrSlot keyringSlot = 0 := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB DepositNonvacuity.epochBB_succeeds
  have hrun : IdleCDOEpochVariant.depositBB ctx 1000000 DepositNonvacuity.before = .success v t :=
    run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,hi,href,hk,hrun,
    epoch_depositBB_not_running href hk hi hrun,
    epoch_depositBB_preserves_runningPaused href hk hi hrun,
    epoch_depositBB_preserves_distinctTranches href hk hi hrun⟩

theorem credit_depositAA_strengthened_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧
    IdleCDOCreditVault.depositAA ctx 1000000 s = .success v t ∧
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  have hi := DepositNonvacuity.before_InvD
  have hc : DepositNonvacuity.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf DepositNonvacuity.before = strat := by decide +kernel
  have ht : tokenOf DepositNonvacuity.before = tok := by decide +kernel
  have href : RefinesPareto ctx DepositNonvacuity.before.thisAddress
      (strategyOf DepositNonvacuity.before) (tokenOf DepositNonvacuity.before) := by
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hk : DepositNonvacuity.before.readAddrSlot keyringSlot = 0 := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB DepositNonvacuity.creditAA_succeeds
  have hrun : IdleCDOCreditVault.depositAA ctx 1000000 DepositNonvacuity.before = .success v t :=
    run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,hi,href,hk,hrun,
    credit_depositAA_not_running hi hrun,
    credit_depositAA_preserves_runningPaused href hi hrun,
    credit_depositAA_preserves_distinctTranches href hi hrun⟩

theorem credit_depositBB_strengthened_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧
    IdleCDOCreditVault.depositBB ctx 1000000 s = .success v t ∧
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  have hi := DepositNonvacuity.before_InvD
  have hc : DepositNonvacuity.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf DepositNonvacuity.before = strat := by decide +kernel
  have ht : tokenOf DepositNonvacuity.before = tok := by decide +kernel
  have href : RefinesPareto ctx DepositNonvacuity.before.thisAddress
      (strategyOf DepositNonvacuity.before) (tokenOf DepositNonvacuity.before) := by
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hk : DepositNonvacuity.before.readAddrSlot keyringSlot = 0 := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB DepositNonvacuity.creditBB_succeeds
  have hrun : IdleCDOCreditVault.depositBB ctx 1000000 DepositNonvacuity.before = .success v t :=
    run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,hi,href,hk,hrun,
    credit_depositBB_not_running hi hrun,
    credit_depositBB_preserves_runningPaused href hi hrun,
    credit_depositBB_preserves_distinctTranches href hi hrun⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
