import ParetoCreditVault.Audit.Verity.Source.InvStopPhase
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochDefaultStopped

/-! I-a stop: DefaultPhase, LossPriceEpochs and RunningEndDate at the full
stopEpoch / stopEpochWithDuration transaction boundary, on every branch
(cash, loss, minted, APR0, close-pool, borrower-default catch).

Domain: `EpochClosureInvD = ClosureInvD ∧ RunningEndDate`. Bare `ClosureInvD`
is not inductive for stop: `StopZeroEndCE` is a kernel-checked running pool with
zero end date whose actual stop takes the default catch and breaks
DefaultPhase. That pre-state is unreachable: startEpoch writes a nonzero end date
(`startEpoch_nonzero_endDate`) and RunningEndDate is established at deployment
and preserved (`InvariantEpochEnd`). -/

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- DefaultPhase is recovered after any CDO continuation that keeps the
phase words, keeps the strategy address and leaves the pool stopped. -/
theorem DefaultPhase.of_stopWords {u t : ContractState} (hi : DefaultPhase u)
    (hfin : ¬ recoveryFinalized u)
    (hr : StopWords OwnPb u t) (hs : strategyOf t = strategyOf u)
    (hne : (strategyOf u).toNat ≠ u.thisAddress.toNat)
    (hst : EpochStopped t) (hde : DEPost t) : DefaultPhase t := by
  have hf : ¬ recoveryFinalized t := by
    unfold recoveryFinalized at hfin ⊢
    rw [hs, hr.foreign _ 225 hne (Or.inl rfl)]
    exact hfin
  exact ⟨fun h => absurd h hf, fun h => absurd h hf, fun _ => hst, fun hd _ => hde hd⟩

/-- Entry facts of a successful stop on the phase domain. -/
theorem stop_entry_DEPre (ctx : Contracts.ExecutableCallContext) (apr interest loss : Uint256)
    {s t : ContractState} (hw : DeploymentWiring s) (hp : DefaultPhase s) (he : RunningEndDate s)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t) :
    DEPre s ∧ ¬ recoveryFinalized s := by
  have hrun := (stopEpoch_entry_success ctx apr interest loss s t hw.programmable_zero h).1
  have hd0 : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
    by_contra hd
    exact hrun (hp.defaulted_stopped hd)
  exact ⟨⟨hd0, he hrun, hw.programmable_zero⟩, fun hf => hp.finalized_defaulted hf hd0⟩

theorem stop_strategy_eq (ctx : Contracts.ExecutableCallContext) (apr interest loss : Uint256)
    {s t : ContractState} (hw : DeploymentWiring s)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t) :
    strategyOf t = strategyOf s := by
  have hr := (lossStop_internal_lifecycleScope (strategyOf s) (tokenOf s) (aaOf s)
    ctx apr interest loss s () t (deployment_stopInv hw) h).1
  unfold strategyOf
  exact congrArg wordToAddress (hr.1.addr.keys (.addr strategySlot) trivial)

theorem strategy_ne_this {s : ContractState} (hw : DeploymentWiring s) :
    (strategyOf s).toNat ≠ s.thisAddress.toNat :=
  natne (deployment_stopInv hw).base.this_ne_strat.symm

/-- Internal `_stopEpoch`, every branch: DefaultPhase is preserved. -/
theorem full_stopEpoch_preserves_DefaultPhase (ctx : Contracts.ExecutableCallContext)
    (apr interest loss : Uint256) {s t : ContractState}
    (hw : DeploymentWiring s) (hp : DefaultPhase s) (he : RunningEndDate s)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t) :
    DefaultPhase t := by
  obtain ⟨hpre, hfin⟩ := stop_entry_DEPre ctx apr interest loss hw hp he h
  exact DefaultPhase.of_stopWords hp hfin
    (stopEpoch_stopWords ctx apr interest loss s () t trivial h).1
    (stop_strategy_eq ctx apr interest loss hw h) (strategy_ne_this hw)
    (full_stopEpoch_stopped ctx apr interest loss (deployment_stopInv hw) h)
    (stopEpoch_de_post ctx apr interest loss hpre h)

theorem stopEpoch_preserves_DefaultPhase (ctx : Contracts.ExecutableCallContext)
    (apr interest : Uint256) {s t : ContractState}
    (hw : DeploymentWiring s) (hp : DefaultPhase s) (he : RunningEndDate s)
    (h : IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success () t) :
    DefaultPhase t :=
  full_stopEpoch_preserves_DefaultPhase ctx apr interest 0 hw hp he
    (by simpa only [IdleCDOEpochVariant.stopEpoch] using h)

theorem duration_tail_stopWords (ctx : Contracts.ExecutableCallContext) (apr duration : Uint256)
    {u t : ContractState} (rd : List Uint256)
    (h : IdleCDOEpochVariant._setScaledApr ctx apr
      ({ u with returndata := rd }.writeSlot IdleCDOEpochVariant.epochDuration.slot duration
        |>.writeSlot IdleCDOEpochVariant.bufferPeriod.slot
          (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot)) = .success () t) :
    StopWords OwnDE u t := by
  have h1 := (stopWords_calls (O := OwnDE) u u.calls rd trivial).1
  have h2 := (stopWords_write (O := OwnDE) IdleCDOEpochVariant.epochDuration.slot duration
    (by unfold OwnDE; decide) { u with returndata := rd } trivial).1
  have h3 := (stopWords_write (O := OwnDE) IdleCDOEpochVariant.bufferPeriod.slot
    (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot) (by unfold OwnDE; decide) _ trivial).1
  have h4 := (setScaledApr_stopWords ctx apr _ () t trivial h).1
  exact (stopWordsFrm OwnDE).trans h1 ((stopWordsFrm OwnDE).trans h2 ((stopWordsFrm OwnDE).trans h3 h4))

/-- Public stopEpochWithDuration, every branch: DefaultPhase is preserved. -/
theorem stopEpochWithDuration_preserves_DefaultPhase (ctx : Contracts.ExecutableCallContext)
    (apr interest duration loss : Uint256) {s t : ContractState}
    (hw : DeploymentWiring s) (hp : DefaultPhase s) (he : RunningEndDate s)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) :
    DefaultPhase t := by
  obtain ⟨u, hu, halt | hupdate⟩ := stopEpoch_duration_success ctx apr interest duration loss s t h
  · obtain ⟨-, rfl⟩ := halt
    exact full_stopEpoch_preserves_DefaultPhase ctx apr interest loss hw hp he hu
  · obtain ⟨-, rd, hscaled⟩ := hupdate
    obtain ⟨hpre, hfin⟩ := stop_entry_DEPre ctx apr interest loss hw hp he hu
    have hru := (stopEpoch_stopWords ctx apr interest loss s () u trivial hu).1
    have hde := stopEpoch_de_post ctx apr interest loss hpre hu
    have hrt := duration_tail_stopWords ctx apr duration rd hscaled
    have hr : StopWords OwnPb s t :=
      ⟨hrt.this_eq.trans hru.this_eq,
        fun n hn => (hrt.own n (Or.inr (Or.inr hn))).trans (hru.own n hn),
        fun c n hc hn => (hrt.foreign c n (by rw [hru.this_eq]; exact hc) hn).trans (hru.foreign c n hc hn)⟩
    have hwhole := (cdo_duration_lifecycleScope (strategyOf s) (tokenOf s) (aaOf s)
      ctx apr interest duration loss s () t (deployment_stopInv hw) h).1
    have hst : strategyOf t = strategyOf s := by
      unfold strategyOf
      exact congrArg wordToAddress (hwhole.1.addr.keys (.addr strategySlot) trivial)
    refine DefaultPhase.of_stopWords hp hfin hr hst (strategy_ne_this hw)
      (stopEpochWithDuration_stopped ctx apr interest duration loss hw h) ?_
    intro hd
    rw [hrt.own _ (by unfold OwnDE; decide)] at hd ⊢
    exact hde hd

/-- Every non-InvD conjunct of EpochClosureInvD after a successful public stop. -/
theorem stopEpoch_phase_post (ctx : Contracts.ExecutableCallContext) (apr interest : Uint256)
    {s t : ContractState} (hi : EpochClosureInvD s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success () t) :
    DefaultPhase t ∧ LossPriceEpochs t ∧ RunningEndDate t := by
  have hw := hi.1.1.1.1.1.deployment
  exact ⟨stopEpoch_preserves_DefaultPhase ctx apr interest hw hi.1.1.2 hi.2 h,
    stopEpoch_preserves_LossPriceEpochs ctx apr interest hw hi.1.2 href h,
    wired_stopEpoch_RunningEndDate ctx apr interest hw h⟩

theorem stopEpochWithDuration_phase_post (ctx : Contracts.ExecutableCallContext)
    (apr interest duration loss : Uint256) {s t : ContractState} (hi : EpochClosureInvD s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) :
    DefaultPhase t ∧ LossPriceEpochs t ∧ RunningEndDate t := by
  have hw := hi.1.1.1.1.1.deployment
  exact ⟨stopEpochWithDuration_preserves_DefaultPhase ctx apr interest duration loss hw hi.1.1.2 hi.2 h,
    stopEpochWithDuration_preserves_LossPriceEpochs ctx apr interest duration loss hw hi.1.2 href h,
    wired_duration_RunningEndDate ctx apr interest duration loss hw h⟩

/-- Conditional composition, explicitly assuming the post-state TrancheInvD
(= InvD ∧ TrancheConsistency). Proving that premise from the entry invariant
and successful stop is the remaining B4 obligation; this theorem is not a
full preservation law. -/
theorem stopEpoch_EpochClosureInvD_of_tranche (ctx : Contracts.ExecutableCallContext)
    (apr interest : Uint256) {s t : ContractState} (hi : EpochClosureInvD s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success () t)
    (htr : TrancheInvD t) : EpochClosureInvD t := by
  obtain ⟨hp, hl, he⟩ := stopEpoch_phase_post ctx apr interest hi href h
  exact ⟨⟨⟨htr, hp⟩, hl⟩, he⟩

theorem stopEpochWithDuration_EpochClosureInvD_of_tranche (ctx : Contracts.ExecutableCallContext)
    (apr interest duration loss : Uint256) {s t : ContractState} (hi : EpochClosureInvD s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t)
    (htr : TrancheInvD t) : EpochClosureInvD t := by
  obtain ⟨hp, hl, he⟩ := stopEpochWithDuration_phase_post ctx apr interest duration loss hi href h
  exact ⟨⟨⟨htr, hp⟩, hl⟩, he⟩

/-- Cash/duration support for the phase laws: all their entry hypotheses
are inhabited jointly. This does not assert pre-EpochClosureInvD; the stronger
full-candidate branch witness remains open. -/
theorem stop_phase_cash_duration_nonvacuous :
    ∃ s t u, DeploymentWiring s ∧ DefaultPhase s ∧ RunningEndDate s ∧
      DEPre s ∧
      RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      IdleCDOEpochVariant.stopEpoch Steps.Witness.ctx 0 0 s = .success () t ∧
      IdleCDOEpochVariant.stopEpochWithDuration Steps.Witness.ctx 0 0 1 0 s = .success () u ∧
      DefaultPhase t ∧ DefaultPhase u := by
  let s := FullStopWitness.wiredBefore
  have hw : DeploymentWiring s := FullStopWitness.wired_before
  have hd : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
  have hf : ¬ recoveryFinalized s := by unfold recoveryFinalized; decide +kernel
  have hp : DefaultPhase s :=
    ⟨fun h => False.elim (hf h), fun h => False.elim (hf h),
      fun h => False.elim (h hd), fun h _ => False.elim (h hd)⟩
  have he : RunningEndDate s := by
    intro _
    decide +kernel
  have h := FullStopWitness.wired_success
  have hu := FullStopWitness.wired_duration_success
  exact ⟨s, FullStopWitness.wiredAfter, FullStopWitness.wiredDurationAfter,
    hw, hp, he, (stop_entry_DEPre Steps.Witness.ctx 0 0 0 hw hp he
      (by simpa only [IdleCDOEpochVariant.stopEpoch] using h)).1,
    pareto_refines _ _ _, h, hu,
    stopEpoch_preserves_DefaultPhase Steps.Witness.ctx 0 0 hw hp he h,
    stopEpochWithDuration_preserves_DefaultPhase Steps.Witness.ctx 0 0 1 0 hw hp he hu⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
