import ParetoCreditVault.Audit.Verity.Source.InvariantClosureShares

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem defaultPhaseFrame_of_strategyTokenFrame {s t : ContractState}
    (hi : InvD s)
    (hf : StrategyTokenFrame (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) t)
    (hs : ∀ n, n = 216 ∨ n = 224 ∨ n = 225 →
      t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n) :
    DefaultPhaseFrame s (s.exitHop t s.thisAddress (strategyOf s)) := by
  let out := s.exitHop t s.thisAddress (strategyOf s)
  have hn := natne hi.1.deployment.cdo.ne_strat
  have ha : AddrKeep s out := by
    have hh := AddrKeep.hop (f := fun _ => t) hn hf.addr
    exact ⟨rfl,rfl,hh.keys⟩
  have hst : strategyOf out = strategyOf s := congrArg wordToAddress
    (ha.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  have ho (n : Nat) (hp : n = 216 ∨ n = 224 ∨ n = 225) :
      out.storageWords (.contractSlot (strategyOf out).toNat n) =
        s.storageWords (.contractSlot (strategyOf s).toNat n) := by
    rw [hst,ClaimCore.exitHop_contractSlot_callee s t _ _ hn]
    change t.readSlot n = _
    rw [hs n hp]; exact ClaimCore.enterHop_slot s _ _ n
  exact ⟨by
      change recoveryFinalized out ↔ recoveryFinalized s
      unfold recoveryFinalized
      rw [ho 225 (Or.inr (Or.inr rfl))],
    ho 216 (Or.inl rfl),ho 224 (Or.inr (Or.inl rfl)),
    strategyToken_exit_callerSlot hi.1 hf _,strategyToken_exit_callerSlot hi.1 hf _,
    strategyToken_exit_callerSlot hi.1 hf _⟩

theorem strategy_claimInstantWithdrawRequest_preserves_ClosureInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Unit}
    (hi : ClosureInvD s)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    ClosureInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf,_⟩ := strategyTokenFrm_claimInstantWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
    _ v t (strategyTokenState_enter hi.1.1.1.1) h
  have hSU : (s.enterHop s.thisAddress (strategyOf s)).thisAddress.toNat ≠
      ((s.enterHop s.thisAddress (strategyOf s)).readAddrSlot 204).toNat := by
    have hw := strategyTokenState_enter hi.1.1.1.1
    rw [hw.this_eq,hw.underlying_eq]; exact hw.ne_token
  have hs (n : Nat) (hp : n = 216 ∨ n = 224 ∨ n = 225) :
      t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n := by
    apply Steps.claimInstantWithdrawRequest_frame hSU h (.slot n) (Or.inl rfl)
    intro e
    rcases hp with rfl | rfl | rfl <;> simp [Steps.DefaultInstantKey]
  refine ⟨⟨strategy_claimInstantWithdrawRequest_preserves_TrancheInvD hi.1.1 h,
    hi.1.2.transport (defaultPhaseFrame_of_strategyTokenFrame hi.1.1.1 hf hs)⟩,?_⟩
  apply lossPriceEpochs_exit hi.1.1.1 hf.addr
  have hp := lossPriceEpochs_enter hi.2
  intro e hn
  have hm : t.readMapUint 230 e = (s.enterHop s.thisAddress (strategyOf s)).readMapUint 230 e :=
    Steps.claimInstantWithdrawRequest_frame hSU h (.mapUint 230 e) (Or.inr rfl)
      (by intro epoch; simp [Steps.DefaultInstantKey])
  rw [hs 216 (Or.inl rfl)]
  exact hp e (by simpa only [hm] using hn)

theorem cdo_claimInstantWithdrawRequest_preserves_ClosureInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : ClosureInvD s)
    (h : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) :
    ClosureInvD t := by
  simp only [IdleCDOEpochVariant.claimInstantWithdrawRequest,
    IdleCDOEpochVariant._strategyClaimInstantWithdrawRequest] at h
  peel allowed q1 hAllowed
  obtain ⟨rfl,rfl⟩ := getStorage_inv hAllowed
  peel guard q2 hGuard
  cases guard
  obtain ⟨_,rfl⟩ := Steps.stopEpoch_checkNotAllowed_success _ _ _ hGuard
  peel strat q3 hStrat
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
  peel sender q4 hSender
  obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.1.1.1.deployment.cdo.ne_strat).mp h
  exact strategy_claimInstantWithdrawRequest_preserves_ClosureInvD hi hq
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DefaultPhaseWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem claim_ClosureInvD : ClosureInvD TrancheWitness.claimBefore := by
  have hd : TrancheWitness.claimBefore.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
  have hf : ¬ recoveryFinalized TrancheWitness.claimBefore := by unfold recoveryFinalized; decide +kernel
  have hp : DefaultPhase TrancheWitness.claimBefore :=
    ⟨fun h => False.elim (hf h),fun h => False.elim (hf h),
      fun h => False.elim (h hd),fun h _ => False.elim (h hd)⟩
  refine ⟨⟨TrancheWitness.claim_TrancheInvD,hp⟩,lossPriceEpochs_of_zero ?_⟩
  have hs : strategyOf TrancheWitness.claimBefore = strat := by decide +kernel
  have hsn : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  intro e
  rw [hs]
  simp [TrancheWitness.claimBefore,ClaimNonvacuity.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
    ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hsn,ht,hc,ha,hb]

theorem instantClaim_closure_nonvacuous : ∃ s t v, ClosureInvD s ∧
    IdleCreditVault.claimInstantWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    ClosureInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hok : okB ((IdleCreditVault.claimInstantWithdrawRequest ctx user).run
    (TrancheWitness.claimBefore.enterHop TrancheWitness.claimBefore.thisAddress (strategyOf TrancheWitness.claimBefore))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨TrancheWitness.claimBefore,t,v,claim_ClosureInvD,hr,
    strategy_claimInstantWithdrawRequest_preserves_ClosureInvD claim_ClosureInvD hr⟩

theorem cdoInstantClaim_closure_nonvacuous : ∃ s t v, ClosureInvD s ∧
    IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t ∧ ClosureInvD t := by
  have hok : okB ((IdleCDOEpochVariant.claimInstantWithdrawRequest ctx).run TrancheWitness.claimBefore) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨TrancheWitness.claimBefore,t,v,claim_ClosureInvD,hr,
    cdo_claimInstantWithdrawRequest_preserves_ClosureInvD claim_ClosureInvD hr⟩

theorem strategyToken_phaseFrame_nonvacuous : ∃ s t,
    ClosureInvD s ∧ StrategyTokenFrame (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) t ∧
    (∀ n, n = 216 ∨ n = 224 ∨ n = 225 →
      t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n) ∧
    DefaultPhaseFrame s (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨s,t,v,hi,h,ho⟩ := instantClaim_closure_nonvacuous
  obtain ⟨hf,_⟩ := strategyTokenFrm_claimInstantWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
    _ v t (strategyTokenState_enter hi.1.1.1.1) h
  have hSU : (s.enterHop s.thisAddress (strategyOf s)).thisAddress.toNat ≠
      ((s.enterHop s.thisAddress (strategyOf s)).readAddrSlot 204).toNat := by
    have hw := strategyTokenState_enter hi.1.1.1.1
    rw [hw.this_eq,hw.underlying_eq]; exact hw.ne_token
  have hs (n : Nat) (hp : n = 216 ∨ n = 224 ∨ n = 225) :
      t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n := by
    apply Steps.claimInstantWithdrawRequest_frame hSU h (.slot n) (Or.inl rfl)
    intro e
    rcases hp with rfl | rfl | rfl <;> simp [Steps.DefaultInstantKey]
  exact ⟨s,t,hi,hf,hs,defaultPhaseFrame_of_strategyTokenFrame hi.1.1.1 hf hs⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.DefaultPhaseWitness
