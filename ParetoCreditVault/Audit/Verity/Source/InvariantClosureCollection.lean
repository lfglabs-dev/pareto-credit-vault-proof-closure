import ParetoCreditVault.Audit.Verity.Source.InvariantClosureInstantClaims

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem strategy_collectInstantWithdrawFunds_preserves_ClosureInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
    (hi : ClosureInvD s)
    (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    ClosureInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf,_⟩ := strategyTokenFrm_collectInstantWithdrawFunds s.thisAddress (strategyOf s) (tokenOf s) ctx amount
    _ v t (strategyTokenState_enter hi.1.1.1.1) h
  have hslots : ∀ n, n ≠ 212 → t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n := by
    by_cases hz : amount = 0
    · subst amount; rw [CollectionClosure.instant_collect_zero h]; intro _ _; rfl
    · obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ := CollectionClosure.instant_collection_frames_repaired hi.1.1.1.phase4 hz h
      exact hs
  have hmaps : ∀ k, k.isPlainNonSlot = true →
      t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k := by
    by_cases hz : amount = 0
    · subst amount; rw [CollectionClosure.instant_collect_zero h]; intro _ _; rfl
    · obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ := CollectionClosure.instant_collection_frames_repaired hi.1.1.1.phase4 hz h
      exact hm
  have hs (n : Nat) (hp : n = 216 ∨ n = 224 ∨ n = 225) :
      t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n := by
    apply hslots n
    rcases hp with rfl | rfl | rfl <;> decide +kernel
  refine ⟨⟨strategy_collectInstantWithdrawFunds_preserves_TrancheInvD hi.1.1 h,
    hi.1.2.transport (defaultPhaseFrame_of_strategyTokenFrame hi.1.1.1 hf hs)⟩,?_⟩
  apply lossPriceEpochs_exit hi.1.1.1 hf.addr
  have hp := lossPriceEpochs_enter hi.2
  intro e hn
  have hm : t.readMapUint 230 e = (s.enterHop s.thisAddress (strategyOf s)).readMapUint 230 e :=
    hmaps (.mapUint 230 e) rfl
  rw [hslots 216 (by decide +kernel)]
  exact hp e (by simpa only [hm] using hn)
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DefaultPhaseWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem funding_ClosureInvD : ClosureInvD TrancheWitness.fundingBefore := by
  have hd : TrancheWitness.fundingBefore.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
  have hf : ¬ recoveryFinalized TrancheWitness.fundingBefore := by unfold recoveryFinalized; decide +kernel
  have hp : DefaultPhase TrancheWitness.fundingBefore :=
    ⟨fun h => False.elim (hf h),fun h => False.elim (hf h),
      fun h => False.elim (h hd),fun h _ => False.elim (h hd)⟩
  refine ⟨⟨TrancheWitness.funding_TrancheInvD,hp⟩,lossPriceEpochs_of_zero ?_⟩
  have hs : strategyOf TrancheWitness.fundingBefore = strat := by decide +kernel
  have hsn : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  intro e
  rw [hs]
  simp [TrancheWitness.fundingBefore,FundingNonvacuity.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
    ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hsn,ht,hc,ha,hb]

theorem instantCollection_closure_nonvacuous : ∃ s t v, ClosureInvD s ∧
    IdleCreditVault.collectInstantWithdrawFunds ctx 1
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    ClosureInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hok : okB ((IdleCreditVault.collectInstantWithdrawFunds ctx 1).run
    (TrancheWitness.fundingBefore.enterHop TrancheWitness.fundingBefore.thisAddress (strategyOf TrancheWitness.fundingBefore))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨TrancheWitness.fundingBefore,t,v,funding_ClosureInvD,hr,
    strategy_collectInstantWithdrawFunds_preserves_ClosureInvD funding_ClosureInvD hr⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.DefaultPhaseWitness
