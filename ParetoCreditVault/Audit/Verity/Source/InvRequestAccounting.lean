import ParetoCreditVault.Audit.Verity.Source.InvRequestDispatch

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps APR0Closure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Exactly the strategy APR0 clauses, with the CDO phase observations fixed
at the enclosing transaction boundary. -/
def RequestAPR0Domain (strat : Address) (defaulted endDate : Uint256) (s : ContractState) : Prop :=
  let a := s.enterHop s.thisAddress strat
  ActivePhaseAccounting a defaulted ∧ ActiveStampRange a ∧ ActiveClosedPool a endDate defaulted

theorem requestAPR0Domain_of_frame {s t : ContractState} {strat : Address} {d e : Uint256}
    (hi : RequestAPR0Domain strat d e s)
    (hs : ∀ n, n = 216 ∨ n = 218 →
      t.storageWords (.contractSlot strat.toNat n) = s.storageWords (.contractSlot strat.toNat n))
    (hm : ∀ (u : Address) o, o = 0 ∨ o = 1 →
      t.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] o)) =
      s.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] o))) :
    RequestAPR0Domain strat d e t := by
  have he (n : Nat) (hn : n = 216 ∨ n = 218) :
      (t.enterHop t.thisAddress strat).readSlot n = (s.enterHop s.thisAddress strat).readSlot n := by
    simp only [ContractState.readSlot,ContractState.storage]
    rw [ClaimCore.enterHop_slot,ClaimCore.enterHop_slot,hs n hn]
  have hw (u : Address) (o : Nat) (ho : o = 0 ∨ o = 1) :
      (t.enterHop t.thisAddress strat).readMapChain 219 [u.toNat] o =
      (s.enterHop s.thisAddress strat).readMapChain 219 [u.toNat] o := by
    dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
    rw [ClaimCore.enterHop_plainNonSlot t _ _ _ rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ _ rfl,hm u o ho]
  refine ⟨phase_of_frame d hi.1 (he 218 (Or.inr rfl)) (he 216 (Or.inl rfl)) (fun u o ho => hw u o (by omega)),
    stampRange_of_frame hi.2.1 (he 216 (Or.inl rfl)) (fun u o ho => hw u o (by omega)),?_⟩
  unfold ActiveClosedPool activeOpenPrincipal
  simp only [he 218 (Or.inr rfl),he 216 (Or.inl rfl),hw _ 0 (Or.inl rfl),hw _ 1 (Or.inr rfl)]
  exact hi.2.2

theorem requestAPR0Domain_of_closure {s : ContractState} (hi : ClosureInvD s) :
    RequestAPR0Domain (strategyOf s) (s.readSlot IdleCDOEpochVariant.defaulted.slot)
      (s.readSlot IdleCDOEpochVariant.epochEndDate.slot) s := by
  have hs (n : Nat) : (s.enterHop s.thisAddress (strategyOf s)).readSlot n =
      s.storageWords (.contractSlot (strategyOf s).toNat n) := ClaimCore.enterHop_slot s _ _ n
  have hm (u : Address) (o : Nat) :
      (s.enterHop s.thisAddress (strategyOf s)).readMapChain 219 [u.toNat] o =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) := by
    exact ClaimCore.enterHop_plainNonSlot s _ _ _ rfl
  refine ⟨?_,?_,?_⟩
  · unfold ActivePhaseAccounting ActiveAPR0Accounting activeOpenPrincipal
    simp only [hs,hm]
    exact hi.1.1.1.2.apr0
  · intro u
    simp only [hs,hm]
    exact hi.1.1.1.2.stamp_range u
  · unfold ActiveClosedPool activeOpenPrincipal
    simp only [hs,hm]
    exact hi.1.1.1.2.closed_pool

/-- APR0 accounting and the closed-pool clause follow the actual strategy call;
no intermediate deployment, price or tranche invariant is assumed. -/
theorem strategyRequestWithdraw_preserves_APR0Domain
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {v : Unit} {amount principal d e : Uint256} {user : Address}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hi : RequestAPR0Domain strat d e s) (he : e = s.readSlot 290)
    (hinit : s.storageWords (.contractSlot strat.toNat 231) ≠ 0)
    (h : IdleCDOEpochVariant._strategyRequestWithdraw ctx strat amount user principal s = .success v t) :
    RequestAPR0Domain strat d e t := by
  unfold IdleCDOEpochVariant._strategyRequestWithdraw at h
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hw.ne_strat).mp h
  have hn := natne hw.ne_strat
  have hinit' : (s.enterHop s.thisAddress strat).readSlot 231 ≠ 0 := by
    simp only [ContractState.readSlot,ContractState.storage]
    rw [ClaimCore.enterHop_slot]; exact hinit
  have hne : (s.enterHop s.thisAddress strat).thisAddress ≠ s.thisAddress := hw.ne_strat.symm
  have hp := public_request_preserves_domain href amount user principal d hi.1 hi.2.1
    (by rfl) hne hinit' hq
  have hend : (s.enterHop s.thisAddress strat).storageWords (.contractSlot s.thisAddress.toNat 290) = e := by
    rw [he]
    simp [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
      ContractState.readSlot,ContractState.storage,hn]
  have hc := public_request_preserves_closedPool href amount user principal d
    (by simpa only [hend] using hi.2.2) (by rfl) hne hinit' hq
  rw [hend] at hc
  have hs (n : Nat) :
      ((s.exitHop q s.thisAddress strat).enterHop (s.exitHop q s.thisAddress strat).thisAddress strat).readSlot n =
      q.readSlot n := by
    simp only [ContractState.readSlot,ContractState.storage]
    rw [ClaimCore.enterHop_slot,ClaimCore.exitHop_contractSlot_callee s q _ _ hn]
  have hm (u : Address) (o : Nat) :
      ((s.exitHop q s.thisAddress strat).enterHop (s.exitHop q s.thisAddress strat).thisAddress strat).readMapChain 219 [u.toNat] o =
      q.readMapChain 219 [u.toNat] o := by
    dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
    rw [ClaimCore.enterHop_plainNonSlot _ _ _ _ rfl,
      ClaimCore.exitHop_scoped_callee s q _ _ hn _ rfl]
  refine ⟨?_,?_,?_⟩
  · unfold ActivePhaseAccounting ActiveAPR0Accounting activeOpenPrincipal
    simp only [hs,hm]
    exact hp.1
  · intro u
    simp only [hs,hm]
    exact hp.2 u
  · unfold ActiveClosedPool activeOpenPrincipal
    simp only [hs,hm]
    exact hc

theorem epochPrelude_preserves_APR0Domain {s : ContractState} {d e : Uint256}
    (hw : DeploymentWiring s) (hi : RequestAPR0Domain (strategyOf s) d e s) :
    RequestAPR0Domain (strategyOf s) d e (epochPrelude s (strategyOf s) (tokenOf s)) := by
  apply requestAPR0Domain_of_frame hi
  · intro n hn
    exact prelude_frame hw.cdo _ (by simp [OwnAlias,natne hw.cdo.ne_strat.symm])
      (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])
  · intro u o ho
    exact prelude_frame hw.cdo _ (by simp [OwnAlias,natne hw.cdo.ne_strat.symm])
      (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [AccW]) (by simp [SkimW])

theorem withdrawOps_preserves_APR0Domain {s : ContractState} {strat : Address} {d e : Uint256}
    (tr : Address) (amount und : Uint256) (hne : s.thisAddress ≠ strat)
    (hi : RequestAPR0Domain strat d e s) : RequestAPR0Domain strat d e (withdrawOpsState s tr amount und) := by
  have hn := natne hne.symm
  apply requestAPR0Domain_of_frame hi
  · intro n hn'
    rcases hn' with rfl | rfl
    all_goals exact withdrawOps_frame s tr amount und _ (by simp [OwnAlias,hn]) (by simp [WfKey]) (by simp)
  · intro u o ho
    exact withdrawOps_frame s tr amount und _ (by simp [OwnAlias,hn])
      (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp)

theorem requestAPR0Domain_to_clauses {s : ContractState}
    (hi : RequestAPR0Domain (strategyOf s) (s.readSlot IdleCDOEpochVariant.defaulted.slot)
      (s.readSlot IdleCDOEpochVariant.epochEndDate.slot) s) :
    PhaseAPR0Accounting s ∧ APR0StampRange s ∧ ClosedPoolAPR0 s := by
  have hs (n : Nat) : (s.enterHop s.thisAddress (strategyOf s)).readSlot n =
      s.storageWords (.contractSlot (strategyOf s).toNat n) := ClaimCore.enterHop_slot s _ _ n
  have hm (u : Address) (o : Nat) :
      (s.enterHop s.thisAddress (strategyOf s)).readMapChain 219 [u.toNat] o =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) := by
    exact ClaimCore.enterHop_plainNonSlot s _ _ _ rfl
  have ha := hi.1
  have hr := hi.2.1
  have hc := hi.2.2
  unfold ActivePhaseAccounting ActiveAPR0Accounting activeOpenPrincipal at ha
  simp only [hs,hm] at ha
  unfold ActiveClosedPool activeOpenPrincipal at hc
  simp only [hs,hm] at hc
  exact ⟨ha,fun u => by simpa only [hs,hm] using hr u,hc⟩

namespace InvRequestAccountingWitness
open Steps.Witness

theorem hop_nonvacuous : ∃ s t, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    RequestAPR0Domain (strategyOf s) (s.readSlot IdleCDOEpochVariant.defaulted.slot) (s.readSlot 290) s ∧
    s.storageWords (.contractSlot (strategyOf s).toNat 231) ≠ 0 ∧ (1 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._strategyRequestWithdraw ctx (strategyOf s) 1 user 1 s = .success () t ∧
    RequestAPR0Domain (strategyOf s) (s.readSlot IdleCDOEpochVariant.defaulted.slot) (s.readSlot 290) t := by
  obtain ⟨s,t,hi,href,hw,_,hinit,hn,h,_⟩ := InvRequestHopWitness.nonvacuous
  have hd := requestAPR0Domain_of_closure hi
  exact ⟨s,t,hi,href,hw,hd,hinit,hn,h,
    strategyRequestWithdraw_preserves_APR0Domain href hw hd rfl hinit h⟩

end InvRequestAccountingWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
