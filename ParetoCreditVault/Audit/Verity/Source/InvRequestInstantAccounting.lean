import ParetoCreditVault.Audit.Verity.Source.InvRequestReceiptsDispatch
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps InstantRequestClosure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Full epoch bucket accounting in the strategy coordinate, including past epochs. -/
def RequestInstantDomain (strat : Address) (s : ContractState) : Prop :=
  ActiveInstantAccounting (s.enterHop s.thisAddress strat)

theorem requestInstantDomain_of_frame {s t : ContractState} {strat : Address}
    (hi : RequestInstantDomain strat s)
    (hm : ∀ e, t.storageWords (.scoped strat.toNat (.mapUint 229 e)) =
      s.storageWords (.scoped strat.toNat (.mapUint 229 e)))
    (hc : ∀ (u : Address) (e : Uint256), t.storageWords (.scoped strat.toNat (.mapChain 228 [u.toNat,e.val] 0)) =
      s.storageWords (.scoped strat.toNat (.mapChain 228 [u.toNat,e.val] 0))) :
    RequestInstantDomain strat t := by
  intro e
  have hmap : (t.enterHop t.thisAddress strat).readMapUint 229 e = (s.enterHop s.thisAddress strat).readMapUint 229 e := by
    dsimp only [ContractState.readMapUint,ContractState.storageMapUint]
    rw [ClaimCore.enterHop_plainNonSlot t _ _ _ rfl,ClaimCore.enterHop_plainNonSlot s _ _ _ rfl,hm]
  have hchain (u : Address) : (t.enterHop t.thisAddress strat).readMapChain 228 [u.toNat,e.val] 0 =
      (s.enterHop s.thisAddress strat).readMapChain 228 [u.toNat,e.val] 0 := by
    dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
    rw [ClaimCore.enterHop_plainNonSlot t _ _ _ rfl,ClaimCore.enterHop_plainNonSlot s _ _ _ rfl,hc]
  unfold activeInstantBucket
  simp only [hmap,hchain]
  exact hi e

theorem requestInstantDomain_of_closure {s : ContractState} (hi : ClosureInvD s) :
    RequestInstantDomain (strategyOf s) s := by
  intro e
  unfold activeInstantBucket
  dsimp only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readMapChain,ContractState.storageMapChain]
  rw [ClaimCore.enterHop_plainNonSlot s _ _ (.mapUint 229 e) rfl]
  simp_rw [ClaimCore.enterHop_plainNonSlot s _ _ (.mapChain 228 _ 0) rfl]
  exact hi.1.1.1.2.instant_epochs e

theorem requestInstantDomain_of_active_exit {s q : ContractState} {strat : Address}
    (hne : s.thisAddress ≠ strat) (hi : ActiveInstantAccounting q) :
    RequestInstantDomain strat (s.exitHop q s.thisAddress strat) := by
  have hn := natne hne
  let out := s.exitHop q s.thisAddress strat
  intro e
  have hm : (out.enterHop out.thisAddress strat).readMapUint 229 e = q.readMapUint 229 e := by
    dsimp only [ContractState.readMapUint,ContractState.storageMapUint]
    rw [ClaimCore.enterHop_plainNonSlot out _ _ _ rfl,ClaimCore.exitHop_scoped_callee s q _ _ hn _ rfl]
  have hc (u : Address) : (out.enterHop out.thisAddress strat).readMapChain 228 [u.toNat,e.val] 0 =
      q.readMapChain 228 [u.toNat,e.val] 0 := by
    dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
    rw [ClaimCore.enterHop_plainNonSlot out _ _ _ rfl,ClaimCore.exitHop_scoped_callee s q _ _ hn _ rfl]
  change ((out.enterHop out.thisAddress strat).readMapUint 229 e).val =
    activeInstantBucket (out.enterHop out.thisAddress strat) e
  unfold activeInstantBucket
  simp only [hm,hc]
  exact hi e

theorem strategyRequestWithdraw_preserves_instantDomain
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {v : Unit} {amount principal : Uint256} {user : Address}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hi : RequestInstantDomain strat s)
    (h : IdleCDOEpochVariant._strategyRequestWithdraw ctx strat amount user principal s = .success v t) :
    RequestInstantDomain strat t := by
  unfold IdleCDOEpochVariant._strategyRequestWithdraw at h
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hw.ne_strat).mp h
  have hf := strategy_requestWithdraw_frame href amount user principal (by rfl) hw.ne_strat.symm (run_success_iff.mpr hq)
  apply requestInstantDomain_of_active_exit hw.ne_strat
  intro e
  unfold activeInstantBucket
  dsimp only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readMapChain,ContractState.storageMapChain]
  rw [hf _ (by simp [StrategyRequestWrites])]
  simp_rw [hf (.mapChain 228 _ 0) (by simp [StrategyRequestWrites])]
  exact hi e

theorem strategyRequestInstantWithdraw_preserves_instantDomain
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {v : Unit} {amount : Uint256} {user : Address}
    (hw : CdoWired strat tok aa bb s) (hi : RequestInstantDomain strat s)
    (h : IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx strat amount user s = .success v t) :
    RequestInstantDomain strat t := by
  unfold IdleCDOEpochVariant._strategyRequestInstantWithdraw at h
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hw.ne_strat).mp h
  exact requestInstantDomain_of_active_exit hw.ne_strat (instant_success_preserves_accounting hi hq)

theorem epochPrelude_preserves_instantDomain {s : ContractState}
    (hw : DeploymentWiring s) (hi : RequestInstantDomain (strategyOf s) s) :
    RequestInstantDomain (strategyOf s) (epochPrelude s (strategyOf s) (tokenOf s)) := by
  have hn := natne hw.cdo.ne_strat.symm
  apply requestInstantDomain_of_frame hi
  · intro e
    exact prelude_frame hw.cdo _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [AccW]) (by simp [SkimW])
  · intro u e
    exact prelude_frame hw.cdo _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [AccW]) (by simp [SkimW])

theorem withdrawOps_preserves_instantDomain {s : ContractState} {strat : Address}
    (tr : Address) (amount und : Uint256) (hne : s.thisAddress ≠ strat)
    (hi : RequestInstantDomain strat s) : RequestInstantDomain strat (withdrawOpsState s tr amount und) := by
  have hn := natne hne.symm
  apply requestInstantDomain_of_frame hi
  · intro e
    exact withdrawOps_frame s tr amount und _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp)
  · intro u e
    exact withdrawOps_frame s tr amount und _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp)

theorem requestInstantDomain_to_clause {s : ContractState}
    (hi : RequestInstantDomain (strategyOf s) s) : ∀ e : Uint256,
    (s.storageWords (.scoped (strategyOf s).toNat (.mapUint 229 e))).val = instantEpochBucket s e := by
  intro e
  have h := hi e
  unfold activeInstantBucket at h
  dsimp only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readMapChain,ContractState.storageMapChain] at h
  rw [ClaimCore.enterHop_plainNonSlot s _ _ (.mapUint 229 e) rfl] at h
  simp_rw [ClaimCore.enterHop_plainNonSlot s _ _ (.mapChain 228 _ 0) rfl] at h
  exact h

namespace InvRequestInstantAccountingWitness
open Steps.Witness

theorem normal_hop_nonvacuous : ∃ s t, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    RequestInstantDomain (strategyOf s) s ∧ (1 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._strategyRequestWithdraw ctx (strategyOf s) 1 user 1 s = .success () t ∧
    RequestInstantDomain (strategyOf s) t := by
  obtain ⟨s,t,hi,href,hw,_,_,_,hn,h,_⟩ := InvRequestReceiptsWitness.hop_nonvacuous
  have hd := requestInstantDomain_of_closure hi
  exact ⟨s,t,hi,href,hw,hd,hn,h,strategyRequestWithdraw_preserves_instantDomain href hw hd h⟩

theorem instant_hop_nonvacuous : ∃ s t, ClosureInvD s ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    RequestInstantDomain (strategyOf s) s ∧ (1 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx (strategyOf s) 1 user s = .success () t ∧
    RequestInstantDomain (strategyOf s) t := by
  let s := InvRequestWitness.before
  have hi := InvRequestWitness.before_ClosureInvD
  have hd := requestInstantDomain_of_closure hi
  have hw := hi.1.1.1.1.deployment.cdo
  have hok : okB ((IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx (strategyOf s) 1 user).run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  cases v
  have hr := run_success_iff.mp h
  exact ⟨s,t,hi,hw,hd,by decide +kernel,hr,strategyRequestInstantWithdraw_preserves_instantDomain hw hd hr⟩

end InvRequestInstantAccountingWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
