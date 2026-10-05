import ParetoCreditVault.Audit.Verity.Source.InvRequestAccountingDispatch

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps InstantRequestClosure NormalRequestClosure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Share budget and receipt backing in the strategy coordinate. The CDO
address stays fixed across the enclosing transaction. -/
def RequestReceiptDomain (strat cdo : Address) (s : ContractState) : Prop :=
  let a := s.enterHop s.thisAddress strat
  ActiveTokenConsistency a 101 103 ∧
    (∀ u, activeReceiptBasis a u ≤ (a.readMap 101 u).val) ∧ activeReceiptBasis a cdo = 0

theorem requestReceiptDomain_of_frame {s t : ContractState} {strat cdo : Address}
    (hi : RequestReceiptDomain strat cdo s)
    (hs : t.storageWords (.contractSlot strat.toNat 103) = s.storageWords (.contractSlot strat.toNat 103))
    (hm : ∀ n, n = 101 ∨ n = 209 ∨ n = 210 ∨ n = 227 → ∀ u : Address,
      t.storageWords (.scoped strat.toNat (.map n u)) = s.storageWords (.scoped strat.toNat (.map n u)))
    (hc : ∀ (u : Address) o, o = 0 ∨ o = 2 →
      t.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] o)) =
      s.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] o))) :
    RequestReceiptDomain strat cdo t := by
  have he : (t.enterHop t.thisAddress strat).readSlot 103 = (s.enterHop s.thisAddress strat).readSlot 103 := by
    simpa only [ContractState.readSlot,ContractState.storage,ClaimCore.enterHop_slot] using hs
  have hmap (n : Nat) (hn : n = 101 ∨ n = 209 ∨ n = 210 ∨ n = 227) (u : Address) :
      (t.enterHop t.thisAddress strat).readMap n u = (s.enterHop s.thisAddress strat).readMap n u := by
    dsimp only [ContractState.readMap,ContractState.storageMap]
    rw [ClaimCore.enterHop_plainNonSlot t _ _ _ rfl,ClaimCore.enterHop_plainNonSlot s _ _ _ rfl,hm n hn u]
  have hchain (u : Address) (o : Nat) (ho : o = 0 ∨ o = 2) :
      (t.enterHop t.thisAddress strat).readMapChain 219 [u.toNat] o =
      (s.enterHop s.thisAddress strat).readMapChain 219 [u.toNat] o := by
    dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
    rw [ClaimCore.enterHop_plainNonSlot t _ _ _ rfl,ClaimCore.enterHop_plainNonSlot s _ _ _ rfl,hc u o ho]
  have hb (u : Address) : activeReceiptBasis (t.enterHop t.thisAddress strat) u =
      activeReceiptBasis (s.enterHop s.thisAddress strat) u := by
    unfold activeReceiptBasis
    rw [hmap 209 (by simp),hmap 210 (by simp),hmap 227 (by simp),hchain u 0 (by simp),hchain u 2 (by simp)]
  exact ⟨activeTokenConsistency_of_storage hi.1 he (hmap 101 (by simp)),
    fun u => by rw [hb,hmap 101 (by simp)]; exact hi.2.1 u,
    by rw [hb]; exact hi.2.2⟩

theorem requestReceiptDomain_withJ {s : ContractState} {strat cdo : Address} e c r
    (hi : RequestReceiptDomain strat cdo s) : RequestReceiptDomain strat cdo (withJ s e c r) :=
  requestReceiptDomain_of_frame hi (by rfl) (by intros; rfl) (by intros; rfl)

theorem requestReceiptDomain_withJ_caller {s : ContractState} {strat cdo : Address} e c r
    (hs : s.thisAddress = cdo) (hi : RequestReceiptDomain strat cdo s) :
    RequestReceiptDomain strat (withJ s e c r).thisAddress (withJ s e c r) := by
  rw [withJ_thisAddress,hs]
  exact requestReceiptDomain_withJ e c r hi

theorem requestReceiptDomain_of_closure {s : ContractState} (hi : ClosureInvD s) :
    RequestReceiptDomain (strategyOf s) s.thisAddress s := by
  have hb (u : Address) : activeReceiptBasis (s.enterHop s.thisAddress (strategyOf s)) u = receiptShareBasis s u := by
    unfold activeReceiptBasis receiptShareBasis
    dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
    rw [ClaimCore.enterHop_plainNonSlot s _ _ (.map 209 u) rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ (.map 210 u) rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ (.map 227 u) rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ (.mapChain 219 [u.toNat] 0) rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ (.mapChain 219 [u.toNat] 2) rfl]
  refine ⟨tokenConsistency_enterHop hi.1.1.1.1.strategy,?_,?_⟩
  · intro u
    rw [hb]
    change receiptShareBasis s u ≤ ((s.enterHop s.thisAddress (strategyOf s)).storageWords (.map 101 u)).val
    rw [ClaimCore.enterHop_plainNonSlot s _ _ _ rfl]
    exact hi.1.1.1.2.no_orphans u
  · rw [hb]; exact hi.1.1.1.2.cdo_no_receipts

theorem requestReceiptDomain_of_active_exit {s q : ContractState} {strat cdo : Address}
    (hne : s.thisAddress ≠ strat)
    (ht : ActiveTokenConsistency q 101 103)
    (hi : ∀ u, activeReceiptBasis q u ≤ (q.readMap 101 u).val)
    (hc : activeReceiptBasis q cdo = 0) :
    RequestReceiptDomain strat cdo (s.exitHop q s.thisAddress strat) := by
  have hn := natne hne
  let out := s.exitHop q s.thisAddress strat
  have hs : (out.enterHop out.thisAddress strat).readSlot 103 = q.readSlot 103 := by
    simp only [ContractState.readSlot,ContractState.storage]
    rw [ClaimCore.enterHop_slot,ClaimCore.exitHop_contractSlot_callee s q _ _ hn]
  have hm (n : Nat) (u : Address) : (out.enterHop out.thisAddress strat).readMap n u = q.readMap n u := by
    dsimp only [ContractState.readMap,ContractState.storageMap]
    rw [ClaimCore.enterHop_plainNonSlot out _ _ _ rfl,ClaimCore.exitHop_scoped_callee s q _ _ hn _ rfl]
  have hchain (u : Address) (o : Nat) : (out.enterHop out.thisAddress strat).readMapChain 219 [u.toNat] o =
      q.readMapChain 219 [u.toNat] o := by
    dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
    rw [ClaimCore.enterHop_plainNonSlot out _ _ _ rfl,ClaimCore.exitHop_scoped_callee s q _ _ hn _ rfl]
  have hb (u : Address) : activeReceiptBasis (out.enterHop out.thisAddress strat) u = activeReceiptBasis q u := by
    unfold activeReceiptBasis
    rw [hm,hm,hm,hchain,hchain]
  exact ⟨activeTokenConsistency_of_storage ht hs (hm 101),
    fun u => by rw [hb,hm]; exact hi u,by rw [hb]; exact hc⟩

theorem strategyRequestWithdraw_preserves_receiptDomain
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {v : Unit} {amount principal : Uint256} {user : Address}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hi : RequestReceiptDomain strat s.thisAddress s) (hu : user ≠ s.thisAddress)
    (hinit : s.storageWords (.contractSlot strat.toNat 231) ≠ 0)
    (h : IdleCDOEpochVariant._strategyRequestWithdraw ctx strat amount user principal s = .success v t) :
    RequestReceiptDomain strat s.thisAddress t := by
  unfold IdleCDOEpochVariant._strategyRequestWithdraw at h
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hw.ne_strat).mp h
  have ht := ((strategy_requestWithdraw_preserves_activeTokenConsistency ctx amount principal user) _ _ _ hi.1 hq).2
  have hb := public_request_recipient_bound hi.1 hu hq
  have hflag : (s.enterHop s.thisAddress strat).readSlot 231 ≠ 0 := by
    simpa only [ContractState.readSlot,ContractState.storage,ClaimCore.enterHop_slot] using hinit
  have hno := public_request_preserves_no_orphans href (by rfl) hw.ne_strat.symm hflag hu hi.2.1 hi.2.2 hb hq
  have hc := strategy_requestWithdraw_preserves_ActiveCdoNoReceipts href (by rfl) hw.ne_strat.symm hi.2.2 hu hq
  exact requestReceiptDomain_of_active_exit hw.ne_strat ht hno hc

theorem strategyRequestInstantWithdraw_preserves_receiptDomain
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {v : Unit} {amount : Uint256} {user : Address}
    (hw : CdoWired strat tok aa bb s) (hi : RequestReceiptDomain strat s.thisAddress s)
    (hu : user ≠ s.thisAddress)
    (h : IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx strat amount user s = .success v t) :
    RequestReceiptDomain strat s.thisAddress t := by
  unfold IdleCDOEpochVariant._strategyRequestInstantWithdraw at h
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hw.ne_strat).mp h
  have ht := ((strategy_requestInstantWithdraw_preserves_activeTokenConsistency ctx amount user) _ _ _ hi.1 hq).2
  have hno := instant_success_preserves_no_orphans hi.1 hi.2.1 hi.2.2 hu hq
  have hc := strategy_requestInstantWithdraw_preserves_ActiveCdoNoReceipts hi.2.2 hu hq
  exact requestReceiptDomain_of_active_exit hw.ne_strat ht hno hc

theorem epochPrelude_preserves_receiptDomain {s : ContractState} {cdo : Address}
    (hw : DeploymentWiring s) (hi : RequestReceiptDomain (strategyOf s) cdo s) :
    RequestReceiptDomain (strategyOf s) cdo (epochPrelude s (strategyOf s) (tokenOf s)) := by
  have hn := natne hw.cdo.ne_strat.symm
  apply requestReceiptDomain_of_frame hi
  · exact prelude_frame hw.cdo _ (by simp [OwnAlias,hn]) (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])
  · intro n hn' u
    rcases hn' with rfl | rfl | rfl | rfl
    all_goals exact prelude_frame hw.cdo _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [AccW]) (by simp [SkimW])
  · intro u o ho
    exact prelude_frame hw.cdo _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [AccW]) (by simp [SkimW])

theorem withdrawOps_preserves_receiptDomain {s : ContractState} {strat cdo : Address}
    (tr : Address) (amount und : Uint256) (hne : s.thisAddress ≠ strat)
    (hi : RequestReceiptDomain strat cdo s) :
    RequestReceiptDomain strat cdo (withdrawOpsState s tr amount und) := by
  have hn := natne hne.symm
  apply requestReceiptDomain_of_frame hi
  · exact withdrawOps_frame s tr amount und _ (by simp [OwnAlias,hn]) (by simp [WfKey]) (by simp)
  · intro n hn' u
    rcases hn' with rfl | rfl | rfl | rfl
    all_goals exact withdrawOps_frame s tr amount und _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp)
  · intro u o ho
    exact withdrawOps_frame s tr amount und _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp)

theorem requestReceiptDomain_to_clauses {s : ContractState}
    (hi : RequestReceiptDomain (strategyOf s) s.thisAddress s) : NoOrphanReceipts s ∧ CdoNoReceipts s := by
  have hb (u : Address) : activeReceiptBasis (s.enterHop s.thisAddress (strategyOf s)) u = receiptShareBasis s u := by
    unfold activeReceiptBasis receiptShareBasis
    dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
    rw [ClaimCore.enterHop_plainNonSlot s _ _ (.map 209 u) rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ (.map 210 u) rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ (.map 227 u) rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ (.mapChain 219 [u.toNat] 0) rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ (.mapChain 219 [u.toNat] 2) rfl]
  constructor
  · intro u
    have h := hi.2.1 u
    rw [hb] at h
    change receiptShareBasis s u ≤ ((s.enterHop s.thisAddress (strategyOf s)).storageWords (.map 101 u)).val at h
    rw [ClaimCore.enterHop_plainNonSlot s _ _ _ rfl] at h
    exact h
  · have h := hi.2.2
    rw [hb] at h
    exact h

namespace InvRequestReceiptsWitness
open Steps.Witness

theorem hop_nonvacuous : ∃ s t, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    RequestReceiptDomain (strategyOf s) s.thisAddress s ∧ user ≠ s.thisAddress ∧
    s.storageWords (.contractSlot (strategyOf s).toNat 231) ≠ 0 ∧ (1 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._strategyRequestWithdraw ctx (strategyOf s) 1 user 1 s = .success () t ∧
    RequestReceiptDomain (strategyOf s) s.thisAddress t := by
  obtain ⟨q,hi,href,_,hq,_,_,_,_⟩ := InvRequestStampWitness.request_repairs_obstruction_stamps
  let s := InvClaimsStampCE.before
  let t := s.exitHop q s.thisAddress (strategyOf s)
  have hw := hi.1.1.1.1.deployment.cdo
  have h : IdleCDOEpochVariant._strategyRequestWithdraw ctx (strategyOf s) 1 user 1 s = .success () t := by
    unfold IdleCDOEpochVariant._strategyRequestWithdraw
    exact (hopCall_success hw.ne_strat).mpr ⟨q,hq,rfl⟩
  have hr := requestReceiptDomain_of_closure hi
  have hu : user ≠ s.thisAddress := by decide +kernel
  have ht : s.storageWords (.contractSlot (strategyOf s).toNat 231) ≠ 0 := by decide +kernel
  exact ⟨s,t,hi,href,hw,hr,hu,ht,by decide +kernel,h,
    strategyRequestWithdraw_preserves_receiptDomain href hw hr hu ht h⟩

end InvRequestReceiptsWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
