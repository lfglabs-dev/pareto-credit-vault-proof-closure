import ParetoCreditVault.Audit.Verity.Source.InvRequestTail

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The actual normal request hop preserves the strategy's scoped stamp range.
No intermediate principal-accounting invariant is required. -/
theorem strategyRequestWithdraw_preserves_scopedStampRange
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {v : Unit} {amount principal : Uint256} {user : Address}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hi : APR0StampRange s)
    (hinit : s.storageWords (.contractSlot strat.toNat 231) ≠ 0)
    (h : IdleCDOEpochVariant._strategyRequestWithdraw ctx strat amount user principal s = .success v t) :
    ∀ u : Address,
      (t.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1))).val ≤
        (t.storageWords (.contractSlot strat.toNat 216)).val ∧
      (t.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 →
        t.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0) := by
  have hs : strategyOf s = strat := hw.strat_eq
  have hr : APR0Closure.ActiveStampRange (s.enterHop s.thisAddress strat) := by
    intro u
    dsimp only [ContractState.readMapChain, ContractState.storageMapChain, ContractState.readSlot, ContractState.storage]
    rw [ClaimCore.enterHop_slot, ClaimCore.enterHop_plainNonSlot s _ _ _ rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ _ rfl]
    simpa only [hs] using hi u
  unfold IdleCDOEpochVariant._strategyRequestWithdraw at h
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hw.ne_strat).mp h
  have hqstamp := requestWithdraw_preserves_activeStampRange href amount user principal hr
    (by rfl) (by exact hw.ne_strat.symm)
    (by simpa only [ContractState.readSlot, ContractState.storage, ClaimCore.enterHop_slot] using hinit) hq
  intro u
  rw [ClaimCore.exitHop_scoped_callee s q _ _ (natne hw.ne_strat) _ rfl,
    ClaimCore.exitHop_contractSlot_callee s q _ _ (natne hw.ne_strat),
    ClaimCore.exitHop_scoped_callee s q _ _ (natne hw.ne_strat) _ rfl]
  exact hqstamp u

namespace InvRequestHopWitness
open Steps.Witness

theorem nonvacuous : ∃ s t,
    ClosureInvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    APR0StampRange s ∧ s.storageWords (.contractSlot (strategyOf s).toNat 231) ≠ 0 ∧
    (1 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._strategyRequestWithdraw ctx (strategyOf s) 1 user 1 s = .success () t ∧
    (∀ u : Address,
      (t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1))).val ≤
        (t.storageWords (.contractSlot (strategyOf s).toNat 216)).val ∧
      (t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0)) = 0 →
        t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1)) = 0)) := by
  obtain ⟨q,hi,href,_,hq,_,_,_,_⟩ := InvRequestStampWitness.request_repairs_obstruction_stamps
  let s := InvClaimsStampCE.before
  let t := s.exitHop q s.thisAddress (strategyOf s)
  have hw := hi.1.1.1.1.deployment.cdo
  have h : IdleCDOEpochVariant._strategyRequestWithdraw ctx (strategyOf s) 1 user 1 s = .success () t := by
    unfold IdleCDOEpochVariant._strategyRequestWithdraw
    exact (hopCall_success hw.ne_strat).mpr ⟨q,hq,rfl⟩
  have hr := hi.1.1.1.2.stamp_range
  have ht : s.storageWords (.contractSlot (strategyOf s).toNat 231) ≠ 0 := by decide +kernel
  exact ⟨s,t,hi,href,hw,hr,ht,by decide +kernel,h,
    strategyRequestWithdraw_preserves_scopedStampRange href hw hr ht h⟩

end InvRequestHopWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
