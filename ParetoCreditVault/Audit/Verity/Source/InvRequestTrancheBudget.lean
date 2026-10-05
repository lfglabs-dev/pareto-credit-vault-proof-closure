import ParetoCreditVault.Audit.Verity.Source.InvRequestRunning
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Static tranche coordinates across an internal CDO request call. -/
def RequestTrancheDomain (aa bb : Address) (s : ContractState) : Prop :=
  TokenConsistency s aa 0 2 ∧ TokenConsistency s bb 0 2

theorem requestTrancheBudget_of_frame {s t : ContractState} {tr : Address}
    (hi : TokenConsistency s tr 0 2)
    (hs : t.storageWords (.contractSlot tr.toNat 2) = s.storageWords (.contractSlot tr.toNat 2))
    (hm : ∀ u : Address, t.storageWords (.scoped tr.toNat (.map 0 u)) = s.storageWords (.scoped tr.toNat (.map 0 u))) :
    TokenConsistency t tr 0 2 := by
  constructor
  · simp_rw [hm]
    rw [hs]
    exact hi.balances_le_supply
  · exact (t.storageWords (.contractSlot tr.toNat 2)).isLt

theorem requestTrancheDomain_of_frame {s t : ContractState} {aa bb : Address}
    (hi : RequestTrancheDomain aa bb s)
    (hs : ∀ tr, tr = aa ∨ tr = bb → t.storageWords (.contractSlot tr.toNat 2) = s.storageWords (.contractSlot tr.toNat 2))
    (hm : ∀ tr, tr = aa ∨ tr = bb → ∀ u : Address,
      t.storageWords (.scoped tr.toNat (.map 0 u)) = s.storageWords (.scoped tr.toNat (.map 0 u))) :
    RequestTrancheDomain aa bb t :=
  ⟨requestTrancheBudget_of_frame hi.1 (hs aa (Or.inl rfl)) (hm aa (Or.inl rfl)),
    requestTrancheBudget_of_frame hi.2 (hs bb (Or.inr rfl)) (hm bb (Or.inr rfl))⟩

theorem requestTrancheDomain_writeSlot {s : ContractState} {aa bb : Address}
    (n : Nat) (v : Uint256) (hi : RequestTrancheDomain aa bb s) :
    RequestTrancheDomain aa bb (s.writeSlot n v) := by
  apply requestTrancheDomain_of_frame hi
  · intros; simp [ContractState.storageWords_writeSlot]
  · intros; simp [ContractState.storageWords_writeSlot]

/-- The actual burn preserves the selected tranche's budget and frames the
other tranche's budget. No supplied amount-to-supply bound is needed. -/
theorem trancheBurnHop_preserves_trancheBudget {s t : ContractState} {a tr user : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr) (hna : s.thisAddress ≠ a)
    (hi : TokenConsistency s a 0 2)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn user amount) s = .success v t) :
    TokenConsistency t a 0 2 := by
  by_cases ha : a = tr
  · subst a
    exact tranche_burn_hop_preserves_underlyingTokenConsistency (natne hne) hi h
  · have hj := hopCall_effect hne (fun u q w hb => tranche_burn_success hb) h
    have hn := natne hne
    have hw := erc20Burn_ownWorld (s.enterHop s.thisAddress tr) user amount
    apply requestTrancheBudget_of_frame hi
    · rw [hj.sw]
      unfold hopEffect
      rw [withJ_storageWords]
      exact ClaimCore.exitHop_contractSlot_other s _ _ _ hn hw a.toNat (natne hna.symm) (natne ha) 2
    · intro u
      rw [hj.sw]
      unfold hopEffect
      rw [withJ_storageWords]
      exact ClaimCore.exitHop_scoped_other s _ _ _ hn hw a.toNat (natne hna.symm) (natne ha) (.map 0 u)

/-- Tranche consistency through the real withdrawal burn and the saved NAV /
APR split tail. This does not require the intermediate financial clauses. -/
theorem withdrawOps_preserves_trancheDomain {s t : ContractState} {aa bb tr : Address}
    {ctx : Contracts.ExecutableCallContext} {amount und : Uint256} {v : Unit}
    (hne : s.thisAddress ≠ tr) (hna : s.thisAddress ≠ aa) (hnb : s.thisAddress ≠ bb)
    (hi : RequestTrancheDomain aa bb s)
    (h : IdleCDOEpochVariant._withdrawOps ctx amount und tr s = .success v t) :
    RequestTrancheDomain aa bb t := by
  have hj := withdrawOps_success hne h
  unfold IdleCDOEpochVariant._withdrawOps at h
  peel sender s0 hs
  obtain ⟨rfl,hs0⟩ := msgSender_inv hs
  obtain rfl := hs0.symm
  peel _b s1 hb
  unfold IdleCDOEpochVariant._trancheBurn at hb
  have hA := trancheBurnHop_preserves_trancheBudget hne hna hi.1 hb
  have hB := trancheBurnHop_preserves_trancheBudget hne hnb hi.2 hb
  have hburn := hopCall_effect hne (fun u q w hq => tranche_burn_success hq) hb
  have hd : RequestTrancheDomain aa bb (hopEffect s tr (fun w => erc20Burn w s.sender amount)) := by
    apply requestTrancheDomain_of_frame ⟨hA,hB⟩
    · intro a ha; exact (congrFun hburn.sw _).symm
    · intro a ha u; exact (congrFun hburn.sw _).symm
  have hp : RequestTrancheDomain aa bb (withdrawOpsState s tr amount und) := by
    unfold withdrawOpsState burnSharesState updateSplitState
    dsimp only
    split <;> split
    all_goals first
      | exact requestTrancheDomain_writeSlot _ _ (requestTrancheDomain_writeSlot _ _ hd)
      | exact requestTrancheDomain_writeSlot _ _ hd
  apply requestTrancheDomain_of_frame hp
  · intro a ha; exact congrFun hj.sw _
  · intro a ha u; exact congrFun hj.sw _

theorem requestTrancheDomain_withJ {s : ContractState} {aa bb : Address} e c r
    (hi : RequestTrancheDomain aa bb s) : RequestTrancheDomain aa bb (withJ s e c r) :=
  requestTrancheDomain_of_frame hi (by intros; rfl) (by intros; rfl)

theorem epochPrelude_preserves_trancheDomain {s : ContractState}
    (hw : DeploymentWiring s) (hi : RequestTrancheDomain (aaOf s) (bbOf s) s) :
    RequestTrancheDomain (aaOf s) (bbOf s) (epochPrelude s (strategyOf s) (tokenOf s)) := by
  apply requestTrancheDomain_of_frame hi
  · intro tr ht
    rcases ht with rfl | rfl
    · exact prelude_frame hw.cdo _ (by simp [OwnAlias,natne hw.cdo.ne_aa.symm]) (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])
    · exact prelude_frame hw.cdo _ (by simp [OwnAlias,natne hw.cdo.ne_bb.symm]) (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])
  · intro tr ht u
    rcases ht with rfl | rfl
    · exact prelude_frame hw.cdo _ (by simp [OwnAlias,natne hw.cdo.ne_aa.symm]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [AccW])
        (by simp [SkimW,hw.tranche_fresh.1,natne hw.tranche_fresh.1])
    · exact prelude_frame hw.cdo _ (by simp [OwnAlias,natne hw.cdo.ne_bb.symm]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [AccW])
        (by simp [SkimW,hw.tranche_fresh.2.2.1,natne hw.tranche_fresh.2.2.1])

theorem strategyRequestWithdraw_preserves_trancheDomain
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {v : Unit} {amount principal : Uint256} {user : Address}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hi : RequestTrancheDomain aa bb s)
    (h : IdleCDOEpochVariant._strategyRequestWithdraw ctx strat amount user principal s = .success v t) :
    RequestTrancheDomain aa bb t := by
  have hj := strategyRequestWithdraw_hop href hw h
  apply requestTrancheDomain_of_frame hi
  · intro tr ht
    rw [hj.sw]
    rcases ht with rfl | rfl
    · exact strategyWithdrawHop_frame s strat amount principal user _ (by simp [OwnAlias,natne hw.ne_aa.symm]) (by simp [WfKey]) (by simp [StratReqW])
    · exact strategyWithdrawHop_frame s strat amount principal user _ (by simp [OwnAlias,natne hw.ne_bb.symm]) (by simp [WfKey]) (by simp [StratReqW])
  · intro tr ht u
    rw [hj.sw]
    rcases ht with rfl | rfl
    · exact strategyWithdrawHop_frame s strat amount principal user _ (by simp [OwnAlias,natne hw.ne_aa.symm]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [StratReqW])
    · exact strategyWithdrawHop_frame s strat amount principal user _ (by simp [OwnAlias,natne hw.ne_bb.symm]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [StratReqW])

theorem strategyRequestInstantWithdraw_preserves_trancheDomain
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {v : Unit} {amount : Uint256} {user : Address}
    (hw : CdoWired strat tok aa bb s) (hi : RequestTrancheDomain aa bb s)
    (h : IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx strat amount user s = .success v t) :
    RequestTrancheDomain aa bb t := by
  have hj := strategyRequestInstantWithdraw_hop hw h
  apply requestTrancheDomain_of_frame hi
  · intro tr ht
    rw [hj.sw]
    rcases ht with rfl | rfl
    · exact strategyInstantHop_frame s strat amount user _ (by simp [OwnAlias,natne hw.ne_aa.symm]) (by simp [WfKey]) (by simp [StratReqW])
    · exact strategyInstantHop_frame s strat amount user _ (by simp [OwnAlias,natne hw.ne_bb.symm]) (by simp [WfKey]) (by simp [StratReqW])
  · intro tr ht u
    rw [hj.sw]
    rcases ht with rfl | rfl
    · exact strategyInstantHop_frame s strat amount user _ (by simp [OwnAlias,natne hw.ne_aa.symm]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [StratReqW])
    · exact strategyInstantHop_frame s strat amount user _ (by simp [OwnAlias,natne hw.ne_bb.symm]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [StratReqW])

namespace InvRequestTrancheBudgetWitness
open Steps.Witness

theorem burn_tail_nonvacuous : ∃ s t, ClosureInvD s ∧
    s.thisAddress ≠ aa ∧ s.thisAddress ≠ aaOf s ∧ s.thisAddress ≠ bbOf s ∧
    RequestTrancheDomain (aaOf s) (bbOf s) s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ (1 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._withdrawOps ctx 1000000000000000000 1 aa s = .success () t ∧
    RequestTrancheDomain (aaOf s) (bbOf s) t := by
  let s := InvRequestWitness.before
  have hi := InvRequestWitness.before_ClosureInvD
  have hd : RequestTrancheDomain (aaOf s) (bbOf s) s := ⟨hi.1.1.2.aa,hi.1.1.2.bb⟩
  have hn : s.thisAddress ≠ aa := by decide +kernel
  have ha := hi.1.1.1.1.deployment.cdo.ne_aa
  have hb := hi.1.1.1.1.deployment.cdo.ne_bb
  have hok : okB ((IdleCDOEpochVariant._withdrawOps ctx 1000000000000000000 1 aa).run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  cases v
  have hr := run_success_iff.mp h
  exact ⟨s,t,hi,hn,ha,hb,hd,by decide +kernel,by decide +kernel,hr,
    withdrawOps_preserves_trancheDomain hn ha hb hd hr⟩

end InvRequestTrancheBudgetWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
