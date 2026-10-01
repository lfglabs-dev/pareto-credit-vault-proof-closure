import ParetoCreditVault.Audit.Verity.Source.InvariantTrancheConsistency
import ParetoCreditVault.Audit.Verity.Source.InvariantRunningEntries

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Own OZ budget words, parked worlds and wiring are protected by requests.
Strategy-share slot 103 and mapping 101 deliberately are not OZ budget words. -/
def TrancheRequestProtected : StorageKey → Prop
  | .slot n => n = 2
  | .map n _ => n = 0
  | .contractSlot _ _ => True
  | .scoped _ _ => True
  | .addr _ => True
  | .map2 _ _ _ => True
  | _ => False

structure TrancheRequestFrame (s t : ContractState) : Prop where
  this_eq : t.thisAddress = s.thisAddress
  sender_eq : t.sender = s.sender
  keys : ∀ k, TrancheRequestProtected k → t.storageWords k = s.storageWords k

def trancheRequestFrm : Frm where
  R := TrancheRequestFrame
  I := fun _ => True
  refl := fun _ => ⟨rfl,rfl,fun _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h2.this_eq.trans h1.this_eq,h2.sender_eq.trans h1.sender_eq,
    fun k hk => (h2.keys k hk).trans (h1.keys k hk)⟩

set_option hygiene false in
macro "trancheRequestFrame_side" : tactic => `(tactic|
  (all_goals (intros; refine ⟨⟨rfl,rfl,fun k hk => ?_⟩,trivial⟩)
   all_goals (cases k <;> simp [TrancheRequestProtected] at hk <;>
     simp_all [ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapUint,
       ContractState.writeMapChain,mapState,withEvent,withCallsRd,IdleCreditVault.token,IdleCreditVault.tokenDecimals,IdleCreditVault.oneToken,IdleCreditVault.underlyingToken,IdleCreditVault.idleCDO,IdleCreditVault.lastApr,IdleCreditVault.borrower,IdleCreditVault.manager,IdleCreditVault.withdrawsRequests,IdleCreditVault.instantWithdrawsRequests,IdleCreditVault.pendingWithdraws,IdleCreditVault.pendingInstantWithdraws,IdleCreditVault.totEpochDeposits,IdleCreditVault.canTransfer,IdleCreditVault.lastWithdrawRequest,IdleCreditVault.epochNumber,IdleCreditVault.unscaledApr,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.apr0Users,IdleCreditVault.apr0RateByEpoch,IdleCreditVault.maxApr,IdleCreditVault.defaultRecoveryReserve,IdleCreditVault.defaultRecoveryPrice,IdleCreditVault.defaultRecoveryEpoch,IdleCreditVault.defaultRecoveryFinalized,IdleCreditVault.defaultInstantWithdrawsFinalized,IdleCreditVault.withdrawsRequestsByEpoch,IdleCreditVault.postDefaultRequests,IdleCreditVault.instantWithdrawsRequestsByEpoch,IdleCreditVault.instantWithdrawClaimsByEpoch,IdleCreditVault.lossRecoveryPriceByEpoch,IdleCreditVault.defaultRecoveryInitialized,IdleCreditVault._balances,IdleCreditVault._allowances,IdleCreditVault._totalSupply])))

theorem strategy_requestInstantWithdraw_trancheFrame (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (user : Address) :
    Hoare trancheRequestFrm (IdleCreditVault.requestInstantWithdraw ctx amount user) := by
  simp only [IdleCreditVault.requestInstantWithdraw,IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._ensureDefaultRecoveryInitialized,IdleCreditVault._cdoEpochEndDate,
    IdleCreditVault._cdoDefaulted,IdleCreditVault._burn,IdleCreditVault._mint,
    IdleCreditVault._beforeTokenTransfer,IdleCreditVault._afterTokenTransfer]
  repeat' hoare_step
  trancheRequestFrame_side

theorem strategy_requestWithdraw_trancheFrame (ctx : Contracts.ExecutableCallContext)
    (amount principal : Uint256) (user : Address) :
    Hoare trancheRequestFrm (IdleCreditVault.requestWithdraw ctx amount user principal) := by
  simp -zeta only [IdleCreditVault.requestWithdraw,IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._ensureDefaultRecoveryInitialized,IdleCreditVault._cdoEpochEndDate,
    IdleCreditVault._cdoDefaulted,IdleCreditVault._hasWithdrawRequest,
    IdleCreditVault._requestWithdrawApr0,IdleCreditVault._settleApr0,
    IdleCreditVault.structMember,IdleCreditVault.setStructMember,
    IdleCreditVault._burn,IdleCreditVault._mint,
    IdleCreditVault._beforeTokenTransfer,IdleCreditVault._afterTokenTransfer]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  trancheRequestFrame_side

theorem trancheRequestFrame_requestFrame {s t : ContractState}
    (hf : TrancheRequestFrame s t) : StrategyRequestFrame s t := by
  refine ⟨hf.this_eq,hf.sender_eq,?_⟩
  intro k hk
  apply hf.keys
  cases k <;> simp [StrategyRequestProtected] at hk <;> simp [TrancheRequestProtected]

theorem trancheConsistency_of_requestFrame {s t : ContractState} (hi : TrancheInvD s)
    (hf : TrancheRequestFrame (s.enterHop s.thisAddress (strategyOf s)) t) :
    TrancheConsistency (s.exitHop t s.thisAddress (strategyOf s)) := by
  let out := s.exitHop t s.thisAddress (strategyOf s)
  have hreq := trancheRequestFrame_requestFrame hf
  have hw := strategyRequestFrame_ownWorld hreq
  have hn := natne hi.1.1.deployment.cdo.ne_strat
  have ha : AddrKeep s out := by
    refine ⟨rfl,rfl,?_⟩
    intro k hk
    have hh := (AddrKeep.hop (f := fun _ => t) hn (strategyRequestFrame_addrKeep hreq)).keys k hk
    simpa only [out,hopEffect,withJ_storageWords] using hh
  have haa : aaOf out = aaOf s := congrArg wordToAddress (ha.keys (.addr 214) trivial)
  have hbb : bbOf out = bbOf s := congrArg wordToAddress (ha.keys (.addr 215) trivial)
  have hc (tr : Address) (hct : s.thisAddress ≠ tr) (hp : TokenConsistency s tr 0 2) :
      TokenConsistency out tr 0 2 := by
    have hs : out.storageWords (.contractSlot tr.toNat 2) = s.storageWords (.contractSlot tr.toNat 2) := by
      by_cases he : tr = strategyOf s
      · subst tr
        rw [ClaimCore.exitHop_contractSlot_callee s t _ _ hn]
        rw [hf.keys (.slot 2) rfl,ClaimCore.enterHop_slot]
      · exact ClaimCore.exitHop_contractSlot_other s t _ _ hn hw tr.toNat (natne hct.symm) (natne he) 2
    have hm (u : Address) : out.storageWords (.scoped tr.toNat (.map 0 u)) =
        s.storageWords (.scoped tr.toNat (.map 0 u)) := by
      by_cases he : tr = strategyOf s
      · subst tr
        rw [ClaimCore.exitHop_scoped_callee s t _ _ hn _ rfl]
        rw [hf.keys (.map 0 u) rfl,ClaimCore.enterHop_plainNonSlot s _ _ _ rfl]
      · exact ClaimCore.exitHop_scoped_other s t _ _ hn hw tr.toNat (natne hct.symm) (natne he) _
    constructor
    · simpa only [hs,hm] using hp.balances_le_supply
    · exact (out.storageWords (.contractSlot tr.toNat 2)).isLt
  constructor
  · rw [haa]; exact hc _ hi.1.1.deployment.cdo.ne_aa hi.2.aa
  · rw [hbb]; exact hc _ hi.1.1.deployment.cdo.ne_bb hi.2.bb

theorem strategy_requestInstantWithdraw_preserves_TrancheInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {v : Unit}
    (hi : TrancheInvD s) (hu : user ≠ s.thisAddress)
    (h : IdleCreditVault.requestInstantWithdraw ctx amount user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) :=
  ⟨strategy_requestInstantWithdraw_preserves_InvD hi.1 hu h,
    trancheConsistency_of_requestFrame hi ((strategy_requestInstantWithdraw_trancheFrame ctx amount user) _ v t trivial h).1⟩

theorem strategy_requestWithdraw_preserves_TrancheInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount principal : Uint256} {user : Address} {v : Unit}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : TrancheInvD s) (hu : user ≠ s.thisAddress)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) :=
  ⟨strategy_requestWithdraw_preserves_InvD href hi.1 hu h,
    trancheConsistency_of_requestFrame hi ((strategy_requestWithdraw_trancheFrame ctx amount principal user) _ v t trivial h).1⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem normalRequest_nonvacuous : ∃ s t v, TrancheInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    RequestNonvacuity.user ≠ s.thisAddress ∧
    IdleCreditVault.requestWithdraw ctx 1000000 RequestNonvacuity.user 1000000
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    TrancheRequestFrame (s.enterHop s.thisAddress (strategyOf s)) t ∧
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  let s := DepositNonvacuity.before
  have hi : TrancheInvD s := ordinary_TrancheInvD
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  have hu : RequestNonvacuity.user ≠ s.thisAddress := by decide +kernel
  have hok : okB ((IdleCreditVault.requestWithdraw ctx 1000000 RequestNonvacuity.user 1000000).run
      (s.enterHop s.thisAddress (strategyOf s))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨s,t,v,hi,href,hu,hr,
    ((strategy_requestWithdraw_trancheFrame ctx 1000000 1000000 RequestNonvacuity.user) _ v t trivial hr).1,
    strategy_requestWithdraw_preserves_TrancheInvD href hi hu hr⟩

theorem instantRequest_nonvacuous : ∃ s t v, TrancheInvD s ∧
    RequestNonvacuity.user ≠ s.thisAddress ∧
    IdleCreditVault.requestInstantWithdraw ctx 1000000000 RequestNonvacuity.user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    TrancheRequestFrame (s.enterHop s.thisAddress (strategyOf s)) t ∧
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  let s := DepositNonvacuity.before
  have hi : TrancheInvD s := ordinary_TrancheInvD
  have hu : RequestNonvacuity.user ≠ s.thisAddress := by decide +kernel
  have hok : okB ((IdleCreditVault.requestInstantWithdraw ctx 1000000000 RequestNonvacuity.user).run
      (s.enterHop s.thisAddress (strategyOf s))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨s,t,v,hi,hu,hr,
    ((strategy_requestInstantWithdraw_trancheFrame ctx 1000000000 RequestNonvacuity.user) _ v t trivial hr).1,
    strategy_requestInstantWithdraw_preserves_TrancheInvD hi hu hr⟩

theorem request_transport_nonvacuous : ∃ s t, TrancheInvD s ∧
    TrancheRequestFrame (s.enterHop s.thisAddress (strategyOf s)) t ∧
    StrategyRequestFrame (s.enterHop s.thisAddress (strategyOf s)) t ∧
    TrancheConsistency (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨s,t,v,hi,_,_,_,hf,_⟩ := normalRequest_nonvacuous
  exact ⟨s,t,hi,hf,trancheRequestFrame_requestFrame hf,trancheConsistency_of_requestFrame hi hf⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness
