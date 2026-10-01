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

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Token interactions may change a tranche that aliases the underlying token.
Use the post-state underlying budget in that case, and protect the OZ budget
in the strategy world independently of its share budget. -/
theorem trancheConsistency_of_strategyTokenFrame {s t : ContractState}
    (hi : TrancheInvD s)
    (ho : InvD (s.exitHop t s.thisAddress (strategyOf s)))
    (hf : StrategyTokenFrame (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) t)
    (hs : t.readSlot 2 = (s.enterHop s.thisAddress (strategyOf s)).readSlot 2)
    (hm : ∀ u, t.storageWords (.map 0 u) =
      (s.enterHop s.thisAddress (strategyOf s)).storageWords (.map 0 u)) :
    TrancheConsistency (s.exitHop t s.thisAddress (strategyOf s)) := by
  let out := s.exitHop t s.thisAddress (strategyOf s)
  have hn := natne hi.1.1.deployment.cdo.ne_strat
  have ha : AddrKeep s out := by
    have hh := AddrKeep.hop (f := fun _ => t) hn hf.addr
    exact ⟨rfl,rfl,hh.keys⟩
  have haa : aaOf out = aaOf s := congrArg wordToAddress (ha.keys (.addr 214) trivial)
  have hbb : bbOf out = bbOf s := congrArg wordToAddress (ha.keys (.addr 215) trivial)
  have ht : tokenOf out = tokenOf s := congrArg wordToAddress
    (ha.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  have hc (tr : Address) (hct : s.thisAddress ≠ tr) (hp : TokenConsistency s tr 0 2) :
      TokenConsistency out tr 0 2 := by
    by_cases he : tr = tokenOf s
    · rw [he,← ht]; exact ho.1.underlying
    have hslots : out.storageWords (.contractSlot tr.toNat 2) = s.storageWords (.contractSlot tr.toNat 2) := by
      by_cases hst : tr = strategyOf s
      · subst tr
        rw [ClaimCore.exitHop_contractSlot_callee s t _ _ hn]
        change t.readSlot 2 = _
        rw [hs]; exact ClaimCore.enterHop_slot s _ _ 2
      · rw [exitHop_contractSlot_other_word s t _ _ _ _ (natne hct.symm) (natne hst),
          hf.parked _ (by simp [Fixed, natne hst, natne he]),
          enterHop_contractSlot_other s _ _ _ _ (natne hct.symm) (natne hst)]
    have hmaps (u : Address) : out.storageWords (.scoped tr.toNat (.map 0 u)) =
        s.storageWords (.scoped tr.toNat (.map 0 u)) := by
      by_cases hst : tr = strategyOf s
      · subst tr
        rw [ClaimCore.exitHop_scoped_callee s t _ _ hn _ rfl,hm,
          ClaimCore.enterHop_plainNonSlot s _ _ _ rfl]
      · rw [exitHop_scoped_other_word s t _ _ _ _ (natne hct.symm) (natne hst),
          hf.parked _ (by simp [Fixed, natne hst, natne he]),
          enterHop_scoped_other s _ _ _ _ (natne hct.symm) (natne hst)]
    constructor
    · simpa only [hslots,hmaps] using hp.balances_le_supply
    · exact (out.storageWords (.contractSlot tr.toNat 2)).isLt
  constructor
  · rw [haa]; exact hc _ hi.1.1.deployment.cdo.ne_aa hi.2.aa
  · rw [hbb]; exact hc _ hi.1.1.deployment.cdo.ne_bb hi.2.bb

theorem strategy_collectWithdrawFunds_preserves_TrancheInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
    (hi : TrancheInvD s)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have ho := strategy_collectWithdrawFunds_preserves_InvD hi.1 h
  obtain ⟨hf,_⟩ := strategyTokenFrm_collectWithdrawFunds s.thisAddress (strategyOf s) (tokenOf s) ctx amount
    _ v t (strategyTokenState_enter hi.1.1) h
  refine ⟨ho,trancheConsistency_of_strategyTokenFrame hi ho hf ?_ ?_⟩
  all_goals obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ :=
    CollectionClosure.normal_collection_frames_repaired hi.1.phase4 h
  · exact hs 2 (by decide +kernel)
  · intro u; exact hm _ rfl (fun _ => by simp)
theorem strategy_collectInstantWithdrawFunds_preserves_TrancheInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
    (hi : TrancheInvD s)
    (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have ho := strategy_collectInstantWithdrawFunds_preserves_InvD hi.1 h
  obtain ⟨hf,_⟩ := strategyTokenFrm_collectInstantWithdrawFunds s.thisAddress (strategyOf s) (tokenOf s) ctx amount
    _ v t (strategyTokenState_enter hi.1.1) h
  by_cases hz : amount = 0
  · subst amount
    refine ⟨ho,trancheConsistency_of_strategyTokenFrame hi ho hf ?_ ?_⟩
    · rw [CollectionClosure.instant_collect_zero h]
    · rw [CollectionClosure.instant_collect_zero h]; intro u; rfl
  · obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ :=
      CollectionClosure.instant_collection_frames_repaired hi.1.phase4 hz h
    exact ⟨ho,trancheConsistency_of_strategyTokenFrame hi ho hf
      (hs 2 (by decide +kernel)) (fun u => hm (.map 0 u) rfl)⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def fundingBefore := FundingNonvacuity.before.writeSlot IdleCDOEpochVariant._paused.slot 1

theorem funding_TrancheInvD : TrancheInvD fundingBefore := by
  refine ⟨invD_pause_repair FundingNonvacuity.before_Phase4InvD (by decide +kernel),?_,?_⟩
  all_goals
    have hslots (c : Address) (hct : c ≠ strat) :
        fundingBefore.storageWords (.contractSlot c.toNat 2) =
          DepositNonvacuity.before.storageWords (.contractSlot c.toNat 2) := by
      simp [fundingBefore,FundingNonvacuity.before,DepositNonvacuity.before,
        Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,
        ContractState.withStorageWords,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
        Links.writeScopedAddr,ContractState.writeAddrSlot,Verity.defaultState,
        show strat.toNat = 3 from by decide +kernel,
        show tok.toNat = 4 from by decide +kernel, natne hct]
    have hmaps (c : Address) (hct : c ≠ tok) (u : Address) :
        fundingBefore.storageWords (.scoped c.toNat (.map 0 u)) =
          DepositNonvacuity.before.storageWords (.scoped c.toNat (.map 0 u)) := by
      have hcn : c.toNat ≠ 4 := by simpa only [show tok.toNat = 4 from by decide +kernel] using natne hct
      simp [fundingBefore,FundingNonvacuity.before,DepositNonvacuity.before,
        Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,
        ContractState.withStorageWords,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
        Links.writeScopedAddr,ContractState.writeAddrSlot,Verity.defaultState,
        show strat.toNat = 3 from by decide +kernel,
        show tok.toNat = 4 from by decide +kernel, hcn]
    first
    | have haa : aaOf fundingBefore = aa := by decide +kernel
      have hoaa : aaOf DepositNonvacuity.before = aa := by decide +kernel
      rw [haa]
      constructor
      · have hp := ordinary_TrancheInvD.2.aa.balances_le_supply
        rw [hoaa] at hp
        simpa only [hslots aa (by decide +kernel),hmaps aa (by decide +kernel)] using hp
      · exact (fundingBefore.storageWords (.contractSlot aa.toNat 2)).isLt
    | have hbb : bbOf fundingBefore = bb := by decide +kernel
      have hobb : bbOf DepositNonvacuity.before = bb := by decide +kernel
      rw [hbb]
      constructor
      · have hp := ordinary_TrancheInvD.2.bb.balances_le_supply
        rw [hobb] at hp
        simpa only [hslots bb (by decide +kernel),hmaps bb (by decide +kernel)] using hp
      · exact (fundingBefore.storageWords (.contractSlot bb.toNat 2)).isLt


theorem collectWithdrawFunds_nonvacuous : ∃ s t v, TrancheInvD s ∧
    IdleCreditVault.collectWithdrawFunds ctx 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hok : okB ((IdleCreditVault.collectWithdrawFunds ctx 1).run
    (fundingBefore.enterHop fundingBefore.thisAddress (strategyOf fundingBefore))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨fundingBefore,t,v,funding_TrancheInvD,hr,
    strategy_collectWithdrawFunds_preserves_TrancheInvD funding_TrancheInvD hr⟩

theorem collectInstantWithdrawFunds_nonvacuous : ∃ s t v, TrancheInvD s ∧
    IdleCreditVault.collectInstantWithdrawFunds ctx 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hok : okB ((IdleCreditVault.collectInstantWithdrawFunds ctx 1).run
    (fundingBefore.enterHop fundingBefore.thisAddress (strategyOf fundingBefore))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨fundingBefore,t,v,funding_TrancheInvD,hr,
    strategy_collectInstantWithdrawFunds_preserves_TrancheInvD funding_TrancheInvD hr⟩

theorem strategyToken_transport_nonvacuous : ∃ s t,
    TrancheInvD s ∧ InvD (s.exitHop t s.thisAddress (strategyOf s)) ∧
    StrategyTokenFrame (strategyOf s) (tokenOf s) (s.enterHop s.thisAddress (strategyOf s)) t ∧
    t.readSlot 2 = (s.enterHop s.thisAddress (strategyOf s)).readSlot 2 ∧
    (∀ u, t.storageWords (.map 0 u) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.map 0 u)) ∧
    TrancheConsistency (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨s,t,v,hi,h,ho⟩ := collectWithdrawFunds_nonvacuous
  obtain ⟨hf,_⟩ := strategyTokenFrm_collectWithdrawFunds s.thisAddress (strategyOf s) (tokenOf s) ctx 1
    _ v t (strategyTokenState_enter hi.1.1) h
  obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ := CollectionClosure.normal_collection_frames_repaired hi.1.phase4 h
  exact ⟨s,t,hi,ho.1,hf,hs 2 (by decide +kernel),
    (fun u => hm (.map 0 u) rfl (fun _ => by simp)),ho.2⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem strategy_claimInstantWithdrawRequest_preserves_TrancheInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Unit}
    (hi : TrancheInvD s)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have ho := strategy_claimInstantWithdrawRequest_preserves_InvD hi.1 h
  obtain ⟨hf,_⟩ := strategyTokenFrm_claimInstantWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
    _ v t (strategyTokenState_enter hi.1.1) h
  have hSU : (s.enterHop s.thisAddress (strategyOf s)).thisAddress.toNat ≠
      ((s.enterHop s.thisAddress (strategyOf s)).readAddrSlot 204).toNat := by
    have hw := strategyTokenState_enter hi.1.1
    rw [hw.this_eq,hw.underlying_eq]; exact hw.ne_token
  refine ⟨ho,trancheConsistency_of_strategyTokenFrame hi ho hf ?_ ?_⟩
  · exact Steps.claimInstantWithdrawRequest_frame hSU h (.slot 2) (Or.inl rfl)
      (by intro e; simp [Steps.DefaultInstantKey])
  · intro u
    exact Steps.claimInstantWithdrawRequest_frame hSU h (.map 0 u) (Or.inr rfl)
      (by intro e; simp [Steps.DefaultInstantKey])

theorem cdo_claimInstantWithdrawRequest_preserves_TrancheInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : TrancheInvD s)
    (h : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) :
    TrancheInvD t := by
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
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.1.deployment.cdo.ne_strat).mp h
  exact strategy_claimInstantWithdrawRequest_preserves_TrancheInvD hi hq
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def claimBefore := (ClaimNonvacuity.before true).writeSlot IdleCDOEpochVariant._paused.slot 1

theorem claim_TrancheInvD : TrancheInvD claimBefore := by
  refine ⟨invD_pause_repair (ClaimNonvacuity.before_Phase4InvD true) (by decide +kernel),?_,?_⟩
  all_goals
    have hslots (c : Address) (hct : c ≠ strat) :
        claimBefore.storageWords (.contractSlot c.toNat 2) =
          DepositNonvacuity.before.storageWords (.contractSlot c.toNat 2) := by
      simp [claimBefore,ClaimNonvacuity.before,DepositNonvacuity.before,
        Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,
        ContractState.withStorageWords,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
        Links.writeScopedAddr,ContractState.writeAddrSlot,Verity.defaultState,
        show strat.toNat = 3 from by decide +kernel,
        show tok.toNat = 4 from by decide +kernel, natne hct]
    have hmaps (c : Address) (hct : c ≠ tok) (hcs : c ≠ strat) (u : Address) :
        claimBefore.storageWords (.scoped c.toNat (.map 0 u)) =
          DepositNonvacuity.before.storageWords (.scoped c.toNat (.map 0 u)) := by
      have hcsn : c.toNat ≠ 3 := by simpa only [show strat.toNat = 3 from by decide +kernel] using natne hcs
      have hcn : c.toNat ≠ 4 := by simpa only [show tok.toNat = 4 from by decide +kernel] using natne hct
      simp [claimBefore,ClaimNonvacuity.before,DepositNonvacuity.before,
        Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,
        ContractState.withStorageWords,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
        Links.writeScopedAddr,ContractState.writeAddrSlot,Verity.defaultState,
        show strat.toNat = 3 from by decide +kernel,
        show tok.toNat = 4 from by decide +kernel, hcn,hcsn]
    first
    | have haa : aaOf claimBefore = aa := by decide +kernel
      have hoaa : aaOf DepositNonvacuity.before = aa := by decide +kernel
      rw [haa]
      constructor
      · have hp := ordinary_TrancheInvD.2.aa.balances_le_supply
        rw [hoaa] at hp
        simpa only [hslots aa (by decide +kernel),hmaps aa (by decide +kernel) (by decide +kernel)] using hp
      · exact (claimBefore.storageWords (.contractSlot aa.toNat 2)).isLt
    | have hbb : bbOf claimBefore = bb := by decide +kernel
      have hobb : bbOf DepositNonvacuity.before = bb := by decide +kernel
      rw [hbb]
      constructor
      · have hp := ordinary_TrancheInvD.2.bb.balances_le_supply
        rw [hobb] at hp
        simpa only [hslots bb (by decide +kernel),hmaps bb (by decide +kernel) (by decide +kernel)] using hp
      · exact (claimBefore.storageWords (.contractSlot bb.toNat 2)).isLt


theorem instantClaim_nonvacuous : ∃ s t v, TrancheInvD s ∧
    IdleCreditVault.claimInstantWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hok : okB ((IdleCreditVault.claimInstantWithdrawRequest ctx user).run
    (claimBefore.enterHop claimBefore.thisAddress (strategyOf claimBefore))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨claimBefore,t,v,claim_TrancheInvD,hr,
    strategy_claimInstantWithdrawRequest_preserves_TrancheInvD claim_TrancheInvD hr⟩

theorem cdoInstantClaim_nonvacuous : ∃ s t v, TrancheInvD s ∧
    IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t ∧ TrancheInvD t := by
  have hok : okB ((IdleCDOEpochVariant.claimInstantWithdrawRequest ctx).run claimBefore) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨claimBefore,t,v,claim_TrancheInvD,hr,
    cdo_claimInstantWithdrawRequest_preserves_TrancheInvD claim_TrancheInvD hr⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness
