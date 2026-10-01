import ParetoCreditVault.Audit.Verity.Source.InvariantDefaultPhase
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Requests protect recovery-finalization observations, parked worlds and wiring. -/
def PhaseRequestProtected : StorageKey → Prop
  | .slot n => n = 216 ∨ n = 224 ∨ n = 225
  | .map n _ => n = 0
  | .mapUint n _ => n = 230
  | .contractSlot _ _ => True
  | .scoped _ _ => True
  | .addr _ => True
  | .map2 _ _ _ => True
  | _ => False

structure PhaseRequestFrame (s t : ContractState) : Prop where
  this_eq : t.thisAddress = s.thisAddress
  sender_eq : t.sender = s.sender
  keys : ∀ k, PhaseRequestProtected k → t.storageWords k = s.storageWords k

def phaseRequestFrm : Frm where
  R := PhaseRequestFrame
  I := fun _ => True
  refl := fun _ => ⟨rfl,rfl,fun _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h2.this_eq.trans h1.this_eq,h2.sender_eq.trans h1.sender_eq,
    fun k hk => (h2.keys k hk).trans (h1.keys k hk)⟩

set_option hygiene false in
macro "phaseRequestFrame_side" : tactic => `(tactic|
  (all_goals (intros; refine ⟨⟨rfl,rfl,fun k hk => ?_⟩,trivial⟩)
   all_goals (cases k <;> simp [PhaseRequestProtected] at hk <;>
     (try (rcases hk with rfl | rfl | rfl)) <;>
     simp_all [ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapUint,
       ContractState.writeMapChain,mapState,withEvent,withCallsRd,IdleCreditVault.token,IdleCreditVault.tokenDecimals,IdleCreditVault.oneToken,IdleCreditVault.underlyingToken,IdleCreditVault.idleCDO,IdleCreditVault.lastApr,IdleCreditVault.borrower,IdleCreditVault.manager,IdleCreditVault.withdrawsRequests,IdleCreditVault.instantWithdrawsRequests,IdleCreditVault.pendingWithdraws,IdleCreditVault.pendingInstantWithdraws,IdleCreditVault.totEpochDeposits,IdleCreditVault.canTransfer,IdleCreditVault.lastWithdrawRequest,IdleCreditVault.epochNumber,IdleCreditVault.unscaledApr,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.apr0Users,IdleCreditVault.apr0RateByEpoch,IdleCreditVault.maxApr,IdleCreditVault.defaultRecoveryReserve,IdleCreditVault.defaultRecoveryPrice,IdleCreditVault.defaultRecoveryEpoch,IdleCreditVault.defaultRecoveryFinalized,IdleCreditVault.defaultInstantWithdrawsFinalized,IdleCreditVault.withdrawsRequestsByEpoch,IdleCreditVault.postDefaultRequests,IdleCreditVault.instantWithdrawsRequestsByEpoch,IdleCreditVault.instantWithdrawClaimsByEpoch,IdleCreditVault.lossRecoveryPriceByEpoch,IdleCreditVault.defaultRecoveryInitialized,IdleCreditVault._balances,IdleCreditVault._allowances,IdleCreditVault._totalSupply])))

theorem strategy_requestInstantWithdraw_phaseFrame (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (user : Address) :
    Hoare phaseRequestFrm (IdleCreditVault.requestInstantWithdraw ctx amount user) := by
  simp only [IdleCreditVault.requestInstantWithdraw,IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._ensureDefaultRecoveryInitialized,IdleCreditVault._cdoEpochEndDate,
    IdleCreditVault._cdoDefaulted,IdleCreditVault._burn,IdleCreditVault._mint,
    IdleCreditVault._beforeTokenTransfer,IdleCreditVault._afterTokenTransfer]
  repeat' hoare_step
  phaseRequestFrame_side

theorem strategy_requestWithdraw_phaseFrame (ctx : Contracts.ExecutableCallContext)
    (amount principal : Uint256) (user : Address) :
    Hoare phaseRequestFrm (IdleCreditVault.requestWithdraw ctx amount user principal) := by
  simp -zeta only [IdleCreditVault.requestWithdraw,IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._ensureDefaultRecoveryInitialized,IdleCreditVault._cdoEpochEndDate,
    IdleCreditVault._cdoDefaulted,IdleCreditVault._hasWithdrawRequest,
    IdleCreditVault._requestWithdrawApr0,IdleCreditVault._settleApr0,
    IdleCreditVault.structMember,IdleCreditVault.setStructMember,
    IdleCreditVault._burn,IdleCreditVault._mint,
    IdleCreditVault._beforeTokenTransfer,IdleCreditVault._afterTokenTransfer]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  phaseRequestFrame_side

theorem phaseRequestFrame_requestFrame {s t : ContractState}
    (hf : PhaseRequestFrame s t) : StrategyRequestFrame s t := by
  refine ⟨hf.this_eq,hf.sender_eq,?_⟩
  intro k hk
  apply hf.keys
  cases k <;> simp [StrategyRequestProtected] at hk <;> simp [PhaseRequestProtected]


def PhaseTrancheInvD (s : ContractState) : Prop := TrancheInvD s ∧ DefaultPhase s

theorem defaultPhaseFrame_of_requestFrame {s t : ContractState} (hi : InvD s)
    (hf : PhaseRequestFrame (s.enterHop s.thisAddress (strategyOf s)) t) :
    DefaultPhaseFrame s (s.exitHop t s.thisAddress (strategyOf s)) := by
  let out := s.exitHop t s.thisAddress (strategyOf s)
  have hreq := phaseRequestFrame_requestFrame hf
  have hw := strategyRequestFrame_ownWorld hreq
  have hn := natne hi.1.deployment.cdo.ne_strat
  have ha : AddrKeep s out := by
    have hh := AddrKeep.hop (f := fun _ => t) hn (strategyRequestFrame_addrKeep hreq)
    exact ⟨rfl,rfl,hh.keys⟩
  have hst : strategyOf out = strategyOf s := congrArg wordToAddress
    (ha.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  have hs (n : Nat) (hp : n = 216 ∨ n = 224 ∨ n = 225) :
      out.storageWords (.contractSlot (strategyOf out).toNat n) =
        s.storageWords (.contractSlot (strategyOf s).toNat n) := by
    rw [hst,ClaimCore.exitHop_contractSlot_callee s t _ _ hn,
      hf.keys (.slot n) hp,ClaimCore.enterHop_slot]
  exact ⟨by
      change recoveryFinalized out ↔ recoveryFinalized s
      unfold recoveryFinalized
      rw [hs 225 (Or.inr (Or.inr rfl))],
    hs 216 (Or.inl rfl),hs 224 (Or.inr (Or.inl rfl)),
    ClaimCore.exitHop_slot s t _ _ hn hw _,
    ClaimCore.exitHop_slot s t _ _ hn hw _,
    ClaimCore.exitHop_slot s t _ _ hn hw _⟩

theorem strategy_requestWithdraw_preserves_PhaseTrancheInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount principal : Uint256} {user : Address} {v : Unit}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : PhaseTrancheInvD s) (hu : user ≠ s.thisAddress)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    PhaseTrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) :=
  ⟨strategy_requestWithdraw_preserves_TrancheInvD href hi.1 hu h,
    hi.2.transport (defaultPhaseFrame_of_requestFrame hi.1.1
      ((strategy_requestWithdraw_phaseFrame ctx amount principal user) _ v t trivial h).1)⟩

theorem strategy_requestInstantWithdraw_preserves_PhaseTrancheInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {v : Unit}
    (hi : PhaseTrancheInvD s) (hu : user ≠ s.thisAddress)
    (h : IdleCreditVault.requestInstantWithdraw ctx amount user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    PhaseTrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) :=
  ⟨strategy_requestInstantWithdraw_preserves_TrancheInvD hi.1 hu h,
    hi.2.transport (defaultPhaseFrame_of_requestFrame hi.1.1
      ((strategy_requestInstantWithdraw_phaseFrame ctx amount user) _ v t trivial h).1)⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DefaultPhaseWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem normalRequest_nonvacuous : ∃ s t v, PhaseTrancheInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    RequestNonvacuity.user ≠ s.thisAddress ∧
    IdleCreditVault.requestWithdraw ctx 1000000 RequestNonvacuity.user 1000000
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    PhaseRequestFrame (s.enterHop s.thisAddress (strategyOf s)) t ∧
    StrategyRequestFrame (s.enterHop s.thisAddress (strategyOf s)) t ∧
    DefaultPhaseFrame s (s.exitHop t s.thisAddress (strategyOf s)) ∧
    PhaseTrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  let s := DepositNonvacuity.before
  have hi : PhaseTrancheInvD s := ⟨TrancheWitness.ordinary_TrancheInvD,ordinary_DefaultPhase⟩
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
  have hf := ((strategy_requestWithdraw_phaseFrame ctx 1000000 1000000 RequestNonvacuity.user) _ v t trivial hr).1
  exact ⟨s,t,v,hi,href,hu,hr,hf,phaseRequestFrame_requestFrame hf,
    defaultPhaseFrame_of_requestFrame hi.1.1 hf,
    strategy_requestWithdraw_preserves_PhaseTrancheInvD href hi hu hr⟩

theorem instantRequest_nonvacuous : ∃ s t v, PhaseTrancheInvD s ∧
    RequestNonvacuity.user ≠ s.thisAddress ∧
    IdleCreditVault.requestInstantWithdraw ctx 1000000000 RequestNonvacuity.user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    PhaseRequestFrame (s.enterHop s.thisAddress (strategyOf s)) t ∧
    PhaseTrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  let s := DepositNonvacuity.before
  have hi : PhaseTrancheInvD s := ⟨TrancheWitness.ordinary_TrancheInvD,ordinary_DefaultPhase⟩
  have hu : RequestNonvacuity.user ≠ s.thisAddress := by decide +kernel
  have hok : okB ((IdleCreditVault.requestInstantWithdraw ctx 1000000000 RequestNonvacuity.user).run
    (s.enterHop s.thisAddress (strategyOf s))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  have hf := ((strategy_requestInstantWithdraw_phaseFrame ctx 1000000000 RequestNonvacuity.user) _ v t trivial hr).1
  exact ⟨s,t,v,hi,hu,hr,hf,strategy_requestInstantWithdraw_preserves_PhaseTrancheInvD hi hu hr⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.DefaultPhaseWitness

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Exact four-clause closure candidate; adoption waits for historical lifts.
No clause of the requested final domain is dropped. -/
def ClosureInvD (s : ContractState) : Prop := PhaseTrancheInvD s ∧ LossPriceEpochs s

theorem lossPriceEpochs_of_phaseRequestFrame {s t : ContractState}
    (hi : InvD s) (hl : LossPriceEpochs s)
    (hf : PhaseRequestFrame (s.enterHop s.thisAddress (strategyOf s)) t) :
    LossPriceEpochs (s.exitHop t s.thisAddress (strategyOf s)) := by
  apply lossPriceEpochs_exit hi (strategyRequestFrame_addrKeep (phaseRequestFrame_requestFrame hf))
  have hp := lossPriceEpochs_enter hl
  intro e hn
  have hm : t.readMapUint 230 e = (s.enterHop s.thisAddress (strategyOf s)).readMapUint 230 e :=
    hf.keys (.mapUint 230 e) rfl
  have he : t.readSlot 216 = (s.enterHop s.thisAddress (strategyOf s)).readSlot 216 :=
    hf.keys (.slot 216) (Or.inl rfl)
  rw [he]
  exact hp e (by simpa only [hm] using hn)

theorem strategy_requestWithdraw_preserves_ClosureInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount principal : Uint256} {user : Address} {v : Unit}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s) (hu : user ≠ s.thisAddress)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    ClosureInvD (s.exitHop t s.thisAddress (strategyOf s)) :=
  ⟨strategy_requestWithdraw_preserves_PhaseTrancheInvD href hi.1 hu h,
    lossPriceEpochs_of_phaseRequestFrame hi.1.1.1 hi.2
      ((strategy_requestWithdraw_phaseFrame ctx amount principal user) _ v t trivial h).1⟩

theorem strategy_requestInstantWithdraw_preserves_ClosureInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {v : Unit}
    (hi : ClosureInvD s) (hu : user ≠ s.thisAddress)
    (h : IdleCreditVault.requestInstantWithdraw ctx amount user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    ClosureInvD (s.exitHop t s.thisAddress (strategyOf s)) :=
  ⟨strategy_requestInstantWithdraw_preserves_PhaseTrancheInvD hi.1 hu h,
    lossPriceEpochs_of_phaseRequestFrame hi.1.1.1 hi.2
      ((strategy_requestInstantWithdraw_phaseFrame ctx amount user) _ v t trivial h).1⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DefaultPhaseWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem ordinary_ClosureInvD : ClosureInvD DepositNonvacuity.before :=
  ⟨⟨TrancheWitness.ordinary_TrancheInvD,ordinary_DefaultPhase⟩,
    DepositNonvacuity.before_lossPriceInvD.2⟩

theorem normalRequest_closure_nonvacuous : ∃ s t v, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    RequestNonvacuity.user ≠ s.thisAddress ∧
    IdleCreditVault.requestWithdraw ctx 1000000 RequestNonvacuity.user 1000000
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    PhaseRequestFrame (s.enterHop s.thisAddress (strategyOf s)) t ∧
    ClosureInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hi := ordinary_ClosureInvD
  have href : RefinesPareto ctx DepositNonvacuity.before.thisAddress
      (strategyOf DepositNonvacuity.before) (tokenOf DepositNonvacuity.before) := by
    have hc : DepositNonvacuity.before.thisAddress = cdo := by decide +kernel
    have hs : strategyOf DepositNonvacuity.before = strat := by decide +kernel
    have ht : tokenOf DepositNonvacuity.before = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  have hu : RequestNonvacuity.user ≠ DepositNonvacuity.before.thisAddress := by decide +kernel
  have hok : okB ((IdleCreditVault.requestWithdraw ctx 1000000 RequestNonvacuity.user 1000000).run
    (DepositNonvacuity.before.enterHop DepositNonvacuity.before.thisAddress (strategyOf DepositNonvacuity.before))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,hi,href,hu,hr,
    ((strategy_requestWithdraw_phaseFrame ctx 1000000 1000000 RequestNonvacuity.user) _ v t trivial hr).1,
    strategy_requestWithdraw_preserves_ClosureInvD href hi hu hr⟩

theorem instantRequest_closure_nonvacuous : ∃ s t v, ClosureInvD s ∧
    RequestNonvacuity.user ≠ s.thisAddress ∧
    IdleCreditVault.requestInstantWithdraw ctx 1000000000 RequestNonvacuity.user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    ClosureInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hi := ordinary_ClosureInvD
  have hu : RequestNonvacuity.user ≠ DepositNonvacuity.before.thisAddress := by decide +kernel
  have hok : okB ((IdleCreditVault.requestInstantWithdraw ctx 1000000000 RequestNonvacuity.user).run
    (DepositNonvacuity.before.enterHop DepositNonvacuity.before.thisAddress (strategyOf DepositNonvacuity.before))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,hi,hu,hr,
    strategy_requestInstantWithdraw_preserves_ClosureInvD hi hu hr⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.DefaultPhaseWitness
