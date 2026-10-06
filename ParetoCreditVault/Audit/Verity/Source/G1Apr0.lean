import ParetoCreditVault.Audit.Verity.Source.G1Apr0Allocation
import ParetoCreditVault.Audit.Verity.Source.InvInterface
import ParetoCreditVault.Audit.Verity.Source.Apr0Full
import ParetoCreditVault.Audit.Verity.Source.InvariantClosureDeployment

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant InvInterface Apr0Full Steps Cdo Strategy
open scoped BigOperators

/-- Inspect the generated strategy world from a CDO transaction boundary. -/
def strategyView (s : ContractState) := s.enterHop s.thisAddress (strategyOf s)

theorem bucket_under_facts {s : ContractState} (hi : InvFacts s)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) :
    ((strategyView s).readSlot 218).val =
      epochPrincipalSum (strategyView s) (epoch (strategyView s)) := by
  exact hi.apr0_accounting.1 hn

theorem nonfuture_under_facts {s : ContractState} (hi : InvFacts s) (u : Address) :
    (requestEpoch (strategyView s) u).val ≤ (epoch (strategyView s)).val ∧
      (principal (strategyView s) u = 0 → requestEpoch (strategyView s) u = 0) :=
  hi.apr0_stamps u

/-- A-INV-FACTS is imposed at every transaction boundary, including the final
one. This projects accounting from each supplied boundary; it does not prove
preservation of InvFacts (INV-1 owns that obligation). Default boundaries have
only the frozen inequality, never an equality silently added here. -/
theorem trace_bucket_projection (states : List ContractState)
    (hi : ∀ s ∈ states, InvFacts s) :
    ∀ s ∈ states, s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 →
      ((strategyView s).readSlot 218).val =
        epochPrincipalSum (strategyView s) (epoch (strategyView s)) := by
  intro s hs hn
  exact bucket_under_facts (hi s hs) hn

theorem closed_under_facts {s : ContractState} (hi : InvFacts s)
    (he : s.readSlot IdleCDOEpochVariant.epochEndDate.slot = 0)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) :
    (strategyView s).readSlot 218 = 0 ∧
      epochPrincipalSum (strategyView s) (epoch (strategyView s)) = 0 :=
  hi.apr0_closed he hn

/-- The real pending-withdraw word covers the complete current APR0 bucket;
normal receipts remain in the same ledger. -/
theorem pending_covers_apr0 {s : ContractState} (hi : InvFacts s)
    (he : s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) :
    epochPrincipalSum (strategyView s) (epoch (strategyView s)) ≤
      ((strategyView s).readSlot 211).val := by
  have h := hi.pending_ledger he hn
  change ((strategyView s).readSlot 211).val =
    normalEpochBucket s (epoch (strategyView s)) + epochPrincipalSum (strategyView s) (epoch (strategyView s)) at h
  rw [h]
  exact Nat.le_add_left _ _

theorem default_bucket_under_facts {s : ContractState} (hi : InvFacts s)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0) :
    ((strategyView s).readSlot 218).val ≤
      epochPrincipalSum (strategyView s) (epoch (strategyView s)) :=
  hi.apr0_accounting.2 hn

/-- The running-end-date field supplies the open-pool guard of the pending
ledger; the receipt buckets are the real generated storage channels. -/
theorem running_ledger_under_facts {s : ContractState} (hi : InvFacts s)
    (hr : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) :
    s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 ∧
    ((strategyView s).readSlot 211).val =
      normalEpochBucket s (epoch (strategyView s)) +
        epochPrincipalSum (strategyView s) (epoch (strategyView s)) :=
  ⟨hi.running_end_date hr, hi.pending_ledger (hi.running_end_date hr) hn⟩

/-- From the interface's non-future pre-stamp, the original generated APR0
helper's new stamp is also non-future. This includes the old-principal branch. -/
theorem generated_request_stamp_under_facts {s t : ContractState} {u : Address} {amount : Uint256}
    (hi : InvFacts s)
    (hcall : IdleCreditVault._requestWithdrawApr0 amount u (strategyView s) = .success () t) :
    requestEpoch t u = epoch (strategyView s) :=
  generated_request_epoch_safe (nonfuture_under_facts hi u).1 hcall

/-- Full generated public strategy request preserves the three APR0 domain
clauses from the pre-state interface, including legacy initialization and both
normal and APR0 branches. INV-1 retains ownership of the full InvFacts bundle. -/
theorem generated_public_request_domain {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount principalAmount : Uint256} {u : Address}
    (hi : InvFacts s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hcall : IdleCreditVault.requestWithdraw ctx amount u principalAmount (strategyView s) = .success () t) :
    PhaseAPR0Accounting (s.exitHop t s.thisAddress (strategyOf s)) ∧
    APR0StampRange (s.exitHop t s.thisAddress (strategyOf s)) ∧
    ClosedPoolAPR0 (s.exitHop t s.thisAddress (strategyOf s)) :=
  NormalRequestClosure.strategy_requestWithdraw_preserves_apr0_domain href hi.closureInvD.1.1.1.phase4 hcall

/-- Actual helper-step preservation, extracting the successful checked-add
bounds through the merged APR0Closure theorem; no post-InvFacts is assumed. -/
theorem generated_request_bucket_preserved {s t : ContractState} {u : Address} {amount : Uint256}
    (hi : InvFacts s) (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hcall : IdleCreditVault._requestWithdrawApr0 amount u (strategyView s) = .success () t) :
    (t.readSlot 218).val = epochPrincipalSum t (epoch t) := by
  have hp : APR0Closure.ActivePhaseAccounting (strategyView s)
      (s.readSlot IdleCDOEpochVariant.defaulted.slot) := hi.apr0_accounting
  exact (APR0Closure.request_success_preserves_phase _ hp (nonfuture_under_facts hi u).1 hcall).1 hn

theorem generated_settlement_bucket_preserved {s t : ContractState} {u : Address}
    (hi : InvFacts s) (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hcall : IdleCreditVault._settleApr0 u (strategyView s) = .success () t) :
    (t.readSlot 218).val = epochPrincipalSum t (epoch t) := by
  have hp : APR0Closure.ActivePhaseAccounting (strategyView s)
      (s.readSlot IdleCDOEpochVariant.defaulted.slot) := hi.apr0_accounting
  exact (APR0Closure.settlement_success_preserves_phase _ hp hcall).1 hn

/-- Principal is credited exactly once even with an already nonzero settled
word. Successful checked addition makes the Nat delta exact, rather than a
modular claim restricted to an initially-zero settled account. -/
theorem generated_principal_delta {s t : ContractState} {u : Address}
    (hi : InvFacts s) (hp : principal (strategyView s) u ≠ 0)
    (he : requestEpoch (strategyView s) u ≠ epoch (strategyView s))
    (hcall : IdleCreditVault._settleApr0 u (strategyView s) = .success () t) :
    (settledPrincipal t u).val - (settledPrincipal (strategyView s) u).val =
      (principal (strategyView s) u).val ∧ principal t u = 0 ∧ requestEpoch t u = 0 := by
  have hr := (nonfuture_under_facts hi u).1
  have heval : (requestEpoch (strategyView s) u).val ≠ (epoch (strategyView s)).val :=
    fun h => he (Core.Uint256.ext h)
  have hpast : ¬ requestEpoch (strategyView s) u ≥ epoch (strategyView s) := by
    change ¬ (epoch (strategyView s)).val ≤ (requestEpoch (strategyView s) u).val
    omega
  have hstate := settleApr0_success u hcall
  have hc : principal t u = 0 ∧ requestEpoch t u = 0 := by
    rw [hstate]; exact settlement_clears _ _ hp hpast
  have hsum := APR0Closure.settlement_success_principal_sum hcall u
  change (principal t u).val + (settledPrincipal t u).val =
    (principal (strategyView s) u).val + (settledPrincipal (strategyView s) u).val at hsum
  rw [hc.1] at hsum
  refine ⟨?_,hc⟩
  change (0 : Uint256).val + _ = _ at hsum
  have hz : (0 : Uint256).val = 0 := rfl
  rw [hz] at hsum
  omega

/-- Generated preparation, positive allocation: its actual stored rate bounds
all request-epoch EVM credits, with the bucket fact supplied by InvFacts at
its CDO pre-state. The allocation is the merged generated summary's net,
not the credited amount used as its own upper bound. -/
theorem generated_positive_allocation_bound {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {interestArg : Uint256}
    {result : Uint256 × Uint256}
    (hi : InvFacts s) (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hne : (strategyView s).thisAddress ≠ s.thisAddress)
    (hC : (strategyView s).readAddrSlot IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : (strategyView s).readSlot 218 ≠ 0)
    (hcs : s.thisAddress ≠ strategyOf s) (hct : s.thisAddress ≠ tokenOf s)
    (hst : strategyOf s ≠ tokenOf s)
    (hST : ((strategyView s).enterHop (strategyView s).thisAddress s.thisAddress).readAddrSlot
      IdleCDOEpochVariant.strategyToken.slot = strategyOf s)
    (hTok : ((strategyView s).enterHop (strategyView s).thisAddress s.thisAddress).readAddrSlot
      IdleCDOEpochVariant.token.slot = tokenOf s)
    (hnet : (apr0PreparationValues (strategyView s) s.thisAddress (strategyOf s) (tokenOf s) interestArg).1 ≠ 0)
    (hcall : IdleCreditVault.prepareStopEpochWithApr0 ctx interestArg (strategyView s) = .success result t) :
    evmCredits (strategyView s) (epoch (strategyView s))
      (t.readMapUint 220 (epoch (strategyView s))) ≤
        (apr0PreparationValues (strategyView s) s.thisAddress (strategyOf s) (tokenOf s) interestArg).1.val := by
  have hj := (apr0Prepare_principal_success href hne hC hP hcs hct hst hST hTok hcall).2
  obtain ⟨e,c,r, rfl⟩ := hj.exists'
  change evmCredits _ _ ((apr0PreparationState _ _ _ _ _).readMapUint 220 _) ≤ _
  change evmCredits (strategyView s) (epoch (strategyView s))
    ((apr0CommitState (strategyView s) ((strategyView s).readSlot 218)
      (apr0PreparationValues (strategyView s) s.thisAddress (strategyOf s) (tokenOf s) interestArg).1).readMapUint
      220 (epoch (strategyView s))) ≤ _
  have hr := apr0CommitState_rate (strategyView s) ((strategyView s).readSlot 218)
    (apr0PreparationValues (strategyView s) s.thisAddress (strategyOf s) (tokenOf s) interestArg).1
  change (apr0CommitState (strategyView s) ((strategyView s).readSlot 218)
    (apr0PreparationValues (strategyView s) s.thisAddress (strategyOf s) (tokenOf s) interestArg).1).readMapUint
    220 (epoch (strategyView s)) = (if (apr0PreparationValues (strategyView s) s.thisAddress (strategyOf s) (tokenOf s) interestArg).1 != 0
    then EVM.Uint256.div (EVM.Uint256.mul
      (apr0PreparationValues (strategyView s) s.thisAddress (strategyOf s) (tokenOf s) interestArg).1
      1000000000000000000) ((strategyView s).readSlot 218)
    else (strategyView s).readMapUint 220 (epoch (strategyView s))) at hr
  rw [hr]
  simp only [bne_iff_ne, if_pos hnet]
  exact evm_distribution_bound _ _ _ (bucket_under_facts hi hn)

/-- The wiring premises of the merged preparation summary all follow from
InvFacts; only the branch, refinement and generated-success premises remain. -/
theorem allocation_under_facts {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {interestArg : Uint256}
    {result : Uint256 × Uint256}
    (hi : InvFacts s) (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : (strategyView s).readSlot 218 ≠ 0)
    (hnet : (apr0PreparationValues (strategyView s) s.thisAddress (strategyOf s) (tokenOf s) interestArg).1 ≠ 0)
    (hcall : IdleCreditVault.prepareStopEpochWithApr0 ctx interestArg (strategyView s) = .success result t) :
    evmCredits (strategyView s) (epoch (strategyView s))
      (t.readMapUint 220 (epoch (strategyView s))) ≤
        (apr0PreparationValues (strategyView s) s.thisAddress (strategyOf s) (tokenOf s) interestArg).1.val := by
  have hw := hi.deployment.cdo
  exact generated_positive_allocation_bound hi hn href hw.ne_strat.symm hw.strat_cdo hP
    hw.ne_strat hw.ne_tok hw.strat_ne_tok
    ((stopHop_back_readAddrSlot s (strategyOf s) _).trans hw.stratTok_eq)
    ((stopHop_back_readAddrSlot s (strategyOf s) _).trans hw.tok_eq) hnet hcall

/-- Projection from the supplied pre/post interface facts. The generated entry
and its success premise supply no preservation proof. INV-1 owns preservation. -/
theorem entry_bucket_projection {α : Type} {s t : ContractState} {v : α}
    (entry : Contract α) (hi : InvFacts s) (ht : InvFacts t)
    (_hcall : entry s = .success v t)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hm : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0) :
    ((strategyView s).readSlot 218).val = epochPrincipalSum (strategyView s) (epoch (strategyView s)) ∧
    ((strategyView t).readSlot 218).val = epochPrincipalSum (strategyView t) (epoch (strategyView t)) :=
  ⟨bucket_under_facts hi hn, bucket_under_facts ht hm⟩

/-- Compatibility alias; this is a projection, not a transition theorem. -/
abbrev trace_bucket_under_facts := trace_bucket_projection

/-- Compatibility alias; this is a projection, not a transition theorem. -/
abbrev entry_bucket_under_facts := @entry_bucket_projection

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
