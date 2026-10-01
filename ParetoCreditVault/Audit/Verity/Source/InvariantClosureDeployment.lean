import ParetoCreditVault.Audit.Verity.Source.InvariantClosureCollection
import ParetoCreditVault.Audit.Verity.Source.InvariantTrancheAliasObstruction

namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Fresh generated deployment establishes all four candidate clauses with
exactly the existing initial-InvD wiring hypotheses, permitting AA/token aliases. -/
theorem run_initialClosureInvD
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hcstr : cdo ≠ strategy) (hctok : cdo ≠ token)
    (hcaa : cdo ≠ aa) (hcbb : cdo ≠ bb) (hstok : strategy ≠ token)
    (haaowner : aa ≠ owner) (hbbowner : bb ≠ owner)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress) (hto : token ≠ owner)
    (htranches : aa ≠ bb)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.ClosureInvD (t.enterHop owner cdo) := by
  have hi := run_initialInvD cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh howner hocdo hcstr hctok hcaa hcbb hstok
    haaowner hbbowner hc0 hs0 hto htranches h
  have ht := run_trancheConsistency cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh h
  have hp := run_defaultPhase cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh h
  have hl := run_lossPriceEpochs cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh h
  exact ⟨⟨⟨hi,ht⟩,hp⟩,hl⟩
end ParetoCreditVault.Audit.Verity.Source.Deployment

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheAliasApproveCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Deployment Initialization.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The alias pre-state satisfies the full, unweakened closure candidate. -/
theorem before_ClosureInvD : ClosureInvD before := by
  have hp := run_defaultPhase cdo strategy underlying underlying bb owner manager borrower fund
    6 0 0 100000 "Borrower" (s := fresh) (fun _ => rfl) deployment_success
  have hl := run_lossPriceEpochs cdo strategy underlying underlying bb owner manager borrower fund
    6 0 0 100000 "Borrower" (s := fresh) (fun _ => rfl) deployment_success
  exact ⟨⟨before_TrancheInvD,hp⟩,hl⟩

/-- All premises of the universal establishment theorem have a successful
generated deployment witness; no pairwise-separation hypothesis is hidden. -/
theorem deployment_closure_nonvacuous : ∃ s t,
    Fresh s ∧ owner ≠ strategy ∧ owner ≠ cdo ∧ cdo ≠ strategy ∧
    cdo ≠ underlying ∧ cdo ≠ underlying ∧ cdo ≠ bb ∧ strategy ≠ underlying ∧
    underlying ≠ owner ∧ bb ≠ owner ∧ cdo ≠ zeroAddress ∧ strategy ≠ zeroAddress ∧
    underlying ≠ owner ∧ underlying ≠ bb ∧
    program s = .success () t ∧ ClosureInvD (t.enterHop owner cdo) := by
  refine ⟨fresh,deployed,fun _ => rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    deployment_success,before_ClosureInvD⟩ <;> decide +kernel

/-- Adding loss epochs and default phase does not remove the admitted alias
obstruction. Generated-deployment reachability is established; Solidity CREATE
and caller reachability remain separate. -/
theorem closure_obstruction : ∃ s t, ClosureInvD s ∧ aaOf s = tokenOf s ∧
    Contract.hopCall (aaOf s) (Tokens.IdleCDOTranche.approve (strategyOf s) 0) s = .success true t ∧
    ¬ ClosureInvD t := by
  have haa : aaOf before = underlying := by decide +kernel
  have ht : tokenOf before = underlying := by decide +kernel
  have hs : strategyOf before = strategy := by decide +kernel
  exact ⟨before,after,before_ClosureInvD,haa.trans ht.symm,
    by simpa only [haa,hs,entry] using approve_success,
    fun h => broken_allowance h.1.1.1⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheAliasApproveCE
