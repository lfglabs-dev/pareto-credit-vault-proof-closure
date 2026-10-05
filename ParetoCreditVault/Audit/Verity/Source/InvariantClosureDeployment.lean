import ParetoCreditVault.Audit.Verity.Source.InvariantClosureCollection
import ParetoCreditVault.Audit.Verity.Source.InvariantTrancheAliasObstruction

namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Fresh generated deployment establishes all four candidate clauses with
A-DEPLOY-FRESH-ADDR in addition to the existing wiring hypotheses. -/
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
    (hfaddr : aa ≠ token ∧ aa ≠ strategy ∧ bb ≠ token ∧ bb ≠ strategy)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.ClosureInvD (t.enterHop owner cdo) := by
  have hi := run_initialInvD cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh howner hocdo hcstr hctok hcaa hcbb hstok
    haaowner hbbowner hc0 hs0 hto htranches hfaddr h
  have ht := run_trancheConsistency cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh h
  have hp := run_defaultPhase cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh h
  have hl := run_lossPriceEpochs cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh h
  exact ⟨⟨⟨hi,ht⟩,hp⟩,hl⟩
end ParetoCreditVault.Audit.Verity.Source.Deployment

namespace ParetoCreditVault.Audit.Verity.Source.Deployment.Witness
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Initialization.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem after_ClosureInvD : Invariant.ClosureInvD after := by
  have hs := succeeds_true
  unfold succeeds at hs
  exact resultState_property program fresh (fun t => Invariant.ClosureInvD (t.enterHop owner cdo))
    (fun _ _ h => run_initialClosureInvD cdo strategy underlying aa bb owner manager borrower fund
      6 0 0 100000 "Borrower" (fun _ => rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) h) hs

/-- Kernel witness includes every fresh-deployment hypothesis and generated success. -/
theorem deployment_closure_nonvacuous : ∃ s t,
    Fresh s ∧ owner ≠ strategy ∧ owner ≠ cdo ∧ cdo ≠ strategy ∧
    cdo ≠ underlying ∧ cdo ≠ aa ∧ cdo ≠ bb ∧ strategy ≠ underlying ∧
    aa ≠ owner ∧ bb ≠ owner ∧ cdo ≠ zeroAddress ∧ strategy ≠ zeroAddress ∧
    underlying ≠ owner ∧ aa ≠ bb ∧
    (aa ≠ underlying ∧ aa ≠ strategy ∧ bb ≠ underlying ∧ bb ≠ strategy) ∧
    program s = .success () t ∧ Invariant.ClosureInvD (t.enterHop owner cdo) := by
  have hok : Steps.Witness.okB (program.run fresh) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp h
  cases v
  have hi := run_initialClosureInvD cdo strategy underlying aa bb owner manager borrower fund
    6 0 0 100000 "Borrower" (fun _ => rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hr
  refine ⟨fresh,t,fun _ => rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hr,hi⟩ <;> decide +kernel
end ParetoCreditVault.Audit.Verity.Source.Deployment.Witness
