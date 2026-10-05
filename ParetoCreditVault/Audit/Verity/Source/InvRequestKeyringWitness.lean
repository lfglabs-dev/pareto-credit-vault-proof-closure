import ParetoCreditVault.Audit.Verity.Source.InvRequestKeyringClosure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestKeyring
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before (useBB instant : Bool) : ContractState :=
  Keyring.Witness.withKeyring
    (if useBB then InvRequestBBBranchWitness.before instant else InvRequestBranchWitness.before instant)

theorem before_ClosureInvD (useBB instant : Bool) : ClosureInvD (before useBB instant) := by
  cases useBB
  · exact config_ClosureInvD (InvRequestBranchWitness.before_ClosureInvD instant)
  · exact config_ClosureInvD (InvRequestBBBranchWitness.before_ClosureInvD instant)

/-- Four actual live-keyring public branches, including the evaluated dispatch flag. -/
theorem public_nonvacuous (useBB instant : Bool) : ∃ s t v, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoDoesNotRequestItself s ∧ s.readAddrSlot keyringSlot ≠ 0 ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ v ≠ 0 ∧
    (instantTaken (epochPrelude s (strategyOf s) (tokenOf s)) (strategyOf s) ↔ instant = true) ∧
    IdleCDOEpochVariantKeyring.requestWithdraw
      (Keyring.context ctx (fun _ _ => true) (fun _ _ => false))
      1000000000000000000 (if useBB then bbOf s else aaOf s) s = .success v t ∧
    ClosureInvD t := by
  let s := before useBB instant
  have hi : ClosureInvD s := before_ClosureInvD useBB instant
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by cases useBB <;> cases instant <;> decide +kernel
    have hs : strategyOf s = strat := by cases useBB <;> cases instant <;> decide +kernel
    have ht : tokenOf s = tok := by cases useBB <;> cases instant <;> decide +kernel
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  have hself : CdoDoesNotRequestItself s := by
    unfold CdoDoesNotRequestItself; cases useBB <;> cases instant <;> decide +kernel
  have hok : okB ((IdleCDOEpochVariantKeyring.requestWithdraw
      (Keyring.context ctx (fun _ _ => true) (fun _ _ => false))
      1000000000000000000 (if useBB then bbOf s else aaOf s)).run s) = true := by
    cases useBB <;> cases instant <;> decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  have h := run_success_iff.mp hr
  have hv : (match (IdleCDOEpochVariantKeyring.requestWithdraw
      (Keyring.context ctx (fun _ _ => true) (fun _ _ => false))
      1000000000000000000 (if useBB then bbOf s else aaOf s)).run s with
      | .success a _ => a | .revert _ _ => 0) ≠ 0 := by
    cases useBB <;> cases instant <;> decide +kernel
  rw [hr] at hv
  dsimp only at hv
  refine ⟨s,t,v,hi,href,hself,?_,by decide +kernel,hv,?_,h,
    cdo_requestWithdraw_preserves_ClosureInvD (fun _ _ => true) (fun _ _ => false) href hi hself h⟩
  · cases useBB <;> cases instant <;> decide +kernel
  · cases useBB <;> cases instant <;> decide +kernel
end ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestKeyring
