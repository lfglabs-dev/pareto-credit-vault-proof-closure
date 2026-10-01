import ParetoCreditVault.Audit.Verity.Source.InvariantTrancheRequests

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheAliasApproveCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Deployment Initialization.Witness
abbrev fund : Address := 12
def fresh := Deployment.Witness.fresh
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The reviewed wiring permits AA to be the underlying token. This probes
that generated-model domain; it does not claim a Solidity CREATE collision. -/
def program := Deployment.run (Links.initializationCtx cdo strategy underlying underlying bb 6)
  cdo strategy underlying owner manager borrower fund "Borrower" 0 0 100000

def deployed := Deployment.resultState program fresh

theorem deployment_success : program fresh = .success () deployed := by
  have hok : Steps.Witness.okB (program.run fresh) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  have ht : deployed = t := by simp [deployed,Deployment.resultState,hr]
  cases v
  simpa only [ht] using hr

attribute [local irreducible] deployed

def before : ContractState := deployed.enterHop owner cdo

theorem before_TrancheInvD : TrancheInvD before := by
  have hi := Deployment.run_initialInvD cdo strategy underlying underlying bb owner manager borrower fund
    6 0 0 100000 "Borrower" (s := fresh) (fun _ => rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) deployment_success
  have ht := Deployment.run_trancheConsistency cdo strategy underlying underlying bb owner manager borrower fund
    6 0 0 100000 "Borrower" (s := fresh) (fun _ => rfl) deployment_success
  exact ⟨hi,ht⟩

def entry := Contract.hopCall underlying (Tokens.IdleCDOTranche.approve strategy 0)
def after : ContractState := match entry before with
  | .success _ t => t | .revert _ _ => before

theorem approve_success : entry before = .success true after := by
  have hok : Steps.Witness.okB (entry.run before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  have ht : after = t := by simp [after,hr]
  have hv : v = true := by
    have hs : (match entry before with | .success r _ => r | .revert _ _ => false) = true := by decide +kernel
    simpa only [hr] using hs
  subst v
  simpa only [ht] using hr

theorem broken_allowance : ¬ InvD after := by
  intro hi
  have ha := hi.1.allowances.underlying_to_strategy
  have hc : after.thisAddress = cdo := by decide +kernel
  have ht : tokenOf after = underlying := by decide +kernel
  have hs : strategyOf after = strategy := by decide +kernel
  rw [hc,ht,hs] at ha
  have hz : after.storageWords (.scoped underlying.toNat (.map2 1 cdo strategy)) = 0 := by decide +kernel
  change after.storageWords (.scoped underlying.toNat (.map2 1 cdo strategy)) = _ at ha
  rw [hz] at ha
  exact (by decide +kernel : (0 : Uint256) ≠ Tokens.ERC20.MAX_UINT256) ha

/-- All premises of unrestricted public tranche-approve closure, including the
strengthened pre-state and an actual generated success, hold in this witness. -/
theorem obstruction : ∃ s t, TrancheInvD s ∧ aaOf s = tokenOf s ∧
    Contract.hopCall (aaOf s) (Tokens.IdleCDOTranche.approve (strategyOf s) 0) s = .success true t ∧
    ¬ InvD t := by
  have haa : aaOf before = underlying := by decide +kernel
  have ht : tokenOf before = underlying := by decide +kernel
  have hs : strategyOf before = strategy := by decide +kernel
  exact ⟨before,after,before_TrancheInvD,haa.trans ht.symm,
    by simpa only [haa,hs,entry] using approve_success,broken_allowance⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheAliasApproveCE
