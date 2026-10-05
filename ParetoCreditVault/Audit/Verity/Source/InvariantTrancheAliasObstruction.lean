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

/-- The old alias probe is outside A-DEPLOY-FRESH-ADDR. -/
theorem before_excluded : ¬ DeploymentWiring before := by
  intro hw
  exact hw.tranche_fresh.1 (by decide +kernel)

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

/-- The malformed generated deployment cannot be a counterexample to InvD. -/
theorem obstruction : ¬ TrancheInvD before := fun h => before_excluded h.1.1.deployment

/-- Every admitted AA/token alias is excluded, independently of execution. -/
theorem alias_excluded {s : ContractState} (h : DeploymentWiring s) : aaOf s ≠ tokenOf s :=
  h.tranche_fresh.1
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheAliasApproveCE
