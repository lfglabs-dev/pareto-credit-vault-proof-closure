import ParetoCreditVault.Audit.Verity.Source.G1Apr0History
import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideEntry

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Steps Cdo Strategy Invariant
open ParetoCreditVault.Audit.Common.Exec

/-- Extract the real preparation prefix of the generated non-closing stop
segment. No empty-APR0 premise, substitute transition or historical frame is
assumed. The intermediate states are connected by actual generated calls. -/
theorem stopS1_preparation_prefix {ctx : Contracts.ExecutableCallContext}
    {newApr interest loss : Uint256} {strat : Address} {s t : ContractState}
    (hcall : stopS1 ctx newApr interest loss false strat s = .success () t) :
    ∃ (v w z : ContractState) (resolved : Uint256) (prepared : Uint256 × Uint256),
      IdleCDOEpochVariant._skimDonatedAssets ctx s = .success () v ∧
      IdleCDOEpochVariant._resolveStopEpochInterest interest v = .success resolved w ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat resolved w =
        .success prepared z := by
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, pure_bind_c] at hcall
  have h := hcall
  peel ignored v hskim
  cases ignored
  peel resolved w hresolve
  peel prepared z hprepare
  exact ⟨v,w,z,resolved,prepared,hskim,hresolve,hprepare⟩

/-- A successful real public override stop contains a connected preparation
prefix, including the nonempty APR0 case. InvFacts supplies only deployment
wiring here; allocation and suffix transport are separate obligations. -/
theorem public_override_stop_preparation_prefix {ctx : Contracts.ExecutableCallContext}
    {interest : Uint256} {s t : ContractState}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hcall : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
    ∃ (u v w z : ContractState) (resolved : Uint256) (prepared : Uint256 × Uint256),
      Jrnl s u ∧
      IdleCDOEpochVariant._skimDonatedAssets ctx u = .success () v ∧
      IdleCDOEpochVariant._resolveStopEpochInterest interest v = .success resolved w ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) resolved w =
        .success prepared z := by
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  have h : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t := by
    simpa only [IdleCDOEpochVariant.stopEpoch] using hcall
  rw [stopEpoch_segments] at h
  obtain ⟨u,hju,h1⟩ := stopS0_override_success hInterest hI h
  obtain ⟨v,w,z,resolved,prepared,hskim,hresolve,hprepare⟩ := stopS1_preparation_prefix h1
  exact ⟨u,v,w,z,resolved,prepared,hju,hskim,hresolve,hprepare⟩

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
