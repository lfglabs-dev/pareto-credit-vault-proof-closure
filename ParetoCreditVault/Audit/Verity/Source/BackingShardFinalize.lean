import ParetoCreditVault.Audit.Verity.Source.BackingPending
import ParetoCreditVault.Audit.Verity.Source.Steps.Claims

/-!
B7 as first stated (`Pending.BackingFinalizeUnpremised`) is false: the nonempty-tranche premise
`0 < supplyAA ∨ 0 < supplyBB` does not exclude an empty AA tranche next to a
nonempty BB tranche whose saved NAV is zero. The strategy's final BB NAV is then
zero (`BackingFinalize.bbNAV_of_savedBB_zero`), so the forced-accounting seed books the whole
strategy balance on the empty AA tranche and `SupplyZeroImpliesNavZero` fails.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardFinalize

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open BackingDefs Cdo Invariant Steps

namespace Witness

def before : ContractState :=
  Links.writeKey (Links.writeKey (Links.writeKey (Links.writeKey publicWitnessState
    (.scoped 2 (.addr 201)) 3) (.scoped 5 (.addr 5)) 4) (.scoped 6 (.addr 5)) 4) (.contractSlot 6 2) 1

abbrev run := IdleCDOEpochVariant.finalizeDefault publicWitnessCtx 1 (Core.Address.ofNat 1) before

def observations (r : ContractResult Unit) : Bool :=
  match r with
  | .success _ t => decide ((Price1Proof.supplyOf t (aaOf t)).val = 0 ∧ navAAOf t = 1 ∧
      navBBOf t = 0 ∧ stratBalOf t = 1)
  | .revert _ _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem run_observations : observations run = true := by decide +kernel

theorem before_wiring : DeploymentWiring before := by
  constructor
  · constructor <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem before_backing : BackingInv before := by
  constructor
  · decide
  · decide
  · constructor <;> intro _ <;> decide
  · decide
  · decide

theorem before_premise :
    0 < (Price1Proof.supplyOf before (aaOf before)).val ∨
      0 < (Price1Proof.supplyOf before (bbOf before)).val :=
  Or.inr (by decide)

theorem before_aa_empty : (Price1Proof.supplyOf before (aaOf before)).val = 0 := by decide

theorem before_navBB_zero : navBBOf before = 0 := by decide

end Witness

/-- Kernel-checked counterexample: every hypothesis of `Pending.BackingFinalizeUnpremised`
holds on `Witness.before` (AA empty, BB supply 1 with saved NAV 0), the generated
`finalizeDefault` succeeds, and the post-state books NAV 1 on the empty AA tranche. -/
theorem backingFinalize_counterexample : ∃ s t : ContractState,
    DeploymentWiring s ∧
    RefinesPareto publicWitnessCtx s.thisAddress (strategyOf s) (tokenOf s) ∧ BackingInv s ∧
    (0 < (Price1Proof.supplyOf s (aaOf s)).val ∨ 0 < (Price1Proof.supplyOf s (bbOf s)).val) ∧
    IdleCDOEpochVariant.finalizeDefault publicWitnessCtx 1 (Core.Address.ofNat 1) s = .success () t ∧
    ¬ BackingInv t := by
  have ho := Witness.run_observations
  cases he : Witness.run with
  | «revert» msg t => simp [he, Witness.observations] at ho
  | success u t =>
    cases u
    rw [he] at ho
    change decide ((Price1Proof.supplyOf t (aaOf t)).val = 0 ∧ navAAOf t = 1 ∧
      navBBOf t = 0 ∧ stratBalOf t = 1) = true at ho
    obtain ⟨hz,ha,-,-⟩ := of_decide_eq_true ho
    refine ⟨Witness.before,t,Witness.before_wiring,publicWitness_refines,Witness.before_backing,
      Witness.before_premise,he,?_⟩
    intro hi
    have hn := hi.navAA_zero hz
    omega

/-- B7 with the weaker `supplyAA ∨ supplyBB` premise is false. -/
theorem backingFinalize_false : ¬ Pending.BackingFinalizeUnpremised := by
  intro hP
  obtain ⟨s,t,hw,href,hb,hne,he,hn⟩ := backingFinalize_counterexample
  exact hn (hP hw href hb hne he)

end ParetoCreditVault.Audit.Verity.Source.BackingShardFinalize
