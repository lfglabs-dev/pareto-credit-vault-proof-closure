import ParetoCreditVault.Audit.Verity.Source.G2LossLedger
import ParetoCreditVault.Audit.Verity.Source.G2LossAPR0Witness
namespace ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Invariant
open Cdo Strategy Steps StepsCdo Deployment
open Steps.StopWitness
set_option maxRecDepth 20000

def ReceiptAllocation (s : ContractState) (interest loss : Uint256) : Prop :=
    let p := G2LossCombined.combinedPrefix s (strategyOf s) (tokenOf s) interest
    let w := p.enterHop p.thisAddress (strategyOf s)
    let q := G2Loss.normalQ s + openAPR0Sum s +
      (G2LossCombined.prepared s (strategyOf s) (tokenOf s) interest).1.val
    Spec.ExplicitLossAllocation loss.val q
      (lossActiveBasisValue w p.thisAddress (strategyOf s) (tokenOf s)).val
      (q - (stopLossPreviewValue p (strategyOf s) (tokenOf s) loss).1.val)
      (stopLossPreviewValue p (strategyOf s) (tokenOf s) loss).2.val

/-- All premises of the receipt-identified public theorem hold jointly. -/
theorem zero_override_receipt_joint_nonvacuity : ∃ s t,
    InvFacts s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 ∧
    ((0 : Uint256) = 0 ∨ (0 : Uint256) > 1) ∧
    (20 : Uint256) ≠ 0 ∧ 0 < openAPR0Sum s ∧
    IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 20 s = .success () t ∧
    ReceiptAllocation s 0 20 := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) :=
    pareto_refines cdoAddr stratAddr tokAddr
  have hp : before.storageWords (.contractSlot (strategyOf before).toNat
    IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by decide +kernel
  have hb : (0 : Uint256) = 0 ∨ (0 : Uint256) > 1 := by decide +kernel
  have hl : (20 : Uint256) ≠ 0 := by decide +kernel
  have hr := public_run
  have ha := G2LossLedger.stopEpochWithDuration_receipt_allocation before facts
    (ctx := ctx) (apr := 7) (interest := 0) (duration := 1) (loss := 20) (t := publicAfter)
    href hp hb hl hr
  exact ⟨before, publicAfter, facts, href, hp, hb, hl, by rw [apr0_sum]; decide, hr, ha⟩

/-- All premises of the receipt-identified public theorem hold jointly. -/
theorem fixed_override_receipt_joint_nonvacuity : ∃ s t,
    InvFacts s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 ∧
    ((100 : Uint256) = 0 ∨ (100 : Uint256) > 1) ∧
    (20 : Uint256) ≠ 0 ∧ 0 < openAPR0Sum s ∧
    IdleCDOEpochVariant.stopEpochWithDuration ctx 0 100 1 20 s = .success () t ∧
    ReceiptAllocation s 100 20 := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) :=
    pareto_refines cdoAddr stratAddr tokAddr
  have hp : before.storageWords (.contractSlot (strategyOf before).toNat
    IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by decide +kernel
  have hb : (100 : Uint256) = 0 ∨ (100 : Uint256) > 1 := by decide +kernel
  have hl : (20 : Uint256) ≠ 0 := by decide +kernel
  have hr := override_run
  have ha := G2LossLedger.stopEpochWithDuration_receipt_allocation before facts
    (ctx := ctx) (apr := 0) (interest := 100) (duration := 1) (loss := 20) (t := overrideAfter)
    href hp hb hl hr
  exact ⟨before, overrideAfter, facts, href, hp, hb, hl, by rw [apr0_sum]; decide, hr, ha⟩

end ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness
