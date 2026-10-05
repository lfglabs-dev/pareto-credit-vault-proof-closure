import ParetoCreditVault.Audit.Verity.Source.G1Apr0
import ParetoCreditVault.Audit.Verity.Source.Deployment

set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Apr0Full Invariant InitializationFrame

/-- Transaction-boundary freshness requested from INV-1. A stop may write the
current rate before its deposit advances the epoch; this is not a mid-call invariant. -/
def Apr0RateFresh (s : ContractState) : Prop :=
  s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot = 0 →
    ∀ e : Uint256, (epoch (strategyView s)).val ≤ e.val →
      (strategyView s).readMapUint 220 e = 0

/-- All zero mapping worlds imply freshness, independently of scalar epochs. -/
theorem Apr0RateFresh_of_maps {s : ContractState} (h : MapsZero s) :
    Apr0RateFresh s := by
  intro _ e _
  have hz := maps_enter s s.thisAddress (strategyOf s) h
  exact hz.1 (.mapUint 220 e) rfl

/-- Fresh generated initialization establishes the requested freshness clause. -/
theorem run_Apr0RateFresh
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Deployment.Fresh s)
    (h : Deployment.run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Apr0RateFresh (t.enterHop owner cdo) := by
  have hi : MapsZero s := ⟨fun _ _ => hfresh _, fun _ _ _ => hfresh _⟩
  have hz := (Deployment.run_maps cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t hi h).2
  exact Apr0RateFresh_of_maps (maps_enter t owner cdo hz)

/-- Joint generated fresh-deployment fixture, without a storage patch. -/
theorem deployment_after_Apr0RateFresh : Apr0RateFresh Deployment.Witness.after :=
  Apr0RateFresh_of_maps Deployment.Witness.after_maps_zero

/-- The default guard makes freshness unconditional on a default boundary. -/
theorem Apr0RateFresh_of_default {s : ContractState}
    (h : s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot ≠ 0) :
    Apr0RateFresh s := by
  intro hn
  exact False.elim (h hn)

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
