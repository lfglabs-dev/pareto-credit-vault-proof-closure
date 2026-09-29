import ParetoCreditVault.Audit.Verity.Source.Steps.RequestCommon

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec

/-- Successful checked signed add equals the explicit word operation. -/
theorem accounting_addI_value {a b v : Int256}
    (h : Core.Int256.safeAdd a b = some v) : v = Core.Int256.add a b := by
  dsimp only [Core.Int256.safeAdd] at h
  split at h <;> first | exact (Option.some.inj h).symm | cases h

/-- Successful checked signed sub equals the explicit word operation. -/
theorem accounting_subI_value {a b v : Int256}
    (h : Core.Int256.safeSub a b = some v) : v = Core.Int256.sub a b := by
  dsimp only [Core.Int256.safeSub] at h
  split at h <;> first | exact (Option.some.inj h).symm | cases h

/-- Successful checked signed mul equals the explicit word operation. -/
theorem accounting_mulI_value {a b v : Int256}
    (h : Core.Int256.safeMul a b = some v) : v = Core.Int256.mul a b := by
  dsimp only [Core.Int256.safeMul] at h
  split at h <;> first | exact (Option.some.inj h).symm | cases h

/-- Successful checked signed div equals the explicit word operation. -/
theorem accounting_divI_value {a b v : Int256}
    (h : Core.Int256.safeDiv a b = some v) : v = Core.Int256.div a b := by
  dsimp only [Core.Int256.safeDiv] at h
  split at h <;> first | exact (Option.some.inj h).symm | cases h

/-- Successful checked signed neg equals the explicit word operation. -/
theorem accounting_negI_value {a v : Int256}
    (h : Core.Int256.safeNeg a = some v) : v = Core.Int256.neg a := by
  dsimp only [Core.Int256.safeNeg] at h
  split at h <;> first | exact (Option.some.inj h).symm | cases h

set_option hygiene false in
macro "accounting_prim " hs:ident : tactic => `(tactic| first
  | with_reducible (obtain ⟨ha, rfl⟩ := addI_success.mp $hs; obtain rfl := accounting_addI_value ha; clear ha; try clear $hs)
  | with_reducible (obtain ⟨ha, rfl⟩ := subI_success.mp $hs; obtain rfl := accounting_subI_value ha; clear ha; try clear $hs)
  | with_reducible (obtain ⟨ha, rfl⟩ := mulI_success.mp $hs; obtain rfl := accounting_mulI_value ha; clear ha; try clear $hs)
  | with_reducible (obtain ⟨_, _, rfl, rfl⟩ := divI_success $hs; try clear $hs)
  | with_reducible (obtain ⟨ha, rfl⟩ := negI_success.mp $hs; obtain rfl := accounting_negI_value ha; clear ha; try clear $hs)
  | request_prim $hs)

end ParetoCreditVault.Audit.Verity.Source.Steps
