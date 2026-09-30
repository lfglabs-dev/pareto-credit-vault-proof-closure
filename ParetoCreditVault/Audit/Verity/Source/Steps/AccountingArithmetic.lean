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

set_option hygiene false in
/-- `astepE x hx`: split the leading checked-arithmetic `bind` of `h`, name the
result `x` and record `hx : x = <wrapping operation>` without substituting. -/
macro "astepE " x:ident hx:ident : tactic => `(tactic|
  (rw [bindM_success] at h; obtain ⟨$x, _, hs, h⟩ := h;
   first
   | with_reducible (obtain ⟨ha, rfl⟩ := addI_success.mp hs; have $hx := accounting_addI_value ha; clear ha hs)
   | with_reducible (obtain ⟨ha, rfl⟩ := subI_success.mp hs; have $hx := accounting_subI_value ha; clear ha hs)
   | with_reducible (obtain ⟨ha, rfl⟩ := mulI_success.mp hs; have $hx := accounting_mulI_value ha; clear ha hs)
   | with_reducible (obtain ⟨_, _, $hx, rfl⟩ := divI_success hs; clear hs)
   | with_reducible (obtain ⟨ha, rfl⟩ := negI_success.mp hs; have $hx := accounting_negI_value ha; clear ha hs)
   | with_reducible (obtain ⟨ha, rfl⟩ := addU_success.mp hs; have $hx := request_add_value ha; clear ha hs)
   | with_reducible (obtain ⟨ha, rfl⟩ := subU_success.mp hs; have $hx := request_sub_value ha; clear ha hs)
   | with_reducible (obtain ⟨ha, rfl⟩ := mulU_success.mp hs; have $hx := request_mul_value ha; clear ha hs)
   | with_reducible (obtain ⟨ha, rfl⟩ := divU_success.mp hs; have $hx := request_div_value ha; clear ha hs)))

set_option hygiene false in
/-- `gget x hx`: a scalar-slot read at the head of `h`; `hx : x = st.readSlot n`. -/
macro "gget " x:ident hx:ident : tactic => `(tactic|
  (rw [bindM_success] at h; obtain ⟨$x, _, hs, h⟩ := h;
   obtain ⟨$hx, rfl⟩ := getStorage_inv hs; clear hs))

set_option hygiene false in
/-- `gaddr x hx`: an address-slot read at the head of `h`. -/
macro "gaddr " x:ident hx:ident : tactic => `(tactic|
  (rw [bindM_success] at h; obtain ⟨$x, _, hs, h⟩ := h;
   obtain ⟨$hx, rfl⟩ := getStorageAddr_inv hs; clear hs))

end ParetoCreditVault.Audit.Verity.Source.Steps
