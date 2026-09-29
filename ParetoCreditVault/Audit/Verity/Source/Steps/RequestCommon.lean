import ParetoCreditVault.Audit.Common.Exec

namespace ParetoCreditVault.Audit.Verity.Source.Steps

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec

/-- Successful checked addition agrees with the word addition. -/
theorem request_add_value {a b v : Uint256}
    (h : Verity.Stdlib.Math.safeAdd a b = some v) : v = Verity.EVM.Uint256.add a b := by
  dsimp only [Verity.Stdlib.Math.safeAdd] at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

/-- Success inversion for the generated nested-mapping read primitive. -/
theorem request_getMappingN {α : Type} {f : StorageSlot α}
    {keys : List Contracts.MappingKeyWord} {s t : ContractState} {v : Uint256}
    (h : Contracts.getMappingN f keys s = .success v t) :
    v = s.readMapChain f.slot (Contracts.MappingKeyWord.words keys) 0 ∧ t = s := by
  simp only [Contracts.getMappingN, ContractResult.success.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- Success inversion for the generated nested-mapping write primitive. -/
theorem request_setMappingN {α : Type} {f : StorageSlot α}
    {keys : List Contracts.MappingKeyWord} {s t : ContractState} {v : Uint256} {u : Unit}
    (h : Contracts.setMappingN f keys v s = .success u t) :
    t = s.writeMapChain f.slot (Contracts.MappingKeyWord.words keys) 0 v := by
  simp only [Contracts.setMappingN, ContractResult.success.injEq] at h
  exact h.2.symm

/-- Writing a slot's current word leaves the whole state unchanged. -/
@[simp] theorem request_writeSlot_self (s : ContractState) (n : Nat) :
    s.writeSlot n (s.readSlot n) = s := by
  cases s
  simp only [ContractState.writeSlot, ContractState.readSlot, ContractState.storage]
  congr 1
  funext k
  split <;> simp_all

/-- A later write to the same scalar slot supersedes the earlier write. -/
@[simp] theorem request_writeSlot_overwrite (s : ContractState) (n : Nat) (v w : Uint256) :
    (s.writeSlot n v).writeSlot n w = s.writeSlot n w := by
  unfold ContractState.writeSlot
  congr 1
  funext k
  split <;> simp_all

/-- Canonical witnesses for a journal-only frame. -/
theorem request_frame_of_eq {s t : ContractState}
    (h : t = withCallsRd s t.calls t.returndata) : Frame s t :=
  ⟨t.calls, t.returndata, h⟩

set_option hygiene false in
macro "request_prim " hs:ident : tactic => `(tactic| first
  | with_reducible (obtain ⟨rfl, rfl⟩ := request_getMappingN $hs)
  | with_reducible (obtain rfl := request_setMappingN $hs)
  | with_reducible (obtain ⟨ha, rfl⟩ := addU_success.mp $hs; obtain rfl := request_add_value ha)
  | vprim! $hs)

set_option hygiene false in
macro "request_run" : tactic => `(tactic| repeat' (first
  | with_reducible (exact absurd h revertCustomError_not_success)
  | with_reducible (exact absurd hs revertCustomError_not_success)
  | (exfalso; contradiction)
  | (split at hs; request_prim hs)
  | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h; try request_prim hs)
  | (split at h)
  | request_prim h))

end ParetoCreditVault.Audit.Verity.Source.Steps
