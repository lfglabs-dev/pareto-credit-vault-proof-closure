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

/-- Successful checked sub agrees with the word operation. -/
theorem request_sub_value {a b v : Uint256}
    (h : Verity.Stdlib.Math.safeSub a b = some v) : v = Verity.EVM.Uint256.sub a b := by
  dsimp only [Verity.Stdlib.Math.safeSub] at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

/-- Successful checked mul agrees with the word operation. -/
theorem request_mul_value {a b v : Uint256}
    (h : Verity.Stdlib.Math.safeMul a b = some v) : v = Verity.EVM.Uint256.mul a b := by
  dsimp only [Verity.Stdlib.Math.safeMul] at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

/-- Successful checked div agrees with the word operation. -/
theorem request_div_value {a b v : Uint256}
    (h : Verity.Stdlib.Math.safeDiv a b = some v) : v = Verity.EVM.Uint256.div a b := by
  dsimp only [Verity.Stdlib.Math.safeDiv] at h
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

/-- Unpacked Uint256 struct-member read on the symbolic mapping channel. -/
theorem request_struct_read (n o : Nat) (a : Address)
    {s t : ContractState} {v : Uint256}
    (h : Contracts.structMemberAt (α := Uint256) n o none a s = .success v t) :
    v = s.readMapChain n [a.toNat] o ∧ t = s := by
  change ContractResult.success (s.readMapChain n [a.toNat] o) s = .success v t at h
  cases h
  exact ⟨rfl, rfl⟩

/-- Unpacked Uint256 struct-member write on the symbolic mapping channel. -/
theorem request_struct_write (n o : Nat) (a : Address) (v : Uint256)
    {s t : ContractState} {u : Unit}
    (h : Contracts.setStructMemberAt n o none a v s = .success u t) :
    t = s.writeMapChain n [a.toNat] o v := by
  change ContractResult.success () (s.writeMapChain n [a.toNat] o v) = .success u t at h
  cases h
  rfl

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
  | with_reducible (obtain ⟨rfl, rfl⟩ := request_getMappingN $hs; try clear $hs)
  | with_reducible (obtain rfl := request_setMappingN $hs; try clear $hs)
  | with_reducible (obtain ⟨ha, rfl⟩ := addU_success.mp $hs; obtain rfl := request_add_value ha; clear ha; try clear $hs)
  | with_reducible (obtain ⟨ha, rfl⟩ := subU_success.mp $hs; obtain rfl := request_sub_value ha; clear ha; try clear $hs)
  | with_reducible (obtain ⟨ha, rfl⟩ := mulU_success.mp $hs; obtain rfl := request_mul_value ha; clear ha; try clear $hs)
  | with_reducible (obtain ⟨ha, rfl⟩ := divU_success.mp $hs; obtain rfl := request_div_value ha; clear ha; try clear $hs)
  | with_reducible (obtain ⟨rfl, rfl⟩ := request_struct_read _ _ _ $hs; try clear $hs)
  | with_reducible (obtain rfl := request_struct_write _ _ _ _ $hs; try clear $hs)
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
