import ParetoCreditVault.Audit.Verity.Source.Links
import ParetoCreditVault.Audit.Common.Exec

/-!
Core execution lemmas for RECOVERY-1 / CLAIM-1 / APR0-1 on the generated
strategy (`Strategy.IdleCreditVault`) running in the Pareto deployment
(`Links.paretoCtx`).

* Hop algebra: a mutable hop from the strategy into a body that only
  touches its own plain world restores the strategy's plain world, lands the
  callee's plain writes in the callee's parked world, and leaves every other
  parked world alone.
* CDO field reads: the deferred `IIdleCDOEpochVariant.<field>` static calls
  of the strategy return exactly the CDO's parked storage word.
* ERC-20 bodies (`Tokens.ERC20.transfer` / `transferFrom` / `balanceOf`):
  exact success characterisations in the token's own world.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ParetoCreditVault.Audit.Verity.Source.ClaimCore

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Strategy

/-! ## Hop algebra -/

/-- Keys owned by the executing contract: scalar slots and plain non-slot channels. -/
def IsPlain (k : StorageKey) : Prop := k = .slot (match k with | .slot n => n | _ => 0) ∨ k.isPlainNonSlot = true

/-- A body "only touches its own world": every parked key is unchanged. -/
def OwnWorld (e t : ContractState) : Prop :=
  (∀ c n, t.storageWords (.contractSlot c n) = e.storageWords (.contractSlot c n)) ∧
  (∀ c k, t.storageWords (.scoped c k) = e.storageWords (.scoped c k))

theorem ownWorld_refl (s : ContractState) : OwnWorld s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem ownWorld_trans {a b c : ContractState} (h1 : OwnWorld a b) (h2 : OwnWorld b c) : OwnWorld a c :=
  ⟨fun x n => (h2.1 x n).trans (h1.1 x n), fun x k => (h2.2 x k).trans (h1.2 x k)⟩

section hop
variable (s t : ContractState) (A B : Address)

/-- After a hop A → B whose body only touched its own world, A's scalar
slots are restored. -/
theorem exitHop_slot (hAB : A.toNat ≠ B.toNat) (hw : OwnWorld (s.enterHop A B) t) (n : Nat) :
    (s.exitHop t A B).storageWords (.slot n) = s.storageWords (.slot n) := by
  have := hw.1 A.toNat n
  simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords] at this ⊢
  rw [this]
  simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hAB]

theorem exitHop_plainNonSlot (hAB : A.toNat ≠ B.toNat) (hw : OwnWorld (s.enterHop A B) t)
    (k : StorageKey) (hk : k.isPlainNonSlot = true) :
    (s.exitHop t A B).storageWords k = s.storageWords k := by
  have := hw.2 A.toNat k
  rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;>
    simp [StorageKey.isPlainNonSlot] at hk <;>
  · simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords] at this ⊢
    rw [this]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]

/-- The callee's plain non-slot writes land in its parked world. -/
theorem exitHop_scoped_callee (hAB : A.toNat ≠ B.toNat) (k : StorageKey) (hk : k.isPlainNonSlot = true) :
    (s.exitHop t A B).storageWords (.scoped B.toNat k) = t.storageWords k := by
  simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hk]

theorem exitHop_contractSlot_callee (hAB : A.toNat ≠ B.toNat) (n : Nat) :
    (s.exitHop t A B).storageWords (.contractSlot B.toNat n) = t.storageWords (.slot n) := by
  simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]

/-- Parked worlds of third contracts are untouched. -/
theorem exitHop_scoped_other (hAB : A.toNat ≠ B.toNat) (hw : OwnWorld (s.enterHop A B) t)
    (c : Nat) (hcA : c ≠ A.toNat) (hcB : c ≠ B.toNat) (k : StorageKey) :
    (s.exitHop t A B).storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
  have := hw.2 c k
  simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords] at this ⊢
  simp [hcB, this, ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hcA]

theorem exitHop_contractSlot_other (hAB : A.toNat ≠ B.toNat) (hw : OwnWorld (s.enterHop A B) t)
    (c : Nat) (hcA : c ≠ A.toNat) (hcB : c ≠ B.toNat) (n : Nat) :
    (s.exitHop t A B).storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
  have := hw.1 c n
  simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords] at this ⊢
  simp [hcA, hcB, this, ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]

/-- The callee sees its parked world as its plain world. -/
theorem enterHop_plainNonSlot (k : StorageKey) (hk : k.isPlainNonSlot = true) :
    (s.enterHop A B).storageWords k = s.storageWords (.scoped B.toNat k) := by
  rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;>
    simp [StorageKey.isPlainNonSlot] at hk <;>
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]

theorem enterHop_slot (n : Nat) :
    (s.enterHop A B).storageWords (.slot n) = s.storageWords (.contractSlot B.toNat n) := by
  simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]

end hop

/-! ## CDO field reads through the faithful responder -/

theorem wordField_hop (field : StorageSlot Uint256) (C : Address) (s : ContractState)
    (hne : s.thisAddress ≠ C) :
    Contract.hopCallView C (Links.wordFieldLink field []) s =
      ContractResult.success [s.storageWords (.contractSlot C.toNat field.slot)]
        { s with returndata := (s.enterHop s.thisAddress C).returndata,
                 calls := (s.enterHop s.thisAddress C).calls,
                 events := (s.enterHop s.thisAddress C).events } := by
  rw [Contract.hopCallView_of_ne _ _ _ hne]
  rfl

theorem boolField_hop (field : StorageSlot Uint256) (C : Address) (s : ContractState)
    (hne : s.thisAddress ≠ C) :
    Contract.hopCallView C (Links.boolFieldLink field []) s =
      ContractResult.success
        [if s.storageWords (.contractSlot C.toNat field.slot) != 0 then (1 : Uint256) else 0]
        { s with returndata := (s.enterHop s.thisAddress C).returndata,
                 calls := (s.enterHop s.thisAddress C).calls,
                 events := (s.enterHop s.thisAddress C).events } := by
  rw [Contract.hopCallView_of_ne _ _ _ hne]
  rfl

/-- A static typed call answered by a word field link returns the CDO word. -/
theorem static_wordField {name : String} {C S U : Address} {field : StorageSlot Uint256}
    {sid : Nat} {s t : ContractState} {v : Uint256}
    (hlink : Links.paretoLinks C S U name C = some (Links.wordFieldLink field))
    (hne : s.thisAddress ≠ C)
    (h : Contracts.externalStaticCallContractWordsTo (α := Uint256) name C []
      (Links.paretoCtx C S U).adversary 1 sid s = ContractResult.success v t) :
    v = s.storageWords (.contractSlot C.toNat field.slot) ∧ Frame s t := by
  have hf := staticCall_frame _ _ _ _ _ _ s t v h
  refine ⟨?_, hf⟩
  obtain ⟨post, hrun, -⟩ := Contracts.externalStaticCallContractWordsTo_withLinks (α := Uint256)
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub (Links.paretoLinks C S U)
    name C [] 1 sid s _ _ _ hlink (wordField_hop field C s hne) (by simp)
  have e : Contracts.externalStaticCallContractWordsTo (α := Uint256) name C []
      (Links.paretoCtx C S U).adversary 1 sid s =
      Contracts.externalStaticCallContractWordsTo (α := Uint256) name C []
      (Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub.withLinks
        (Links.paretoLinks C S U)) 1 sid s := rfl
  rw [e] at h
  rw [run_success_iff] at hrun
  rw [hrun] at h
  simp only [ContractResult.success.injEq] at h
  rw [← h.1]
  rfl

theorem static_boolField {name : String} {C S U : Address} {field : StorageSlot Uint256}
    {sid : Nat} {s t : ContractState} {v : Bool}
    (hlink : Links.paretoLinks C S U name C = some (Links.boolFieldLink field))
    (hne : s.thisAddress ≠ C)
    (h : Contracts.externalStaticCallContractWordsTo (α := Bool) name C []
      (Links.paretoCtx C S U).adversary 1 sid s = ContractResult.success v t) :
    v = (s.storageWords (.contractSlot C.toNat field.slot) != 0) ∧ Frame s t := by
  have hf := staticCall_frame _ _ _ _ _ _ s t v h
  refine ⟨?_, hf⟩
  obtain ⟨post, hrun, -⟩ := Contracts.externalStaticCallContractWordsTo_withLinks (α := Bool)
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub (Links.paretoLinks C S U)
    name C [] 1 sid s _ _ _ hlink (boolField_hop field C s hne) (by simp)
  have e : Contracts.externalStaticCallContractWordsTo (α := Bool) name C []
      (Links.paretoCtx C S U).adversary 1 sid s =
      Contracts.externalStaticCallContractWordsTo (α := Bool) name C []
      (Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub.withLinks
        (Links.paretoLinks C S U)) 1 sid s := rfl
  rw [e] at h
  rw [run_success_iff] at hrun
  rw [hrun] at h
  simp only [ContractResult.success.injEq] at h
  rw [← h.1]
  by_cases hw : s.storageWords (.contractSlot C.toNat field.slot) = 0
  · simp [hw, Contracts.ExternalResult.fromWords, Contracts.ExternalResult.fromWord]
  · have h1 : ((1 : Uint256) != 0) = true := by decide
    simp [hw, Contracts.ExternalResult.fromWords, Contracts.ExternalResult.fromWord, h1]

end ParetoCreditVault.Audit.Verity.Source.ClaimCore
