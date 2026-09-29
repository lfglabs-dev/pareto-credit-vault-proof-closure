import Lean
import Contracts.Common
import Verity.Proofs.Stdlib.Int256

/-!
# Symbolic execution library for generated Verity contracts

Reusable success-inversion lemmas for the `Contract` primitives the
`verity_contract`-generated Pareto model is built from, plus storage-world
frame relations for cross-contract hops and two small tactic macros. The
library depends on Verity only (no model import), so every property module
can use it.

Proof style.  A success hypothesis `h : body s = .success v s'` of a generated
body is taken apart one `bind` at a time (`bindM_success`, macro `peel`); each
primitive step is then inverted by the matching `*_inv` / `*_success` lemma,
which pins the returned value and the intermediate state.  Nothing is
evaluated by `decide`: whole entry points are far too large for the kernel.

Sections
1. Monad: `bind` / `pure` / `Contract.run` / `tryWith` / `selfCall` /
   `hopCall` / `hopCallView` inversions.
2. Primitive storage / context reads and writes.
3. Checked arithmetic (`addPanic` / `subPanic` / `mulPanic` / `divPanic` on
   `Uint256` and `Int256`, `negPanic`) and the value lemmas of their `safe*`
   kernels.
4. Frames: `Frame` (only journal / returndata differ), `SlotAgree` (every
   scalar slot agrees), static external calls are `Frame`s.
5. Hop worlds.  `KeyAgree A s t`: `t` and `s` agree on every PARKED storage
   key (`.contractSlot c _`, `.scoped c _`) of every contract id `c ∉ A`.
   Plain writes preserve it for every `A`; a `hopCall` into `callee` from
   `this` preserves it when `A this` and `A callee` and the callee body does;
   and a caller's own plain world (`.slot n`, address slots, mappings) is
   restored exactly by a `hopCall` whose callee body satisfies `KeyAgree A`
   with `¬ A this` (`hopCall_plain`).
6. Tactics `peel` / `peelu`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Common.Exec

open Verity

/-! ## 1. Monad -/

theorem bindM_success {α β : Type} {m : Contract α} {f : α → Contract β}
    {s s' : ContractState} {b : β} :
    (m >>= f) s = ContractResult.success b s' ↔
      ∃ a s1, m s = ContractResult.success a s1 ∧ f a s1 = ContractResult.success b s' := by
  show Verity.bind m f s = _ ↔ _
  unfold Verity.bind
  cases m s <;> simp

theorem bind_success {α β : Type} {m : Contract α} {f : α → Contract β}
    {s s' : ContractState} {b : β} :
    Verity.bind m f s = ContractResult.success b s' ↔
      ∃ a s1, m s = ContractResult.success a s1 ∧ f a s1 = ContractResult.success b s' :=
  bindM_success

theorem pure_success {α : Type} {a b : α} {s s' : ContractState} :
    (Pure.pure a : Contract α) s = ContractResult.success b s' ↔ a = b ∧ s = s' := by
  show ContractResult.success a s = _ ↔ _
  simp

theorem vpure_success {α : Type} {a b : α} {s s' : ContractState} :
    (Verity.pure a : Contract α) s = ContractResult.success b s' ↔ a = b ∧ s = s' := by
  show ContractResult.success a s = _ ↔ _
  simp

theorem run_success_iff {α : Type} {c : Contract α} {s s' : ContractState} {a : α} :
    Contract.run c s = ContractResult.success a s' ↔ c s = ContractResult.success a s' := by
  unfold Contract.run
  cases c s <;> simp

/-- `tryWith` (the lowering of `tryCall attempt then ok catch fail`): either
the attempt succeeds and the success continuation runs on its post-state, or
the attempt reverts and the handler runs on the PRE-state (rollback). -/
theorem tryWith_success {α : Type} {att : Contract α} {ok : α → Contract Unit}
    {fail : String → Contract Unit} {s s' : ContractState} {u : Unit} :
    Contract.tryWith att ok fail s = ContractResult.success u s' ↔
      (∃ v t, att s = ContractResult.success v t ∧ ok v t = ContractResult.success u s') ∨
      (∃ msg t, att s = ContractResult.revert msg t ∧ fail msg s = ContractResult.success u s') := by
  unfold Contract.tryWith Contract.run
  cases h : att s <;> simp

/-- A same-address CALL (`this.f(..)`): the body runs in the same storage
world with `sender := this`; success restores the caller's context fields. -/
theorem selfCall_success {α : Type} {body : Contract α} {s s' : ContractState} {v : α} :
    Contract.selfCall body s = ContractResult.success v s' ↔
      ∃ t, body { s with sender := s.thisAddress, msgValue := 0, returndata := [] } =
          ContractResult.success v t ∧
        s' = { t with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue } := by
  unfold Contract.selfCall
  dsimp only
  constructor
  · intro h
    split at h
    · rename_i v' t ht
      simp only [ContractResult.success.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨t, ht, rfl⟩
    · cases h
  · rintro ⟨t, ht, rfl⟩
    rw [ht]

theorem hopCall_success {α : Type} {callee : Address} {body : Contract α}
    {s s' : ContractState} {v : α} (hne : s.thisAddress ≠ callee) :
    Contract.hopCall callee body s = ContractResult.success v s' ↔
      ∃ t, body (s.enterHop s.thisAddress callee) = ContractResult.success v t ∧
        s' = s.exitHop t s.thisAddress callee := by
  rw [Contract.hopCall_of_ne callee body s hne]
  constructor
  · intro h
    split at h
    · rename_i v' t ht
      simp only [ContractResult.success.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨t, ht, rfl⟩
    · cases h
  · rintro ⟨t, ht, rfl⟩
    rw [ht]

theorem hopCallView_success {α : Type} {callee : Address} {body : Contract α}
    {s s' : ContractState} {v : α} (hne : s.thisAddress ≠ callee) :
    Contract.hopCallView callee body s = ContractResult.success v s' ↔
      ∃ t, body (s.enterHop s.thisAddress callee) = ContractResult.success v t ∧
        s' = { s with returndata := t.returndata, calls := t.calls, events := t.events } := by
  rw [Contract.hopCallView_of_ne callee body s hne]
  constructor
  · intro h
    split at h
    · rename_i v' t ht
      simp only [ContractResult.success.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨t, ht, rfl⟩
    · cases h
  · rintro ⟨t, ht, rfl⟩
    rw [ht]

/-- A view hop never changes the caller's storage (any target, including the
same address). -/
theorem hopCallView_storage {α : Type} {callee : Address} {body : Contract α}
    {s s' : ContractState} {v : α}
    (h : Contract.hopCallView callee body s = ContractResult.success v s') :
    s'.storageWords = s.storageWords ∧ s'.thisAddress = s.thisAddress ∧ s'.sender = s.sender := by
  unfold Contract.hopCallView at h
  split at h
  · split at h
    · simp only [ContractResult.success.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · split at h
    · simp only [ContractResult.success.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
    · cases h

/-! ### Small-state wrappers

Record updates `{ s with f := .. }` copy `s` into every field; nesting them
along a long execution makes proof terms blow up. The inversion lemmas below
therefore name each non-storage update with a definition. -/

/-- Journal / returndata update. -/
def withCallsRd (s : ContractState) (c : List ExternalCall) (r : List Nat) : ContractState :=
  { s with calls := c, returndata := r }

/-- Event-log append. -/
def withEvent (s : ContractState) (e : Event) : ContractState :=
  { s with events := s.events ++ [e] }

/-- The state after `setMapping` (mapping write plus the known-address set). -/
def mapState (s : ContractState) (n : Nat) (k : Address) (v : Uint256) : ContractState :=
  { s.writeMap n k v with knownAddresses := fun m =>
      if m == n then (s.knownAddresses m).insert k else s.knownAddresses m }

@[simp] theorem withCallsRd_storageWords (s : ContractState) c r :
    (withCallsRd s c r).storageWords = s.storageWords := rfl
@[simp] theorem withCallsRd_thisAddress (s : ContractState) c r :
    (withCallsRd s c r).thisAddress = s.thisAddress := rfl
@[simp] theorem withCallsRd_sender (s : ContractState) c r :
    (withCallsRd s c r).sender = s.sender := rfl
@[simp] theorem withCallsRd_blockTimestamp (s : ContractState) c r :
    (withCallsRd s c r).blockTimestamp = s.blockTimestamp := rfl
@[simp] theorem withCallsRd_readSlot (s : ContractState) c r n :
    (withCallsRd s c r).readSlot n = s.readSlot n := rfl
@[simp] theorem withCallsRd_readAddrSlot (s : ContractState) c r n :
    (withCallsRd s c r).readAddrSlot n = s.readAddrSlot n := rfl
@[simp] theorem withEvent_storageWords (s : ContractState) e :
    (withEvent s e).storageWords = s.storageWords := rfl
@[simp] theorem withEvent_thisAddress (s : ContractState) e :
    (withEvent s e).thisAddress = s.thisAddress := rfl
@[simp] theorem withEvent_sender (s : ContractState) e :
    (withEvent s e).sender = s.sender := rfl
@[simp] theorem withEvent_blockTimestamp (s : ContractState) e :
    (withEvent s e).blockTimestamp = s.blockTimestamp := rfl
@[simp] theorem withEvent_readSlot (s : ContractState) e n :
    (withEvent s e).readSlot n = s.readSlot n := rfl
@[simp] theorem withEvent_readAddrSlot (s : ContractState) e n :
    (withEvent s e).readAddrSlot n = s.readAddrSlot n := rfl
@[simp] theorem mapState_storageWords (s : ContractState) n k v :
    (mapState s n k v).storageWords = (s.writeMap n k v).storageWords := rfl
@[simp] theorem mapState_thisAddress (s : ContractState) n k v :
    (mapState s n k v).thisAddress = s.thisAddress := rfl
@[simp] theorem mapState_sender (s : ContractState) n k v :
    (mapState s n k v).sender = s.sender := rfl
@[simp] theorem mapState_blockTimestamp (s : ContractState) n k v :
    (mapState s n k v).blockTimestamp = s.blockTimestamp := rfl
@[simp] theorem mapState_readSlot (s : ContractState) n k v m :
    (mapState s n k v).readSlot m = s.readSlot m := by
  simp [ContractState.readSlot, ContractState.storage, mapState, ContractState.writeMap]
@[simp] theorem mapState_readAddrSlot (s : ContractState) n k v m :
    (mapState s n k v).readAddrSlot m = s.readAddrSlot m := by
  simp [ContractState.readAddrSlot, ContractState.storageAddr, mapState, ContractState.writeMap]

/-! ## 2. Primitive reads and writes -/

theorem getStorage_inv {f : StorageSlot Uint256} {s st : ContractState} {x : Uint256}
    (h : getStorage f s = ContractResult.success x st) :
    x = s.readSlot f.slot ∧ st = s := by
  simp [getStorage] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem getStorageAddr_inv {f : StorageSlot Address} {s st : ContractState} {x : Address}
    (h : getStorageAddr f s = ContractResult.success x st) :
    x = s.readAddrSlot f.slot ∧ st = s := by
  simp [getStorageAddr] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem setStorage_inv {f : StorageSlot Uint256} {v : Uint256} {s st : ContractState} {u : Unit}
    (h : setStorage f v s = ContractResult.success u st) : st = s.writeSlot f.slot v := by
  simp [setStorage] at h
  exact h.symm

theorem setStorageAddr_inv {f : StorageSlot Address} {v : Address} {s st : ContractState} {u : Unit}
    (h : setStorageAddr f v s = ContractResult.success u st) : st = s.writeAddrSlot f.slot v := by
  simp [setStorageAddr] at h
  exact h.symm

theorem getMapping_inv {f : StorageSlot (Address → Uint256)} {k : Address}
    {s st : ContractState} {x : Uint256}
    (h : getMapping f k s = ContractResult.success x st) : x = s.readMap f.slot k ∧ st = s := by
  simp only [getMapping, ContractResult.success.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem getMappingUint_inv {f : StorageSlot (Uint256 → Uint256)} {k : Uint256}
    {s st : ContractState} {x : Uint256}
    (h : getMappingUint f k s = ContractResult.success x st) :
    x = s.readMapUint f.slot k ∧ st = s := by
  simp only [getMappingUint, ContractResult.success.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem setMappingUint_inv {f : StorageSlot (Uint256 → Uint256)} {k v : Uint256}
    {s st : ContractState} {u : Unit}
    (h : setMappingUint f k v s = ContractResult.success u st) :
    st = s.writeMapUint f.slot k v := by
  simp only [setMappingUint, ContractResult.success.injEq] at h
  exact h.2.symm

theorem msgSender_inv {s st : ContractState} {x : Address}
    (h : msgSender s = ContractResult.success x st) : x = s.sender ∧ st = s := by
  simp [msgSender] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem contractAddress_inv {s st : ContractState} {x : Address}
    (h : contractAddress s = ContractResult.success x st) : x = s.thisAddress ∧ st = s := by
  simp [contractAddress] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem blockTimestamp_inv {s st : ContractState} {x : Uint256}
    (h : blockTimestamp s = ContractResult.success x st) : x = s.blockTimestamp ∧ st = s := by
  simp [blockTimestamp] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem require_inv {b : Bool} {msg : String} {s st : ContractState} {u : Unit}
    (h : require b msg s = ContractResult.success u st) : b = true ∧ st = s := by
  unfold require at h
  split at h
  · simp only [ContractResult.success.injEq] at h
    exact ⟨by assumption, h.2.symm⟩
  · exact absurd h (by simp)

theorem revertCustomError_not_success {name : String} {args : List String}
    {s st : ContractState} {u : Unit} :
    ¬ Contracts.revertCustomError name args s = ContractResult.success u st := by
  simp [Contracts.revertCustomError, require]

theorem requireCustomError_inv {b : Bool} {name : String} {args : List String}
    {s st : ContractState} {u : Unit}
    (h : Contracts.requireCustomError b name args s = ContractResult.success u st) :
    b = true ∧ st = s := by
  unfold Contracts.requireCustomError at h
  cases b
  · exact absurd h revertCustomError_not_success
  · simp only [if_true] at h
    exact ⟨rfl, ((pure_success (a := ()) (b := u)).mp h).2.symm⟩

theorem emitEvent_inv {name : String} {args ia : List Uint256} {s st : ContractState} {u : Unit}
    (h : emitEvent name args ia s = ContractResult.success u st) :
    st = withEvent s { name := name, args := args, indexedArgs := ia } := by
  simp only [emitEvent, ContractResult.success.injEq] at h
  exact h.2.symm


/-- `bind` is associative in `Contract` (definitionally); used to flatten
inlined helper bodies before peeling. -/
theorem bind_assoc_c {α β γ : Type} (m : Contract α) (f : α → Contract β) (g : β → Contract γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s
  show Verity.bind (Verity.bind m f) g s = Verity.bind m (fun a => Verity.bind (f a) g) s
  unfold Verity.bind
  cases m s <;> rfl

theorem ite_bind_c {α β : Type} (c : Prop) [Decidable c] (a b : Contract α) (f : α → Contract β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl

theorem pure_bind_c {α β : Type} (a : α) (f : α → Contract β) :
    (Pure.pure a >>= f : Contract β) = f a := rfl

theorem getMapping2_inv {f : StorageSlot (Address → Address → Uint256)} {k1 k2 : Address}
    {s st : ContractState} {x : Uint256}
    (h : getMapping2 f k1 k2 s = ContractResult.success x st) :
    x = s.readMap2 f.slot k1 k2 ∧ st = s := by
  simp only [getMapping2, ContractResult.success.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem setMapping2_inv {f : StorageSlot (Address → Address → Uint256)} {k1 k2 : Address}
    {v : Uint256} {s st : ContractState} {u : Unit}
    (h : setMapping2 f k1 k2 v s = ContractResult.success u st) :
    st = s.writeMap2 f.slot k1 k2 v := by
  simp only [setMapping2, ContractResult.success.injEq] at h
  exact h.2.symm

theorem setMapping_inv {f : StorageSlot (Address → Uint256)} {k : Address}
    {v : Uint256} {s st : ContractState} {u : Unit}
    (h : setMapping f k v s = ContractResult.success u st) : st = mapState s f.slot k v := by
  simp only [setMapping, ContractResult.success.injEq] at h
  exact h.2.symm

/-! ## 3. Checked arithmetic -/

theorem requireSomeUint_success {o : Option Uint256} {msg : String}
    {s s' : ContractState} {v : Uint256} :
    Verity.Stdlib.Math.requireSomeUint o msg s = ContractResult.success v s' ↔ o = some v ∧ s' = s := by
  cases o <;> simp [Verity.Stdlib.Math.requireSomeUint, Verity.require, Verity.bind, Bind.bind,
    Pure.pure, Verity.pure, eq_comm]

theorem requireSomeInt_success {o : Option Verity.Core.Int256} {msg : String}
    {s s' : ContractState} {v : Verity.Core.Int256} :
    Verity.Stdlib.Math.requireSomeInt o msg s = ContractResult.success v s' ↔ o = some v ∧ s' = s := by
  cases o <;> simp [Verity.Stdlib.Math.requireSomeInt, Verity.require, Verity.bind, Bind.bind,
    Pure.pure, Verity.pure, eq_comm]

theorem addU_success {a b v : Uint256} {s s' : ContractState} :
    (Verity.Stdlib.Math.addPanic a b : Contract Uint256) s = ContractResult.success v s' ↔
      Verity.Stdlib.Math.safeAdd a b = some v ∧ s' = s :=
  requireSomeUint_success

theorem subU_success {a b v : Uint256} {s s' : ContractState} :
    (Verity.Stdlib.Math.subPanic a b : Contract Uint256) s = ContractResult.success v s' ↔
      Verity.Stdlib.Math.safeSub a b = some v ∧ s' = s :=
  requireSomeUint_success

theorem mulU_success {a b v : Uint256} {s s' : ContractState} :
    (Verity.Stdlib.Math.mulPanic a b : Contract Uint256) s = ContractResult.success v s' ↔
      Verity.Stdlib.Math.safeMul a b = some v ∧ s' = s :=
  requireSomeUint_success

theorem divU_success {a b v : Uint256} {s s' : ContractState} :
    (Verity.Stdlib.Math.divPanic a b : Contract Uint256) s = ContractResult.success v s' ↔
      Verity.Stdlib.Math.safeDiv a b = some v ∧ s' = s :=
  requireSomeUint_success

theorem addI_success {a b v : Verity.Core.Int256} {s s' : ContractState} :
    (Verity.Stdlib.Math.addPanic a b : Contract Verity.Core.Int256) s = ContractResult.success v s' ↔
      Verity.Core.Int256.safeAdd a b = some v ∧ s' = s :=
  requireSomeInt_success

theorem subI_success {a b v : Verity.Core.Int256} {s s' : ContractState} :
    (Verity.Stdlib.Math.subPanic a b : Contract Verity.Core.Int256) s = ContractResult.success v s' ↔
      Verity.Core.Int256.safeSub a b = some v ∧ s' = s :=
  requireSomeInt_success

theorem mulI_success {a b v : Verity.Core.Int256} {s s' : ContractState} :
    (Verity.Stdlib.Math.mulPanic a b : Contract Verity.Core.Int256) s = ContractResult.success v s' ↔
      Verity.Core.Int256.safeMul a b = some v ∧ s' = s :=
  requireSomeInt_success

theorem negI_success {a v : Verity.Core.Int256} {s s' : ContractState} :
    Verity.Stdlib.Math.negPanic a s = ContractResult.success v s' ↔
      Verity.Core.Int256.safeNeg a = some v ∧ s' = s :=
  requireSomeInt_success

theorem divI_success {a b v : Verity.Core.Int256} {s s' : ContractState} :
    (Verity.Stdlib.Math.divPanic a b : Contract Verity.Core.Int256) s = ContractResult.success v s' →
      (b : Int) ≠ 0 ∧ ¬ ((a : Int) = Verity.Core.Int256.minValue ∧ (b : Int) = -1) ∧ v = a / b ∧ s' = s := by
  show (do
    if (b : Int) = 0 then
      Verity.require false "Panic(0x12): division by zero"
      return (0 : Verity.Core.Int256)
    else if (a : Int) = Verity.Core.Int256.minValue && (b : Int) = -1 then
      Verity.require false "Panic(0x11): arithmetic overflow"
      return 0
    else
      return (a / b) : Contract Verity.Core.Int256) s = _ → _
  by_cases h0 : (b : Int) = 0
  · simp [h0, Verity.require, Verity.bind, Bind.bind, Pure.pure, Verity.pure]
  · by_cases h1 : (a : Int) = Verity.Core.Int256.minValue ∧ (b : Int) = -1
    · simp [h0, h1, Verity.require, Verity.bind, Bind.bind, Pure.pure, Verity.pure]
    · intro h
      simp [h0, h1, Verity.pure, Pure.pure] at h
      exact ⟨h0, h1, h.1.symm, h.2.symm⟩

theorem safeAddU_some {a b v : Uint256} (h : Verity.Stdlib.Math.safeAdd a b = some v) :
    v.val = a.val + b.val ∧ a.val + b.val ≤ Verity.Core.MAX_UINT256 := by
  unfold Verity.Stdlib.Math.safeAdd at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    have hmax : Verity.Core.Uint256.modulus = Verity.Core.MAX_UINT256 + 1 :=
      Verity.Core.Uint256.max_uint256_succ_eq_modulus.symm
    have hmm : Verity.Stdlib.Math.MAX_UINT256 = Verity.Core.MAX_UINT256 := rfl
    exact ⟨Verity.Core.Uint256.add_eq_of_lt (by omega), by omega⟩

theorem safeSubU_some {a b v : Uint256} (h : Verity.Stdlib.Math.safeSub a b = some v) :
    b.val ≤ a.val ∧ v.val = a.val - b.val := by
  unfold Verity.Stdlib.Math.safeSub at h
  split at h
  · cases h
  · cases h
    exact ⟨by omega, Verity.Core.Uint256.sub_eq_of_le (by omega)⟩

theorem safeMulU_some {a b v : Uint256} (h : Verity.Stdlib.Math.safeMul a b = some v) :
    v.val = a.val * b.val ∧ a.val * b.val ≤ Verity.Core.MAX_UINT256 := by
  unfold Verity.Stdlib.Math.safeMul at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    rename_i hle
    have hmax : Verity.Core.Uint256.modulus = Verity.Core.MAX_UINT256 + 1 :=
      Verity.Core.Uint256.max_uint256_succ_eq_modulus.symm
    have hmm : Verity.Stdlib.Math.MAX_UINT256 = Verity.Core.MAX_UINT256 := rfl
    exact ⟨Verity.Core.Uint256.mul_eq_of_lt (by omega), by omega⟩

theorem div_val (x y : Uint256) (hy : y.val ≠ 0) : (x / y).val = x.val / y.val := by
  have e : x / y = Verity.Core.Uint256.div x y := rfl
  rw [e]
  unfold Verity.Core.Uint256.div
  rw [if_neg hy, Verity.Core.Uint256.val_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)

theorem safeDivU_some {a b v : Uint256} (h : Verity.Stdlib.Math.safeDiv a b = some v) :
    b.val ≠ 0 ∧ v.val = a.val / b.val := by
  unfold Verity.Stdlib.Math.safeDiv at h
  split at h
  · cases h
  · cases h
    rename_i hb
    exact ⟨hb, div_val a b hb⟩

theorem safeAdd_some {a b v : Verity.Core.Int256} (h : Verity.Core.Int256.safeAdd a b = some v) :
    (v : Int) = (a : Int) + (b : Int) := by
  unfold Verity.Core.Int256.safeAdd at h
  dsimp only at h
  split at h
  · cases h
    exact Verity.Proofs.Stdlib.Int256.toInt_add_of_inRange a b (by assumption)
  · cases h

theorem safeSub_some {a b v : Verity.Core.Int256} (h : Verity.Core.Int256.safeSub a b = some v) :
    (v : Int) = (a : Int) - (b : Int) := by
  unfold Verity.Core.Int256.safeSub at h
  dsimp only at h
  split at h
  · cases h
    exact Verity.Proofs.Stdlib.Int256.toInt_sub_of_inRange a b (by assumption)
  · cases h

theorem safeMul_some {a b v : Verity.Core.Int256} (h : Verity.Core.Int256.safeMul a b = some v) :
    (v : Int) = (a : Int) * (b : Int) := by
  unfold Verity.Core.Int256.safeMul at h
  dsimp only at h
  split at h
  · cases h
    exact Verity.Proofs.Stdlib.Int256.toInt_mul_of_inRange a b (by assumption)
  · cases h

theorem safeNeg_some {a v : Verity.Core.Int256} (h : Verity.Core.Int256.safeNeg a = some v) :
    (v : Int) = -(a : Int) := by
  unfold Verity.Core.Int256.safeNeg at h
  split at h
  · cases h
  · cases h
    exact Verity.Proofs.Stdlib.Int256.toInt_neg_of_not_min a (by assumption)

theorem toInt_toInt256_of_lt (x : Uint256) (hx : x.val < 2 ^ 255) :
    ((Verity.toInt256 x : Verity.Core.Int256) : Int) = (x.val : Int) := by
  show Verity.Core.Int256.toInt (Verity.Core.Int256.ofUint256 x) = _
  exact Verity.Core.Int256.toInt_of_lt_signBit (value := Verity.Core.Int256.ofUint256 x) hx

/-- A nonnegative `int256` is its word. -/
theorem word_val_of_toInt_nonneg (v : Verity.Core.Int256) (h : 0 ≤ (v : Int)) :
    ((v.word.val : Nat) : Int) = (v : Int) := by
  unfold Verity.Core.Int256.toInt at h ⊢
  have hm : v.word.val < Verity.Core.Int256.modulus := v.word.isLt
  dsimp only at h ⊢
  by_cases hs : v.word.val < Verity.Core.Int256.signBit
  · simp [hs]
  · simp [hs] at h
    omega

/-- `toUint256` of a nonnegative `int256` has the same value. -/
theorem toUint256_val_of_nonneg (v : Verity.Core.Int256) (h : 0 ≤ (v : Int)) :
    ((Verity.toUint256 v : Uint256).val : Int) = (v : Int) :=
  word_val_of_toInt_nonneg v h

/-! ## 4. Frames -/

/-- `t` equals `s` except for the call journal and the returndata buffer. -/
def Frame (s t : ContractState) : Prop :=
  ∃ c r, t = withCallsRd s c r

theorem frame_refl (s : ContractState) : Frame s s := ⟨s.calls, s.returndata, rfl⟩

theorem frame_trans {a b c : ContractState} (h1 : Frame a b) (h2 : Frame b c) : Frame a c := by
  obtain ⟨c1, r1, rfl⟩ := h1
  obtain ⟨c2, r2, rfl⟩ := h2
  exact ⟨c2, r2, rfl⟩

theorem frame_readSlot {a b : ContractState} (h : Frame a b) (n : Nat) :
    b.readSlot n = a.readSlot n := by
  obtain ⟨c, r, rfl⟩ := h
  rfl

theorem frame_readAddrSlot {a b : ContractState} (h : Frame a b) (n : Nat) :
    b.readAddrSlot n = a.readAddrSlot n := by
  obtain ⟨c, r, rfl⟩ := h
  rfl

theorem frame_storageWords {a b : ContractState} (h : Frame a b) : b.storageWords = a.storageWords := by
  obtain ⟨c, r, rfl⟩ := h
  rfl

/-- A static typed external call (answered by ANY adversary / link table)
changes only the call journal and the returndata buffer. -/
theorem staticCall_frame {α : Type} [Contracts.ExternalResult α] (name : String) (target : Address)
    (args : List Uint256)
    (adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel) (arity sid : Nat)
    (s s1 : ContractState) (v : α)
    (h : Contracts.externalStaticCallContractWordsTo name target args adv arity sid s =
      ContractResult.success v s1) : Frame s s1 := by
  unfold Contracts.externalStaticCallContractWordsTo at h
  simp only [Contract.run, Contracts.commonExternalCall_apply] at h
  split at h
  · rename_i rd post heq
    split at h
    · cases h
      simp only [ContractResult.success.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      rw [Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled_staticcall_world _ _ _ rfl]
      exact ⟨_, _, rfl⟩
    · cases h
  · cases h
  · cases h
  · cases h

/-- Agreement on every scalar storage word of the executing contract. -/
abbrev SlotAgree (s t : ContractState) : Prop := ∀ n, t.readSlot n = s.readSlot n

theorem slotAgree_refl (s : ContractState) : SlotAgree s s := fun _ => rfl

theorem slotAgree_trans {a b c : ContractState} (h1 : SlotAgree a b) (h2 : SlotAgree b c) :
    SlotAgree a c := fun n => (h2 n).trans (h1 n)

theorem frame_slotAgree {a b : ContractState} (h : Frame a b) : SlotAgree a b :=
  fun n => frame_readSlot h n

theorem readAddrSlot_writeSlot (s : ContractState) (n m : Nat) (v : Uint256) :
    (s.writeSlot n v).readAddrSlot m = s.readAddrSlot m := by
  simp [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot]


/-- Value of a successful static typed call whose adversary answers the site
with `.success words`: the first `arity` words, decoded by the call site's
`ExternalResult` instance (possibly a structure literal in generated code). -/
theorem staticCall_value {α : Type} {inst : Contracts.ExternalResult α} (name : String)
    (target : Address) (args : List Uint256)
    (adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel) (arity sid : Nat)
    (s t : ContractState) (v : α) (words : List Nat)
    (hres : adv.result (Contracts.linkedCallSite name args arity .staticcall target.toNat 0 [] sid) s =
      .success words)
    (h : @Contracts.externalStaticCallContractWordsTo α inst name target args adv arity sid s =
      ContractResult.success v t) :
    v = inst.fromWords ((words.take arity).map Verity.Core.Uint256.ofNat) := by
  unfold Contracts.externalStaticCallContractWordsTo at h
  simp only [Contract.run, Contracts.commonExternalCall_apply, hres] at h
  split at h
  · simp only [ContractResult.success.injEq] at h
    exact h.1.symm
  · cases h

/-- A view hop running `getStorage fld` at a distinct target reads the
target's parked word. -/
theorem hopCallView_getStorage (target : Address) (fld : StorageSlot Uint256) (s : ContractState)
    (hne : s.thisAddress ≠ target) :
    Contract.hopCallView target (getStorage fld) s =
      ContractResult.success (s.storageWords (.contractSlot target.toNat fld.slot))
        (let e := s.enterHop s.thisAddress target
         { s with returndata := e.returndata, calls := e.calls, events := e.events }) := by
  rw [Contract.hopCallView_of_ne target _ s hne]
  rfl

/-! ## 5. Hop worlds -/

/-- Parked (namespaced) keys of contracts OUTSIDE `A`: the keys a body running
with hop targets in `A` must not change. Plain keys (`.slot`, `.addr`,
`.map`, ...) are the running contract's own world and are not constrained. -/
def Fixed (A : Nat → Prop) : StorageKey → Prop
  | .contractSlot c _ => ¬ A c
  | .scoped c _ => ¬ A c
  | _ => False

/-- `t` agrees with `s` on every parked key of every contract id outside `A`. -/
def KeyAgree (A : Nat → Prop) (s t : ContractState) : Prop :=
  ∀ k, Fixed A k → t.storageWords k = s.storageWords k

theorem keyAgree_refl (A : Nat → Prop) (s : ContractState) : KeyAgree A s s := fun _ _ => rfl

theorem keyAgree_trans {A : Nat → Prop} {a b c : ContractState} (h1 : KeyAgree A a b)
    (h2 : KeyAgree A b c) : KeyAgree A a c := fun k hk => (h2 k hk).trans (h1 k hk)

theorem keyAgree_mono {A B : Nat → Prop} (hAB : ∀ c, A c → B c) {s t : ContractState}
    (h : KeyAgree A s t) : KeyAgree B s t := by
  intro k hk
  apply h k
  cases k <;> simp only [Fixed] at hk ⊢ <;> first | exact hk | exact fun ha => hk (hAB _ ha)

theorem keyAgree_of_storageWords {A : Nat → Prop} {s t : ContractState}
    (h : t.storageWords = s.storageWords) : KeyAgree A s t := fun k _ => by rw [h]

theorem keyAgree_of_frame {A : Nat → Prop} {s t : ContractState} (h : Frame s t) :
    KeyAgree A s t := keyAgree_of_storageWords (frame_storageWords h)

theorem keyAgree_writeSlot (A : Nat → Prop) (s : ContractState) (n : Nat) (v : Uint256) :
    KeyAgree A s (s.writeSlot n v) := by
  intro k hk
  cases k <;> simp only [Fixed] at hk <;> simp [ContractState.writeSlot]

theorem keyAgree_writeAddrSlot (A : Nat → Prop) (s : ContractState) (n : Nat) (v : Address) :
    KeyAgree A s (s.writeAddrSlot n v) := by
  intro k hk
  cases k <;> simp only [Fixed] at hk <;> simp [ContractState.writeAddrSlot]

theorem keyAgree_writeMap (A : Nat → Prop) (s : ContractState) (n : Nat) (a : Address) (v : Uint256) :
    KeyAgree A s (s.writeMap n a v) := by
  intro k hk
  cases k <;> simp only [Fixed] at hk <;> simp [ContractState.writeMap]

theorem keyAgree_writeMapUint (A : Nat → Prop) (s : ContractState) (n : Nat) (a v : Uint256) :
    KeyAgree A s (s.writeMapUint n a v) := by
  intro k hk
  cases k <;> simp only [Fixed] at hk <;> simp [ContractState.writeMapUint]

theorem keyAgree_setMapping {A : Nat → Prop} {f : StorageSlot (Address → Uint256)} {k : Address}
    {v : Uint256} {s st : ContractState} {u : Unit}
    (h : setMapping f k v s = ContractResult.success u st) : KeyAgree A s st := by
  simp only [setMapping, ContractResult.success.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact keyAgree_writeMap A s _ _ _

/-- Entering a hop from `this` into `callee` parks `this`'s plain world:
parked keys of other contracts are untouched. -/
theorem enterHop_fixed (A : Nat → Prop) (s : ContractState) (this callee : Address)
    (hthis : A this.toNat) : KeyAgree A s (s.enterHop this callee) := by
  intro k hk
  rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;> simp only [Fixed] at hk
  · have hc : c ≠ this.toNat := by intro e; exact hk (e ▸ hthis)
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    intro e; exact absurd e hc
  · have hc : c ≠ this.toNat := by intro e; exact hk (e ▸ hthis)
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    intro e; exact absurd e hc

theorem exitHop_fixed (A : Nat → Prop) (snap t : ContractState) (this callee : Address)
    (hcallee : A callee.toNat) : KeyAgree A t (snap.exitHop t this callee) := by
  intro k hk
  rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;> simp only [Fixed] at hk
  · have hc : c ≠ callee.toNat := by intro e; exact hk (e ▸ hcallee)
    simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    intro e; exact absurd e hc
  · have hc : c ≠ callee.toNat := by intro e; exact hk (e ▸ hcallee)
    simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    intro e; exact absurd e hc

/-- A mutable hop inside a body whose parked-world budget `A` contains both the
running contract and the callee preserves `KeyAgree A`. -/
theorem hopCall_keyAgree {α : Type} {A : Nat → Prop} {callee : Address} {body : Contract α}
    {s r t : ContractState} {v : α} (hne : s.thisAddress ≠ callee)
    (hthis : A s.thisAddress.toNat) (hcallee : A callee.toNat)
    (hb : body (s.enterHop s.thisAddress callee) = ContractResult.success v t)
    (hbody : KeyAgree A (s.enterHop s.thisAddress callee) t)
    (hr : r = s.exitHop t s.thisAddress callee) : KeyAgree A s r := by
  subst hr
  exact keyAgree_trans (keyAgree_trans (enterHop_fixed A s _ _ hthis) hbody)
    (exitHop_fixed A s t _ _ hcallee)

/-- Plain (unparked) keys: the running contract's own world. -/
def Plain : StorageKey → Prop
  | .slot _ => True
  | .contractSlot _ _ => False
  | .scoped _ _ => False
  | k => k.isPlainNonSlot = true

/-- A successful mutable hop from `this` whose callee body leaves the parked
world of `this` alone (`KeyAgree A` with `this ∉ A`) restores every plain key
of the caller exactly: scalar slots, address slots and mappings. -/
theorem hopCall_plain {A : Nat → Prop} {callee : Address}
    {s t : ContractState}
    (hnA : ¬ A s.thisAddress.toNat)
    (hbody : KeyAgree A (s.enterHop s.thisAddress callee) t) :
    ∀ k, Plain k → (s.exitHop t s.thisAddress callee).storageWords k = s.storageWords k := by
  intro k hk
  rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;> simp only [Plain] at hk
  · have h1 := hbody (.contractSlot s.thisAddress.toNat n) hnA
    show t.storageWords (.contractSlot s.thisAddress.toNat n) = _
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
  · have h1 := hbody (.scoped s.thisAddress.toNat (.transient n)) hnA
    simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]
  · have h1 := hbody (.scoped s.thisAddress.toNat (.addr n)) hnA
    simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]
  · have h1 := hbody (.scoped s.thisAddress.toNat (.map n a)) hnA
    simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]
  · have h1 := hbody (.scoped s.thisAddress.toNat (.mapUint n a)) hnA
    simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]
  · have h1 := hbody (.scoped s.thisAddress.toNat (.map2 n a b)) hnA
    simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]
  · have h1 := hbody (.scoped s.thisAddress.toNat (.mapChain n ks o)) hnA
    simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]
  · have h1 := hbody (.scoped s.thisAddress.toNat (.transientMapChain n ks)) hnA
    simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]

theorem exitHop_thisAddress (snap t : ContractState) (this callee : Address) :
    (snap.exitHop t this callee).thisAddress = snap.thisAddress := rfl

theorem exitHop_sender (snap t : ContractState) (this callee : Address) :
    (snap.exitHop t this callee).sender = snap.sender := rfl

/-- `hopCall_plain` read at a scalar slot. -/
theorem hopCall_readSlot {A : Nat → Prop} {callee : Address}
    {s t : ContractState} (hnA : ¬ A s.thisAddress.toNat)
    (hbody : KeyAgree A (s.enterHop s.thisAddress callee) t) (n : Nat) :
    (s.exitHop t s.thisAddress callee).readSlot n = s.readSlot n :=
  hopCall_plain hnA hbody (.slot n) trivial

theorem hopCall_readAddrSlot {A : Nat → Prop} {callee : Address}
    {s t : ContractState} (hnA : ¬ A s.thisAddress.toNat)
    (hbody : KeyAgree A (s.enterHop s.thisAddress callee) t) (n : Nat) :
    (s.exitHop t s.thisAddress callee).readAddrSlot n = s.readAddrSlot n := by
  show wordToAddress _ = wordToAddress _
  rw [hopCall_plain hnA hbody (.addr n) rfl]


/-- `KeyAgree` from agreement on parked keys (the usual closing step once
all plain writes are unfolded: `apply keyAgree_of_parked <;> intros <;> simp`). -/
theorem keyAgree_of_parked {A : Nat → Prop} {s t : ContractState}
    (h : ∀ c n, t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n))
    (h2 : ∀ c k, t.storageWords (.scoped c k) = s.storageWords (.scoped c k)) : KeyAgree A s t := by
  intro k hk
  rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;> simp only [Fixed] at hk
  · exact h c n
  · exact h2 c k'

/-- General mutable-hop rule (both the distinct-address hop and the
same-address `selfCall` case): if the running contract and the callee are in
the budget `A` and the callee body preserves `KeyAgree A` from every entry
state, so does the hop. -/
theorem hopCall_keyAgree_gen {α : Type} {A : Nat → Prop} {callee : Address} {body : Contract α}
    {s r : ContractState} {v : α}
    (hthis : A s.thisAddress.toNat) (hcallee : A callee.toNat)
    (hbody : ∀ e t (w : α), body e = ContractResult.success w t → KeyAgree A e t)
    (h : Contract.hopCall callee body s = ContractResult.success v r) : KeyAgree A s r := by
  by_cases he : s.thisAddress = callee
  · unfold Contract.hopCall at h
    rw [if_pos he] at h
    obtain ⟨t, ht, rfl⟩ := selfCall_success.mp h
    have := hbody _ _ _ ht
    intro k hk
    exact this k hk
  · obtain ⟨t, ht, rfl⟩ := (hopCall_success he).mp h
    exact hopCall_keyAgree he hthis hcallee ht (hbody _ _ _ ht) rfl

theorem hopCallView_keyAgree {α : Type} {A : Nat → Prop} {callee : Address} {body : Contract α}
    {s r : ContractState} {v : α}
    (h : Contract.hopCallView callee body s = ContractResult.success v r) : KeyAgree A s r :=
  keyAgree_of_storageWords (hopCallView_storage h).1

/-! ## 5b. Hoare-style frame rules

Symbolic execution of a success hypothesis carries the whole remaining
program in every intermediate proof term; for frame facts ("this body leaves
X alone") it is cheaper to prove a Hoare triple by structural rules over the
program syntax. `Hoare F c`: from a state satisfying the invariant `F.I`, a
successful run of `c` ends in a state related by the preorder `F.R` and still
satisfying `F.I`. Reads of address-valued fields and of `this` carry the
fact that the value was read in some `F.I` state (`bindAddr`, `bindThis`),
which is how hop-target side conditions (`target ≠ x`) are discharged. -/

/-- The view-hop return state. -/
def viewRet (s t : ContractState) : ContractState :=
  { s with returndata := t.returndata, calls := t.calls, events := t.events }

@[simp] theorem viewRet_storageWords (s t : ContractState) : (viewRet s t).storageWords = s.storageWords := rfl
@[simp] theorem viewRet_thisAddress (s t : ContractState) : (viewRet s t).thisAddress = s.thisAddress := rfl
@[simp] theorem viewRet_sender (s t : ContractState) : (viewRet s t).sender = s.sender := rfl
@[simp] theorem viewRet_readSlot (s t : ContractState) n : (viewRet s t).readSlot n = s.readSlot n := rfl
@[simp] theorem viewRet_readAddrSlot (s t : ContractState) n :
    (viewRet s t).readAddrSlot n = s.readAddrSlot n := rfl

/-- A frame: a preorder `R` on states and an invariant `I`. -/
structure Frm where
  R : ContractState → ContractState → Prop
  I : ContractState → Prop
  refl : ∀ s, R s s
  trans : ∀ {a b c}, R a b → R b c → R a c

def Hoare (F : Frm) {α : Type} (c : Contract α) : Prop :=
  ∀ s v t, F.I s → c s = ContractResult.success v t → F.R s t ∧ F.I t

namespace Hoare

variable {F : Frm}

theorem apply' {α : Type} {c : Contract α} {s t : ContractState} {v : α} (hH : Hoare F c)
    (hI : F.I s) (h : c s = ContractResult.success v t) : F.R s t ∧ F.I t := hH s v t hI h

theorem pure' {α : Type} (a : α) : Hoare F (Pure.pure a : Contract α) := by
  intro s v t hI h
  obtain ⟨-, rfl⟩ := pure_success.mp h
  exact ⟨F.refl _, hI⟩

theorem vpure' {α : Type} (a : α) : Hoare F (Verity.pure a : Contract α) := pure' a

theorem bind' {α β : Type} {m : Contract α} {f : α → Contract β}
    (hm : Hoare F m) (hf : ∀ a, Hoare F (f a)) : Hoare F (m >>= f) := by
  intro s v t hI h
  obtain ⟨a, s1, h1, h2⟩ := bindM_success.mp h
  obtain ⟨r1, i1⟩ := hm _ _ _ hI h1
  obtain ⟨r2, i2⟩ := hf a _ _ _ i1 h2
  exact ⟨F.trans r1 r2, i2⟩

theorem ite' {α : Type} {c : Prop} [Decidable c] {a b : Contract α}
    (ha : Hoare F a) (hb : Hoare F b) : Hoare F (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem never {α : Type} {c : Contract α}
    (h : ∀ s v t, c s ≠ ContractResult.success v t) : Hoare F c :=
  fun s v t _ hc => absurd hc (h s v t)

theorem revert' (n : String) (a : List String) : Hoare F (Contracts.revertCustomError n a) :=
  never fun _ _ _ h => revertCustomError_not_success h

/-- A step that returns its pre-state (every pure read). -/
theorem stateless {α : Type} {c : Contract α}
    (h : ∀ s v t, c s = ContractResult.success v t → t = s) : Hoare F c := by
  intro s v t hI hc
  obtain rfl := h _ _ _ hc
  exact ⟨F.refl _, hI⟩

theorem require' (b : Bool) (m : String) : Hoare F (require b m) :=
  stateless fun _ _ _ h => (require_inv h).2
theorem getStorage' (f : StorageSlot Uint256) : Hoare F (getStorage f) :=
  stateless fun _ _ _ h => (getStorage_inv h).2
theorem getStorageAddr' (f : StorageSlot Address) : Hoare F (getStorageAddr f) :=
  stateless fun _ _ _ h => (getStorageAddr_inv h).2
theorem getMapping' (f : StorageSlot (Address → Uint256)) (k : Address) : Hoare F (getMapping f k) :=
  stateless fun _ _ _ h => (getMapping_inv h).2
theorem getMapping2' (f : StorageSlot (Address → Address → Uint256)) (k1 k2 : Address) :
    Hoare F (getMapping2 f k1 k2) :=
  stateless fun _ _ _ h => (getMapping2_inv h).2
theorem getMappingUint' (f : StorageSlot (Uint256 → Uint256)) (k : Uint256) :
    Hoare F (getMappingUint f k) :=
  stateless fun _ _ _ h => (getMappingUint_inv h).2
theorem msgSender' : Hoare F msgSender := stateless fun _ _ _ h => (msgSender_inv h).2
theorem contractAddress' : Hoare F contractAddress :=
  stateless fun _ _ _ h => (contractAddress_inv h).2
theorem blockTimestamp' : Hoare F blockTimestamp :=
  stateless fun _ _ _ h => (blockTimestamp_inv h).2
theorem addU' (a b : Uint256) : Hoare F (Verity.Stdlib.Math.addPanic a b : Contract Uint256) :=
  stateless fun _ _ _ h => (addU_success.mp h).2
theorem subU' (a b : Uint256) : Hoare F (Verity.Stdlib.Math.subPanic a b : Contract Uint256) :=
  stateless fun _ _ _ h => (subU_success.mp h).2
theorem mulU' (a b : Uint256) : Hoare F (Verity.Stdlib.Math.mulPanic a b : Contract Uint256) :=
  stateless fun _ _ _ h => (mulU_success.mp h).2
theorem divU' (a b : Uint256) : Hoare F (Verity.Stdlib.Math.divPanic a b : Contract Uint256) :=
  stateless fun _ _ _ h => (divU_success.mp h).2
theorem addI' (a b : Verity.Core.Int256) :
    Hoare F (Verity.Stdlib.Math.addPanic a b : Contract Verity.Core.Int256) :=
  stateless fun _ _ _ h => (addI_success.mp h).2
theorem subI' (a b : Verity.Core.Int256) :
    Hoare F (Verity.Stdlib.Math.subPanic a b : Contract Verity.Core.Int256) :=
  stateless fun _ _ _ h => (subI_success.mp h).2
theorem negI' (a : Verity.Core.Int256) : Hoare F (Verity.Stdlib.Math.negPanic a) :=
  stateless fun _ _ _ h => (negI_success.mp h).2

/-- Address read whose value matters later (a hop target): the continuation
may assume the value was read in some invariant state. -/
theorem bindAddr {β : Type} (f : StorageSlot Address) {k : Address → Contract β}
    (hk : ∀ a, (∃ s, F.I s ∧ a = s.readAddrSlot f.slot) → Hoare F (k a)) :
    Hoare F (getStorageAddr f >>= k) := by
  intro s v t hI h
  obtain ⟨a, s1, h1, h2⟩ := bindM_success.mp h
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h1
  exact hk _ ⟨_, hI, rfl⟩ _ _ _ hI h2

theorem bindThis {β : Type} {k : Address → Contract β}
    (hk : ∀ a, (∃ s, F.I s ∧ a = s.thisAddress) → Hoare F (k a)) :
    Hoare F (contractAddress >>= k) := by
  intro s v t hI h
  obtain ⟨a, s1, h1, h2⟩ := bindM_success.mp h
  obtain ⟨rfl, rfl⟩ := contractAddress_inv h1
  exact hk _ ⟨_, hI, rfl⟩ _ _ _ hI h2

theorem bindSender {β : Type} {k : Address → Contract β}
    (hk : ∀ a, (∃ s, F.I s ∧ a = s.sender) → Hoare F (k a)) :
    Hoare F (msgSender >>= k) := by
  intro s v t hI h
  obtain ⟨a, s1, h1, h2⟩ := bindM_success.mp h
  obtain ⟨rfl, rfl⟩ := msgSender_inv h1
  exact hk _ ⟨_, hI, rfl⟩ _ _ _ hI h2

theorem setStorage' (f : StorageSlot Uint256) (v : Uint256)
    (h : ∀ s, F.I s → F.R s (s.writeSlot f.slot v) ∧ F.I (s.writeSlot f.slot v)) :
    Hoare F (setStorage f v) := by
  intro s w t hI hc
  obtain rfl := setStorage_inv hc
  exact h s hI

theorem setMapping' (f : StorageSlot (Address → Uint256)) (k : Address) (v : Uint256)
    (h : ∀ s, F.I s → F.R s (mapState s f.slot k v) ∧ F.I (mapState s f.slot k v)) :
    Hoare F (setMapping f k v) := by
  intro s w t hI hc
  obtain rfl := setMapping_inv hc
  exact h s hI

theorem setMapping2' (f : StorageSlot (Address → Address → Uint256)) (k1 k2 : Address) (v : Uint256)
    (h : ∀ s, F.I s → F.R s (s.writeMap2 f.slot k1 k2 v) ∧ F.I (s.writeMap2 f.slot k1 k2 v)) :
    Hoare F (setMapping2 f k1 k2 v) := by
  intro s w t hI hc
  obtain rfl := setMapping2_inv hc
  exact h s hI

theorem setMappingUint' (f : StorageSlot (Uint256 → Uint256)) (k v : Uint256)
    (h : ∀ s, F.I s → F.R s (s.writeMapUint f.slot k v) ∧ F.I (s.writeMapUint f.slot k v)) :
    Hoare F (setMappingUint f k v) := by
  intro s w t hI hc
  obtain rfl := setMappingUint_inv hc
  exact h s hI

theorem emitEvent' (n : String) (args ia : List Uint256)
    (h : ∀ s e, F.I s → F.R s (withEvent s e) ∧ F.I (withEvent s e)) :
    Hoare F (emitEvent n args ia) := by
  intro s w t hI hc
  obtain rfl := emitEvent_inv hc
  exact h s _ hI

theorem static' {α : Type} {inst : Contracts.ExternalResult α} (name : String) (target : Address)
    (args : List Uint256) (adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel)
    (arity sid : Nat)
    (h : ∀ s c r, F.I s → F.R s (withCallsRd s c r) ∧ F.I (withCallsRd s c r)) :
    Hoare F (@Contracts.externalStaticCallContractWordsTo α inst name target args adv arity sid) := by
  intro s w t hI hc
  obtain ⟨c, r, rfl⟩ := @staticCall_frame α inst _ _ _ _ _ _ _ _ _ hc
  exact h s c r hI

theorem mapM_loop_stateless (args : List Contracts.EventArg) (acc : List Uint256)
    (hw : ∀ a ∈ args, ∀ s v t, Contracts.EventArg.toWord a s = ContractResult.success v t → t = s) :
    ∀ s v t, List.mapM.loop Contracts.EventArg.toWord args acc s = ContractResult.success v t → t = s := by
  induction args generalizing acc with
  | nil =>
    intro s v t h
    exact ((pure_success (a := acc.reverse)).mp h).2.symm
  | cons a as ih =>
    intro s v t h
    simp only [List.mapM.loop] at h
    obtain ⟨b, s1, h1, h2⟩ := bindM_success.mp h
    have e1 := hw a (List.mem_cons_self) _ _ _ h1
    subst e1
    exact ih (b :: acc) (fun a' ha' => hw a' (List.mem_cons_of_mem _ ha')) _ _ _ h2

theorem toWord_word_pure (w : Uint256) :
    ∀ s v t, Contracts.EventArg.toWord (.word (Pure.pure w)) s = ContractResult.success v t → t = s := by
  intro s v t h
  exact ((pure_success (a := w)).mp h).2.symm

/-- `emit` with word-pure arguments only appends an event. -/
theorem emit' (n : String) (args : List Contracts.EventArg)
    (hw : ∀ a ∈ args, ∀ s v t, Contracts.EventArg.toWord a s = ContractResult.success v t → t = s)
    (h : ∀ s e, F.I s → F.R s (withEvent s e) ∧ F.I (withEvent s e)) :
    Hoare F (Contracts.emit n args) := by
  intro s w t hI hc
  unfold Contracts.emit at hc
  obtain ⟨ws, s1, h1, h2⟩ := bindM_success.mp hc
  have e1 : s1 = s := mapM_loop_stateless args [] hw _ _ _ h1
  subst e1
  exact emitEvent' n ws [] h s1 w t hI h2


/-- Any step whose successful post-state is a single scalar-slot write. -/
theorem writeSlotAny {α : Type} {c : Contract α}
    (hc : ∀ s v t, c s = ContractResult.success v t → ∃ n w, t = s.writeSlot n w)
    (h : ∀ s n w, F.I s → F.R s (s.writeSlot n w) ∧ F.I (s.writeSlot n w)) : Hoare F c := by
  intro s v t hI hx
  obtain ⟨n, w, rfl⟩ := hc _ _ _ hx
  exact h s n w hI

theorem getMappingN' {β : Type} (f : StorageSlot β) (ks : List Contracts.MappingKeyWord) :
    Hoare F (Contracts.getMappingN f ks) :=
  stateless fun _ _ _ h => by simp only [Contracts.getMappingN, ContractResult.success.injEq] at h; exact h.2.symm

/-- Any step whose successful post-state is a single mapping-chain write. -/
theorem writeMapChainAny {α : Type} {c : Contract α}
    (hc : ∀ s v t, c s = ContractResult.success v t → ∃ n ks o w, t = s.writeMapChain n ks o w)
    (h : ∀ s n ks o w, F.I s → F.R s (s.writeMapChain n ks o w) ∧ F.I (s.writeMapChain n ks o w)) :
    Hoare F c := by
  intro s v t hI hx
  obtain ⟨n, ks, o, w, rfl⟩ := hc _ _ _ hx
  exact h s n ks o w hI

theorem setMappingN' {β : Type} (f : StorageSlot β) (ks : List Contracts.MappingKeyWord) (v : Uint256)
    (h : ∀ s n ks o w, F.I s → F.R s (s.writeMapChain n ks o w) ∧ F.I (s.writeMapChain n ks o w)) :
    Hoare F (Contracts.setMappingN f ks v) :=
  writeMapChainAny (fun _ _ _ hx => by
    simp only [Contracts.setMappingN, ContractResult.success.injEq] at hx
    exact ⟨_, _, _, _, hx.2.symm⟩) h

theorem structMemberAt' {κ β : Type} [Contracts.StorageKey κ] [Contracts.StorageWord β]
    (b o : Nat) (p : Option (Nat × Nat)) (k : κ) :
    Hoare F (Contracts.structMemberAt (α := β) b o p k) :=
  stateless fun _ _ _ h => by
    simp only [Contracts.structMemberAt, ContractResult.success.injEq] at h; exact h.2.symm

theorem setStructMemberAt' {κ β : Type} [Contracts.StorageKey κ] [Contracts.StorageWord β]
    (b o : Nat) (p : Option (Nat × Nat)) (k : κ) (v : β)
    (h : ∀ s n ks o w, F.I s → F.R s (s.writeMapChain n ks o w) ∧ F.I (s.writeMapChain n ks o w)) :
    Hoare F (Contracts.setStructMemberAt b o p k v) :=
  writeMapChainAny (fun _ _ _ hx => by
    simp only [Contracts.setStructMemberAt, ContractResult.success.injEq] at hx
    exact ⟨_, _, _, _, hx.2.symm⟩) h

/-- `tryCall`: the attempt, the success continuation and the handler (which
runs from the pre-state) all satisfy the triple. -/
theorem tryWith' {α : Type} {att : Contract α} {ok : α → Contract Unit}
    {fail : String → Contract Unit}
    (ha : Hoare F att) (hok : ∀ v, Hoare F (ok v)) (hf : ∀ m, Hoare F (fail m)) :
    Hoare F (Contract.tryWith att ok fail) := by
  intro s v t hI h
  rcases tryWith_success.mp h with ⟨w, t1, h1, h2⟩ | ⟨m, t1, -, h2⟩
  · obtain ⟨r1, i1⟩ := ha _ _ _ hI h1
    obtain ⟨r2, i2⟩ := hok w _ _ _ i1 h2
    exact ⟨F.trans r1 r2, i2⟩
  · exact hf m _ _ _ hI h2

theorem hopCallView' {α : Type} (callee : Address) (body : Contract α)
    (h : ∀ s t, F.I s → F.R s (viewRet s t) ∧ F.I (viewRet s t)) :
    Hoare F (Contract.hopCallView callee body) := by
  intro s v r hI hc
  unfold Contract.hopCallView at hc
  split at hc
  · split at hc
    · rename_i t _
      simp only [ContractResult.success.injEq] at hc
      rw [← hc.2]; exact h s t hI
    · cases hc
  · split at hc
    · rename_i t _
      simp only [ContractResult.success.injEq] at hc
      rw [← hc.2]; exact h s t hI
    · cases hc

/-- Same-address CALL: the body runs on the caller's world with context
fields changed; the frame must be insensitive to those fields. -/
theorem selfCall' {α : Type} {body : Contract α} (hb : Hoare F body)
    (hent : ∀ s, F.I s → F.I { s with sender := s.thisAddress, msgValue := 0, returndata := [] } ∧
      F.R s { s with sender := s.thisAddress, msgValue := 0, returndata := [] })
    (hex : ∀ s t : ContractState, F.I s → F.R s t → F.I t →
      F.R s { t with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue } ∧
      F.I { t with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue }) :
    Hoare F (Contract.selfCall body) := by
  intro s v r hI hc
  obtain ⟨t, ht, rfl⟩ := selfCall_success.mp hc
  obtain ⟨i1, r1⟩ := hent s hI
  obtain ⟨r2, i2⟩ := hb _ _ _ i1 ht
  exact hex s t hI (F.trans r1 r2) i2

/-! Join points. `do`-notation compiles branches that rejoin into
`have __do_jp := fun .. => k; if c then (.. __do_jp ..) else (.. __do_jp ..)`.
Inlining (`zeta`) duplicates the continuation into every branch, which is
exponential in the nesting depth. The rules below prove the continuation once
(`hj`) and use it at every call site. -/

theorem jp1 {A β γ : Type} {j : A → Contract β} {c : Contract γ}
    (hj : ∀ a, Hoare F (j a)) (hc : (∀ a, Hoare F (j a)) → Hoare F c) : Hoare F c := hc hj
theorem jp2 {A B β γ : Type} {j : A → B → Contract β} {c : Contract γ}
    (hj : ∀ a b, Hoare F (j a b)) (hc : (∀ a b, Hoare F (j a b)) → Hoare F c) : Hoare F c := hc hj
theorem jp3 {A B C β γ : Type} {j : A → B → C → Contract β} {c : Contract γ}
    (hj : ∀ a b d, Hoare F (j a b d)) (hc : (∀ a b d, Hoare F (j a b d)) → Hoare F c) :
    Hoare F c := hc hj
theorem jp4 {A B C D β γ : Type} {j : A → B → C → D → Contract β} {c : Contract γ}
    (hj : ∀ a b d e, Hoare F (j a b d e)) (hc : (∀ a b d e, Hoare F (j a b d e)) → Hoare F c) :
    Hoare F c := hc hj
theorem jp5 {A B C D E β γ : Type} {j : A → B → C → D → E → Contract β} {c : Contract γ}
    (hj : ∀ a b d e f, Hoare F (j a b d e f))
    (hc : (∀ a b d e f, Hoare F (j a b d e f)) → Hoare F c) : Hoare F c := hc hj

end Hoare

set_option hygiene false in
/-- One structural Hoare step (see `Hoare`). Side conditions of writes, events
and static calls are left as goals `∀ s .., F.I s → ..`; hops are left as
leaves `Hoare F (Contract.hopCall ..)`. Address / `this` / sender reads
introduce a hypothesis `ha : ∃ s, F.I s ∧ a = ..`. -/
macro "hoare_step" : tactic => `(tactic| first
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.pure' _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.revert' _ _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.require' _ _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.getStorage' _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.getStorageAddr' _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.getMapping' _ _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.getMapping2' _ _ _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.getMappingUint' _ _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.msgSender'
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.contractAddress'
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.blockTimestamp'
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.addU' _ _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.subU' _ _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.mulU' _ _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.divU' _ _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.addI' _ _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.subI' _ _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.negI' _
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.bindAddr _ (fun a ha => ?_)
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.bindThis (fun a ha => ?_)
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.bindSender (fun a ha => ?_)
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.bind' ?_ (fun _ => ?_)
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.ite' ?_ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.setStorage' _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.setMapping' _ _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.setMapping2' _ _ _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.setMappingUint' _ _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.emitEvent' _ _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.emit' _ _ ?_ ?_
  | exact fun _ h => absurd h List.not_mem_nil
  | refine List.forall_mem_cons.mpr ⟨ParetoCreditVault.Audit.Common.Exec.Hoare.toWord_word_pure _, ?_⟩
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.getMappingN' _ _
  | exact ParetoCreditVault.Audit.Common.Exec.Hoare.structMemberAt' _ _ _ _
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.setMappingN' _ _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.setStructMemberAt' _ _ _ _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.hopCallView' _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.static' _ _ _ _ _ _ ?_)

set_option hygiene false in
/-- Handle one top-level join point of a `Hoare` goal: lift it to a local
definition `jp`, prove its body once (first goal, `jp` unfolded), and use the
resulting hypothesis at its call sites (second goal, `jp` opaque). -/
macro "hoare_jp" : tactic => `(tactic| (lift_lets; extract_lets jp; first
  | (refine ParetoCreditVault.Audit.Common.Exec.Hoare.jp1 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _; dsimp -zeta only [jp])))
  | (refine ParetoCreditVault.Audit.Common.Exec.Hoare.jp2 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _; dsimp -zeta only [jp])))
  | (refine ParetoCreditVault.Audit.Common.Exec.Hoare.jp3 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _ _; dsimp -zeta only [jp])))
  | (refine ParetoCreditVault.Audit.Common.Exec.Hoare.jp4 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _ _ _; dsimp -zeta only [jp])))
  | (refine ParetoCreditVault.Audit.Common.Exec.Hoare.jp5 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _ _ _ _; dsimp -zeta only [jp])))
  | skip))

/-! ## 6. Tactics

`peel a st ha` splits the leading `bind` of the success hypothesis `h`,
naming the intermediate value `a`, state `st` and step hypothesis `ha`;
`peelu` splits a leading `pure ()` step. Both act on the hypothesis literally
named `h` (hygiene disabled on purpose). -/

set_option hygiene false in
/-- `vprim hs`: invert one primitive step `hs : prim s = .success x st`,
substituting the read value and the successor state. Leaves `hs` alone when
no primitive matches (a call to a helper or a hop, to be handled by hand). -/
macro "vprim! " hs:ident : tactic => `(tactic| first
  | with_reducible (obtain ⟨rfl, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.getStorage_inv $hs; try clear $hs)
  | with_reducible (obtain ⟨rfl, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.getStorageAddr_inv $hs; try clear $hs)
  | with_reducible (obtain ⟨rfl, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.getMapping_inv $hs; try clear $hs)
  | with_reducible (obtain ⟨rfl, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.getMapping2_inv $hs; try clear $hs)
  | with_reducible (obtain ⟨rfl, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.getMappingUint_inv $hs; try clear $hs)
  | with_reducible (obtain ⟨rfl, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.msgSender_inv $hs; try clear $hs)
  | with_reducible (obtain ⟨rfl, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.contractAddress_inv $hs; try clear $hs)
  | with_reducible (obtain ⟨rfl, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.blockTimestamp_inv $hs; try clear $hs)
  | with_reducible (obtain rfl := ParetoCreditVault.Audit.Common.Exec.setStorage_inv $hs; try clear $hs)
  | with_reducible (obtain rfl := ParetoCreditVault.Audit.Common.Exec.setStorageAddr_inv $hs; try clear $hs)
  | with_reducible (obtain rfl := ParetoCreditVault.Audit.Common.Exec.setMapping_inv $hs; try clear $hs)
  | with_reducible (obtain rfl := ParetoCreditVault.Audit.Common.Exec.setMapping2_inv $hs; try clear $hs)
  | with_reducible (obtain rfl := ParetoCreditVault.Audit.Common.Exec.setMappingUint_inv $hs; try clear $hs)
  | with_reducible (obtain rfl := ParetoCreditVault.Audit.Common.Exec.emitEvent_inv $hs; try clear $hs)
  | with_reducible (obtain ⟨_, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.require_inv $hs; try clear $hs)
  | with_reducible (exact absurd $hs ParetoCreditVault.Audit.Common.Exec.revertCustomError_not_success)
  | with_reducible (obtain ⟨_, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.addU_success.mp $hs; try clear $hs)
  | with_reducible (obtain ⟨_, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.subU_success.mp $hs; try clear $hs)
  | with_reducible (obtain ⟨_, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.mulU_success.mp $hs; try clear $hs)
  | with_reducible (obtain ⟨_, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.divU_success.mp $hs; try clear $hs)
  | with_reducible (obtain ⟨_, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.addI_success.mp $hs; try clear $hs)
  | with_reducible (obtain ⟨_, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.subI_success.mp $hs; try clear $hs)
  | with_reducible (obtain ⟨_, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.negI_success.mp $hs; try clear $hs)
  | with_reducible (have hp := ParetoCreditVault.Audit.Common.Exec.pure_success.mp $hs; clear $hs; obtain ⟨hpv, hps⟩ := hp; (try subst hpv); (try subst hps))
  | with_reducible (obtain ⟨_, _, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.staticCall_frame _ _ _ _ _ _ _ _ _ $hs; try clear $hs)
  )

set_option hygiene false in
/-- `vprim hs`: `vprim!` or nothing. -/
macro "vprim " hs:ident : tactic => `(tactic| first | vprim! $hs | skip)

set_option hygiene false in
macro "peel " a:ident st:ident ha:ident : tactic =>
  `(tactic| (rw [ParetoCreditVault.Audit.Common.Exec.bindM_success] at h; obtain ⟨$a, $st, $ha, h⟩ := h))

set_option hygiene false in
macro "peelu" : tactic =>
  `(tactic| (rw [ParetoCreditVault.Audit.Common.Exec.bindM_success] at h; obtain ⟨_, _, hu, h⟩ := h; rw [ParetoCreditVault.Audit.Common.Exec.pure_success] at hu; obtain ⟨-, rfl⟩ := hu))

set_option hygiene false in
/-- `vstep`: split the leading `bind` of `h` and invert the step with
`vprim`; the unresolved step hypothesis (if any) is left as `hs`. -/
macro "vstep" : tactic =>
  `(tactic| (rw [ParetoCreditVault.Audit.Common.Exec.bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h; vprim hs))

set_option hygiene false in
/-- `vfinish`: close a trailing `pure` step. -/
macro "vfinish" : tactic =>
  `(tactic| (obtain ⟨rfl, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.pure_success.mp h))

set_option hygiene false in
/-- `vrun`: symbolically execute the success hypothesis `h` as far as the
primitives go: split binds (`vstep`), case-split `if`s, discard reverting
branches. Helper calls and hops are left as hypotheses `hs`. -/
macro "vrun" : tactic =>
  `(tactic| repeat' (first
    | with_reducible (exact absurd h ParetoCreditVault.Audit.Common.Exec.revertCustomError_not_success)
    | with_reducible (exact absurd hs ParetoCreditVault.Audit.Common.Exec.revertCustomError_not_success)
    | (exfalso; contradiction)
    | (split at hs; vprim hs)
    | vstep
    | (split at h)
    | (vprim! h)))

set_option hygiene false in
/-- `ka_close`: close a goal `KeyAgree A s t` once `t` is an explicit chain of
plain writes over `s`, possibly through hop facts `KeyAgree A a b` in the
context. -/
macro "ka_close" : tactic =>
  `(tactic| first | exact ParetoCreditVault.Audit.Common.Exec.keyAgree_refl _ _ | (intro k hk; (try simp only [ParetoCreditVault.Audit.Common.Exec.KeyAgree] at *); rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;>
    simp only [ParetoCreditVault.Audit.Common.Exec.Fixed] at hk <;>
    simp [ContractState.writeSlot, ContractState.writeMap, ContractState.writeMap2,
      ContractState.writeMapUint, ContractState.writeAddrSlot, ContractState.writeMapChain,
      ContractState.withStorageWords, ParetoCreditVault.Audit.Common.Exec.Fixed, *]))

section Meta
open Lean Meta Elab Tactic

/-- Unfold the let-bound local function at the head of the left-hand side of
hypothesis `h` (`h : jp a₁ … aₙ s = r` with `jp := v` a local definition):
replace it by `v a₁ … aₙ s`, beta-reduced. Other let-bound locals are kept. -/
elab "unfold_head_let " h:ident : tactic => withMainContext do
  let fvarId ← getFVarId h
  let ty ← instantiateMVars (← fvarId.getType)
  let some (_, lhs, rhs) := ty.eq? | throwError "unfold_head_let: not an equation"
  let fn := lhs.getAppFn
  unless fn.isFVar do throwError "unfold_head_let: head is not a local"
  let some v ← fn.fvarId!.getValue? | throwError "unfold_head_let: head has no value"
  let lhs' := (mkAppN v lhs.getAppArgs).headBeta
  let ty' ← mkEq lhs' rhs
  let mvarId ← (← getMainGoal).changeLocalDecl fvarId ty' (checkDefEq := false)
  replaceMainGoal [mvarId]

end Meta

end ParetoCreditVault.Audit.Common.Exec
