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
  cases h : att s with
  | success v t => simp
  | revert msg t => simp

/-- A same-address CALL (`this.f(..)`): the body runs in the same storage
world with `sender := this`; success restores the caller's context fields. -/
theorem selfCall_success {α : Type} {body : Contract α} {s s' : ContractState} {v : α} :
    Contract.selfCall body s = ContractResult.success v s' ↔
      ∃ t, body { s with sender := s.thisAddress, msgValue := 0, returndata := [] } =
          ContractResult.success v t ∧
        s' = { t with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue } := by
  unfold Contract.selfCall
  dsimp only
  cases h : body { s with sender := s.thisAddress, msgValue := 0, returndata := [] } with
  | success a t =>
    simp only [ContractResult.success.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨t, rfl, rfl⟩
    · rintro ⟨t', ht, rfl⟩; cases ht; exact ⟨rfl, rfl⟩
  | revert m t => simp

theorem hopCall_success {α : Type} {callee : Address} {body : Contract α}
    {s s' : ContractState} {v : α} (hne : s.thisAddress ≠ callee) :
    Contract.hopCall callee body s = ContractResult.success v s' ↔
      ∃ t, body (s.enterHop s.thisAddress callee) = ContractResult.success v t ∧
        s' = s.exitHop t s.thisAddress callee := by
  rw [Contract.hopCall_of_ne callee body s hne]
  cases h : body (s.enterHop s.thisAddress callee) with
  | success a t =>
    simp only [ContractResult.success.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨t, rfl, rfl⟩
    · rintro ⟨t', ht, rfl⟩; cases ht; exact ⟨rfl, rfl⟩
  | revert m t => simp

theorem hopCallView_success {α : Type} {callee : Address} {body : Contract α}
    {s s' : ContractState} {v : α} (hne : s.thisAddress ≠ callee) :
    Contract.hopCallView callee body s = ContractResult.success v s' ↔
      ∃ t, body (s.enterHop s.thisAddress callee) = ContractResult.success v t ∧
        s' = { s with returndata := t.returndata, calls := t.calls, events := t.events } := by
  rw [Contract.hopCallView_of_ne callee body s hne]
  cases h : body (s.enterHop s.thisAddress callee) with
  | success a t =>
    simp only [ContractResult.success.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨t, rfl, rfl⟩
    · rintro ⟨t', ht, rfl⟩; cases ht; exact ⟨rfl, rfl⟩
  | revert m t => simp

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
    st = { s with events := s.events ++ [{ name := name, args := args, indexedArgs := ia }] } := by
  simp only [emitEvent, ContractResult.success.injEq] at h
  exact h.2.symm

/-- An `emit` only appends to the event log (every event argument of the
generated model is a pure word). -/
theorem emit_storage {name : String} {args : List Contracts.EventArg} {s st : ContractState}
    {u : Unit} (h : Contracts.emit name args s = ContractResult.success u st)
    (hw : ∀ a ∈ args, ∀ s0 s1 (w : Uint256),
      Contracts.EventArg.toWord a s0 = ContractResult.success w s1 → s1 = s0) :
    st.storageWords = s.storageWords ∧ st.thisAddress = s.thisAddress ∧ st.sender = s.sender := by
  unfold Contracts.emit at h
  rw [bindM_success] at h
  obtain ⟨ws, s1, h1, h2⟩ := h
  have e1 : s1 = s := by
    clear h2
    induction args generalizing s s1 ws with
    | nil =>
      simp [List.mapM, List.mapM.loop, Pure.pure, Verity.pure] at h1
      exact h1.2.symm
    | cons a as ih =>
      rw [List.mapM_cons] at h1
      rw [bindM_success] at h1
      obtain ⟨w, sa, ha, h1⟩ := h1
      rw [bindM_success] at h1
      obtain ⟨ws', sb, hb, h1⟩ := h1
      rw [pure_success] at h1
      have e := hw a (List.mem_cons_self) _ _ _ ha
      subst e
      have := ih (fun a' ha' => hw a' (List.mem_cons_of_mem _ ha')) hb
      rw [← h1.2, this]
  subst e1
  have := emitEvent_inv h2
  subst this
  exact ⟨rfl, rfl, rfl⟩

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
  ∃ c r, t = { s with calls := c, returndata := r }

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
  cases k with
  | contractSlot c n =>
    simp only [Fixed] at hk
    have : (c == this.toNat) = false := by
      simp only [beq_eq_false_iff_ne]; intro e; exact hk (e ▸ hthis)
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords, this]
  | scoped c k' =>
    simp only [Fixed] at hk
    have : (c == this.toNat) = false := by
      simp only [beq_eq_false_iff_ne]; intro e; exact hk (e ▸ hthis)
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords, this]
  | _ => simp only [Fixed] at hk

theorem exitHop_fixed (A : Nat → Prop) (snap t : ContractState) (this callee : Address)
    (hcallee : A callee.toNat) : KeyAgree A t (snap.exitHop t this callee) := by
  intro k hk
  cases k with
  | contractSlot c n =>
    simp only [Fixed] at hk
    have : (c == callee.toNat) = false := by
      simp only [beq_eq_false_iff_ne]; intro e; exact hk (e ▸ hcallee)
    simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords, this]
  | scoped c k' =>
    simp only [Fixed] at hk
    have : (c == callee.toNat) = false := by
      simp only [beq_eq_false_iff_ne]; intro e; exact hk (e ▸ hcallee)
    simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords, this]
  | _ => simp only [Fixed] at hk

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
theorem hopCall_plain {α : Type} {A : Nat → Prop} {callee : Address} {body : Contract α}
    {s t : ContractState} {v : α}
    (hnA : ¬ A s.thisAddress.toNat)
    (hbody : KeyAgree A (s.enterHop s.thisAddress callee) t) :
    ∀ k, Plain k → (s.exitHop t s.thisAddress callee).storageWords k = s.storageWords k := by
  intro k hk
  cases k with
  | slot n =>
    have h1 := hbody (.contractSlot s.thisAddress.toNat n) hnA
    show t.storageWords (.contractSlot s.thisAddress.toNat n) = _
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
  | contractSlot _ _ => simp only [Plain] at hk
  | scoped _ _ => simp only [Plain] at hk
  | transient n =>
    have h1 := hbody (.scoped s.thisAddress.toNat (.transient n)) hnA
    show (if _ then _ else _) = _
    simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]
  | addr n =>
    have h1 := hbody (.scoped s.thisAddress.toNat (.addr n)) hnA
    simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]
  | map n a =>
    have h1 := hbody (.scoped s.thisAddress.toNat (.map n a)) hnA
    simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]
  | mapUint n a =>
    have h1 := hbody (.scoped s.thisAddress.toNat (.mapUint n a)) hnA
    simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]
  | map2 n a b =>
    have h1 := hbody (.scoped s.thisAddress.toNat (.map2 n a b)) hnA
    simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    rw [h1]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]

theorem exitHop_thisAddress (snap t : ContractState) (this callee : Address) :
    (snap.exitHop t this callee).thisAddress = snap.thisAddress := rfl

theorem exitHop_sender (snap t : ContractState) (this callee : Address) :
    (snap.exitHop t this callee).sender = snap.sender := rfl

/-- `hopCall_plain` read at a scalar slot. -/
theorem hopCall_readSlot {α : Type} {A : Nat → Prop} {callee : Address} {body : Contract α}
    {s t : ContractState} {v : α} (hnA : ¬ A s.thisAddress.toNat)
    (hbody : KeyAgree A (s.enterHop s.thisAddress callee) t) (n : Nat) :
    (s.exitHop t s.thisAddress callee).readSlot n = s.readSlot n :=
  hopCall_plain hnA hbody (.slot n) trivial

theorem hopCall_readAddrSlot {α : Type} {A : Nat → Prop} {callee : Address} {body : Contract α}
    {s t : ContractState} {v : α} (hnA : ¬ A s.thisAddress.toNat)
    (hbody : KeyAgree A (s.enterHop s.thisAddress callee) t) (n : Nat) :
    (s.exitHop t s.thisAddress callee).readAddrSlot n = s.readAddrSlot n := by
  show wordToAddress _ = wordToAddress _
  rw [hopCall_plain hnA hbody (.addr n) rfl]

/-! ## 6. Tactics

`peel a st ha` splits the leading `bind` of the success hypothesis `h`,
naming the intermediate value `a`, state `st` and step hypothesis `ha`;
`peelu` splits a leading `pure ()` step. Both act on the hypothesis literally
named `h` (hygiene disabled on purpose). -/

set_option hygiene false in
macro "peel " a:ident st:ident ha:ident : tactic =>
  `(tactic| (rw [ParetoCreditVault.Audit.Common.Exec.bindM_success] at h; obtain ⟨$a, $st, $ha, h⟩ := h))

set_option hygiene false in
macro "peelu" : tactic =>
  `(tactic| (rw [ParetoCreditVault.Audit.Common.Exec.bindM_success] at h;
    obtain ⟨_, _, hu, h⟩ := h; rw [ParetoCreditVault.Audit.Common.Exec.pure_success] at hu;
    obtain ⟨-, rfl⟩ := hu))

end ParetoCreditVault.Audit.Common.Exec
