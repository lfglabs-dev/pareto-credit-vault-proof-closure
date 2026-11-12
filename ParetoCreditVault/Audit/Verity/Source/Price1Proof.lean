import ParetoCreditVault.Audit.Verity.Source.Price1
import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant
import Verity.Proofs.Stdlib.Int256

/-!
PRICE-1, revised statement (client proposal 2026-09-23: "prices only go down
after a registered loss, a default, or management-fee accrual",
`Spec.PricePreservationWithFees`), PROVED on the generated model under named
assumptions (brief `audit/briefs/guarantee-price-1.md`, `audit/assumptions.yaml`
A-P1, A-P2, A-P3).

Saved prices are written only by `IdleCDOCreditVault._updateAccounting`
(L222-249; `_forceUpdateAccounting` calls it with `skipDefaultCheck = 1`), so
the accounting step is the transition the property constrains.

1. `virtualPriceAux_ge_saved` (T1, every state, every tranche): the generated
   `_virtualPriceAux` (L287-337) never returns a price below the saved price
   when the NAV did not fall (`lastNAV ≤ nav`), the NAVs are in int256 range,
   the performance fee is at most `FULL_ALLOC` and the checkpoint is coherent
   (`saved * supply ≤ lastTrancheNAV * ONE_TRANCHE_TOKEN`, `supply` the
   tranche token's own `_totalSupply`, `supplyOf`) on a nonempty tranche
   (`0 < supply`). All branches: zero supply (excluded by nonemptiness),
   `lastNAV = nav = 0`,
   zero delta under ordinary accounting (saved price), performance-fee cut,
   `lastTrancheNAV = 0`, single-tranche gain, AA/BB split of a positive gain
   (`FULL_ALLOC - split` checked by the generated `subPanic`), and the BB-first
   loss branch with a zero gain.
2. `updateAccounting_priceAA_ge` (T1, every state, every call context): a
   successful generated `_updateAccounting` either keeps or raises the saved
   AA price, or accrues a positive management fee, under A-P1/A-P2/A-P3 below.
   Frame facts are proved, not assumed: the tranche-supply read is a view hop
   into the real `Tokens.IdleCDOTranche.totalSupply` (Verity PR #2458,
   `trancheSupply_eq`), and deferred ERC-20 balance reads through ANY
   adversary change only the call journal and the returndata
   (`denoteCallJournaled_staticcall_world`).
3. `price1_revised_under_assumptions`: `Spec.PricePreservationWithFees`
   instantiated with the generated step (`Price1.stepUpdateAccounting`), the
   saved AA price, the two bare-step exceptions (`False`) and the
   management-fee observation of the generated `_accrueManagementFee`, over the
   initialized AA states that satisfy the named assumptions.
4. Non-vacuity (T3): the CE-1 pre-state and its no-fee variant satisfy every
   named assumption (`ce1_satisfies_assumptions`,
`noFee_satisfies_assumptions`), so CE-1's price drop is exactly the
management-fee exception and the no-fee step is covered by the theorem.
5. `epochUpdateAccounting_priceAA_ge` (T1): the same statement for the
   accounting step of the DEPLOYED contract.  `IdleCDOEpochVariant` overrides
   `_emergencyShutdown`, which the shutdown branch of `_updateAccounting`
   calls, so the child's accounting step is a different program from the
   parent's and (4) does not transport to it.
6. `publicUpdateAccounting_factors` / `publicUpdateAccounting_priceAA_ge`
   (T1): the deployed PUBLIC accounting entry point
   `IdleCDOEpochVariant.updateAccounting` (source L157-161) is a composite -
   owner/guardian guard, inlined `_skimDonatedAssets`, then
   `_forceUpdateAccounting`.  A successful run is factored through its inner
   accounting step; the guard, the skim and the `skipDefaultCheck` restore are
   proved not to change any scalar slot of the CDO.  The skim is a real
   interaction (`Contract.hopCall token (Tokens.ERC20.transfer ..)`, a bound
   link, not a stub), so it does move underlying tokens; what is proved is
   that the ERC-20 body writes only its `_balances` mapping channel and the
   hop parks the caller's scalar slots (`erc20_transfer_nonMap`,
   `hopCall_erc20_transfer_slotAgree`).
7. `price1_source_entrypoints_under_assumptions` (T1): the property is
   instantiated over the actual generated source entry points - the internal
   accounting step, the public accounting composite, `stopEpochWithDuration`
   with a nonzero loss as the registered-loss transition, and
   `finalizeDefault` as the hard-default finalization transition.

A-P2 scoping.  The domain of (7) carries A-P1/A-P3 only (`PriceBounds`).
A-P2 (`NoUnregisteredNavDrop`) is a side condition of the two ACCOUNTING arms,
not of the domain.  A-P2 constrains what an accounting step observes at the
state it starts from; the loss and default arms are classified by the
successful public call itself and their proofs never use it.  Carrying it in
the domain therefore only restricted those arms to pre-states satisfying an
assumption they do not need - and, whenever the write-down is already visible
at the entry point's own pre-state, excluded exactly the transitions the
exception exists for.  After the split the loss and default arms hold on the
whole A-P1/A-P3 domain.  On the composite arm the assumption is on the states
the inner step can start from (`compositeNoUnregisteredNavDrop`), because the
skim runs before that step and changes the NAV it observes.

Named assumptions (`PriceAssumptions` = `PriceBounds` and
`NoUnregisteredNavDrop`):
* A-P1 checkpoint coherence on a nonempty AA token: `0 < supplyAA` and
  `priceAA * supplyAA ≤ lastNAVAA * 10^18`, where `supplyAA = supplyOf s AA`
  is the `_totalSupply` of the tranche token at the stored `AATranche`
  address, read from that token's own namespaced world (the value
  `_trancheSupply` returns since Verity PR #2458; before it the model read
  the fixed adversary word 26, which made nonemptiness implicit).
  Nonemptiness is needed: on an empty tranche `_virtualPriceAux` resets the
  price to `oneToken` (source L296-298), which can be below a saved price;
* A-P2 no unregistered NAV drop: the contract value the step observes, plus the
  management fee this step accrues, is at least `lastNAVAA + lastNAVBB`, and
  fits int256. A registered loss (strategy tokens burned in `_stopEpoch`) or a
  default write-down is precisely what violates it; that the pinned source
  only lowers the NAV that way is a multi-step obligation NOT proved here;
* A-P3 bounds: performance fee `≤ FULL_ALLOC` (`setFeeParams` caps it at
  `MAX_FEE`), `lastNAVBB < 2^255`.
Scope: the AA tranche (client answer 3, primary domain); the per-tranche lemma
1 covers BB too.  The generated `_trancheSupply` call is the real tranche
body (no stub). No
`sorry`, no `native_decide`, no project axiom.
-/
open Verity ParetoCreditVault.Audit.Verity.Source.Cdo
open Compiler.CompilationModel.DenoteExternalCalls
set_option linter.unusedSimpArgs false

namespace ParetoCreditVault.Audit.Verity.Source.Price1Proof

theorem bindM_success {α β : Type} {m : Contract α} {f : α → Contract β}
    {s s' : ContractState} {b : β} :
    (m >>= f) s = ContractResult.success b s' ↔
      ∃ a s1, m s = ContractResult.success a s1 ∧ f a s1 = ContractResult.success b s' := by
  show Verity.bind m f s = _ ↔ _
  unfold Verity.bind
  cases m s <;> simp

theorem pure_success {α : Type} {a b : α} {s s' : ContractState} :
    (Pure.pure a : Contract α) s = ContractResult.success b s' ↔ a = b ∧ s = s' := by
  show ContractResult.success a s = _ ↔ _
  simp

theorem requireSomeInt_success {o : Option Verity.Core.Int256} {msg : String}
    {s s' : ContractState} {v : Verity.Core.Int256} :
    Verity.Stdlib.Math.requireSomeInt o msg s = ContractResult.success v s' ↔ o = some v ∧ s' = s := by
  cases o <;> simp [Verity.Stdlib.Math.requireSomeInt, Verity.require, Verity.bind, Bind.bind,
    Pure.pure, Verity.pure, eq_comm]

theorem requireSomeUint_success {o : Option Verity.Core.Uint256} {msg : String}
    {s s' : ContractState} {v : Verity.Core.Uint256} :
    Verity.Stdlib.Math.requireSomeUint o msg s = ContractResult.success v s' ↔ o = some v ∧ s' = s := by
  cases o <;> simp [Verity.Stdlib.Math.requireSomeUint, Verity.require, Verity.bind, Bind.bind,
    Pure.pure, Verity.pure, eq_comm]

theorem subI_success {a b v : Verity.Core.Int256} {s s' : ContractState} :
    (Verity.Stdlib.Math.subPanic a b : Contract Verity.Core.Int256) s = ContractResult.success v s' ↔
      Verity.Core.Int256.safeSub a b = some v ∧ s' = s :=
  requireSomeInt_success

theorem addI_success {a b v : Verity.Core.Int256} {s s' : ContractState} :
    (Verity.Stdlib.Math.addPanic a b : Contract Verity.Core.Int256) s = ContractResult.success v s' ↔
      Verity.Core.Int256.safeAdd a b = some v ∧ s' = s :=
  requireSomeInt_success

theorem mulI_success {a b v : Verity.Core.Int256} {s s' : ContractState} :
    (Verity.Stdlib.Math.mulPanic a b : Contract Verity.Core.Int256) s = ContractResult.success v s' ↔
      Verity.Core.Int256.safeMul a b = some v ∧ s' = s :=
  requireSomeInt_success

theorem subU_success {a b v : Verity.Core.Uint256} {s s' : ContractState} :
    (Verity.Stdlib.Math.subPanic a b : Contract Verity.Core.Uint256) s = ContractResult.success v s' ↔
      Verity.Stdlib.Math.safeSub a b = some v ∧ s' = s :=
  requireSomeUint_success

theorem mulU_success {a b v : Verity.Core.Uint256} {s s' : ContractState} :
    (Verity.Stdlib.Math.mulPanic a b : Contract Verity.Core.Uint256) s = ContractResult.success v s' ↔
      Verity.Stdlib.Math.safeMul a b = some v ∧ s' = s :=
  requireSomeUint_success

theorem divU_success {a b v : Verity.Core.Uint256} {s s' : ContractState} :
    (Verity.Stdlib.Math.divPanic a b : Contract Verity.Core.Uint256) s = ContractResult.success v s' ↔
      Verity.Stdlib.Math.safeDiv a b = some v ∧ s' = s :=
  requireSomeUint_success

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


/-- `t` equals `s` except for the call journal and the returndata buffer. -/
def Frame (s t : ContractState) : Prop :=
  ∃ c r, t = { s with calls := c, returndata := r }

/-- The total supply of the tranche token at `t`, as the executing contract
observes it through `_trancheSupply t` (Verity PR #2458: a view hop running
`Tokens.IdleCDOTranche.totalSupply` at the runtime target `t`): the ERC-20
`_totalSupply` word (slot 2) of the tranche's own namespaced world
`.contractSlot t 2`, or the executing contract's own slot 2 in the degenerate
self-target case (`Contract.hopCallView` at `thisAddress` runs in place). -/
def supplyOf (s : ContractState) (t : Address) : Verity.Core.Uint256 :=
  if s.thisAddress = t then s.readSlot Tokens.IdleCDOTranche._totalSupply.slot
  else s.storageWords (.contractSlot t.toNat Tokens.IdleCDOTranche._totalSupply.slot)

theorem totalSupply_slot : Tokens.IdleCDOTranche._totalSupply.slot = 2 := rfl

/-- `_trancheSupply t` returns the tranche token's own `_totalSupply` and
changes only the journal/returndata. -/
theorem trancheSupply_eq (t : Address) (s : ContractState) :
    ∃ s1, IdleCDOCreditVault._trancheSupply t s = ContractResult.success (supplyOf s t) s1 ∧
      Frame s s1 := by
  unfold IdleCDOCreditVault._trancheSupply Contract.hopCallView supplyOf
  by_cases h : s.thisAddress = t
  · simp [h, Tokens.IdleCDOTranche.totalSupply, Verity.bind, Bind.bind, Pure.pure, Verity.pure,
      getStorage, Frame, ContractState.readSlot]
    rfl
  · simp [h, Tokens.IdleCDOTranche.totalSupply, Verity.bind, Bind.bind, Pure.pure, Verity.pure,
      getStorage, Frame, ContractState.readSlot, ContractState.enterHop]
    exact ⟨rfl, rfl⟩

theorem supplyOf_frame {a b : ContractState} (h : Frame a b) (t : Address) :
    supplyOf b t = supplyOf a t := by
  obtain ⟨c, r, rfl⟩ := h
  rfl

theorem supplyOf_writeSlot (s : ContractState) {n : Nat} (v : Verity.Core.Uint256) (t : Address)
    (hn : n ≠ Tokens.IdleCDOTranche._totalSupply.slot) :
    supplyOf (s.writeSlot n v) t = supplyOf s t := by
  unfold supplyOf
  rw [show (s.writeSlot n v).thisAddress = s.thisAddress from rfl]
  by_cases hc : s.thisAddress = t
  · rw [if_pos hc, if_pos hc, ContractState.readSlot_writeSlot_other _ (Ne.symm hn)]
  · rw [if_neg hc, if_neg hc]
    simp [ContractState.writeSlot]

theorem supplyOf_congr {x y : ContractState} (a : Address) (ht : y.thisAddress = x.thisAddress)
    (hs : y.readSlot Tokens.IdleCDOTranche._totalSupply.slot =
      x.readSlot Tokens.IdleCDOTranche._totalSupply.slot)
    (hc : x.thisAddress ≠ a →
      y.storageWords (.contractSlot a.toNat Tokens.IdleCDOTranche._totalSupply.slot) =
        x.storageWords (.contractSlot a.toNat Tokens.IdleCDOTranche._totalSupply.slot)) :
    supplyOf y a = supplyOf x a := by
  unfold supplyOf
  rw [ht]
  by_cases h : x.thisAddress = a
  · rw [if_pos h, if_pos h, hs]
  · rw [if_neg h, if_neg h, hc h]

theorem toInt_toInt256_of_lt (x : Verity.Core.Uint256) (hx : x.val < 2 ^ 255) :
    ((Verity.toInt256 x : Verity.Core.Int256) : Int) = (x.val : Int) := by
  show Verity.Core.Int256.toInt (Verity.Core.Int256.ofUint256 x) = _
  exact Verity.Core.Int256.toInt_of_lt_signBit (value := Verity.Core.Int256.ofUint256 x) hx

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


theorem safeMulU_some {a b v : Verity.Core.Uint256} (h : Verity.Stdlib.Math.safeMul a b = some v) :
    v.val = a.val * b.val := by
  unfold Verity.Stdlib.Math.safeMul at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    rename_i hle
    have hmax : Verity.Core.Uint256.modulus = Verity.Core.MAX_UINT256 + 1 :=
      Verity.Core.Uint256.max_uint256_succ_eq_modulus.symm
    have hmm : Verity.Stdlib.Math.MAX_UINT256 = Verity.Core.MAX_UINT256 := rfl
    exact Verity.Core.Uint256.mul_eq_of_lt (by omega)

theorem safeDivU_some {a b v : Verity.Core.Uint256} (h : Verity.Stdlib.Math.safeDiv a b = some v) :
    v.val = a.val / b.val := by
  unfold Verity.Stdlib.Math.safeDiv at h
  split at h
  · cases h
  · cases h
    rename_i hb
    have e : a / b = Verity.Core.Uint256.div a b := rfl
    rw [e]
    unfold Verity.Core.Uint256.div
    rw [if_neg hb, Verity.Core.Uint256.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)

theorem safeSubU_some {a b v : Verity.Core.Uint256} (h : Verity.Stdlib.Math.safeSub a b = some v) :
    b.val ≤ a.val ∧ v.val = a.val - b.val := by
  unfold Verity.Stdlib.Math.safeSub at h
  split at h
  · cases h
  · cases h
    rename_i hb
    exact ⟨by omega, Verity.Core.Uint256.sub_eq_of_le (by omega)⟩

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

/-- Subtracting two nonnegative `int256` values in `< 2^255` via wrapping `sub`
computes exact integer subtraction when `b ≤ a`. -/
theorem sub_int256_of_bounds (a b : Verity.Core.Int256)
    (ha0 : 0 ≤ (a : Int)) (ha1 : (a : Int) < 2 ^ 255)
    (hb0 : 0 ≤ (b : Int)) (hle : (b : Int) ≤ (a : Int)) :
    ((Verity.Core.Int256.sub a b : Verity.Core.Int256) : Int) = (a : Int) - (b : Int) := by
  have haw := word_val_of_toInt_nonneg a ha0
  have hbw := word_val_of_toInt_nonneg b hb0
  have hb_le_a : b.word.val ≤ a.word.val := by omega
  have hsub_val : (Verity.EVM.Uint256.sub a.word b.word).val = a.word.val - b.word.val := by
    show (a.word - b.word).val = a.word.val - b.word.val
    exact Verity.Core.Uint256.sub_eq_of_le hb_le_a
  have hlt : (Verity.EVM.Uint256.sub a.word b.word).val < 2 ^ 255 := by omega
  have hres := toInt_toInt256_of_lt (Verity.EVM.Uint256.sub a.word b.word) hlt
  have heq : (Verity.Core.Int256.sub a b : Verity.Core.Int256) =
      Verity.toInt256 (Verity.EVM.Uint256.sub a.word b.word) := rfl
  rw [heq, hres, hsub_val]
  omega

theorem one_tranche_val : (IdleCDOCreditVault.ONE_TRANCHE_TOKEN : Verity.Core.Uint256).val = 10 ^ 18 := by
  decide

/-- The common tail of every `_virtualPriceAux` leaf: with a nonnegative
tranche gain the recomputed price is at least the floor NAV per share of the
saved tranche NAV. -/
theorem tail_ge {ltn N : Verity.Core.Uint256} {G G2 g' : Verity.Core.Int256} {s s' : ContractState}
    {p : Verity.Core.Uint256}
    (hltn : ltn.val < 2 ^ 255) (hG : 0 ≤ (G : Int))
    (h : (do
      let newTrancheNAV ← Verity.Stdlib.Math.addPanic (Verity.toInt256 ltn) G
      let scaled ← Verity.Stdlib.Math.mulPanic (Verity.toUint256 newTrancheNAV)
        IdleCDOCreditVault.ONE_TRANCHE_TOKEN
      let vp ← Verity.Stdlib.Math.divPanic scaled N
      Pure.pure (vp, G2) : Contract (Verity.Core.Uint256 × Verity.Core.Int256)) s =
        ContractResult.success (p, g') s') :
    ltn.val * 10 ^ 18 / N.val ≤ p.val := by
  rw [bindM_success] at h
  obtain ⟨n, s1, h1, h⟩ := h
  rw [bindM_success] at h
  obtain ⟨sc, s2, h2, h⟩ := h
  rw [bindM_success] at h
  obtain ⟨vp, s3, h3, h⟩ := h
  rw [pure_success] at h
  obtain ⟨hp, -⟩ := h
  cases hp
  rw [addI_success] at h1
  rw [mulU_success] at h2
  rw [divU_success] at h3
  have hn := safeAdd_some h1.1
  rw [toInt_toInt256_of_lt ltn hltn] at hn
  have hn0 : 0 ≤ (n : Int) := by omega
  have hw := word_val_of_toInt_nonneg n hn0
  have hsc := safeMulU_some h2.1
  have hvp := safeDivU_some h3.1
  rw [one_tranche_val] at hsc
  have hsc' : sc.val = n.word.val * 10 ^ 18 := hsc
  rw [hvp, hsc']
  have : ltn.val ≤ n.word.val := by omega
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ this)


theorem getStorage_inv {f : StorageSlot Verity.Core.Uint256} {s st : ContractState}
    {x : Verity.Core.Uint256} (h : getStorage f s = ContractResult.success x st) :
    x = s.readSlot f.slot ∧ st = s := by
  simp [getStorage] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem getStorageAddr_inv {f : StorageSlot Address} {s st : ContractState}
    {x : Address} (h : getStorageAddr f s = ContractResult.success x st) :
    x = s.readAddrSlot f.slot ∧ st = s := by
  simp [getStorageAddr] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem negPanic_success {a v : Verity.Core.Int256} {s s' : ContractState} :
    Verity.Stdlib.Math.negPanic a s = ContractResult.success v s' ↔
      Verity.Core.Int256.safeNeg a = some v ∧ s' = s :=
  requireSomeInt_success

theorem safeNeg_some {a v : Verity.Core.Int256} (h : Verity.Core.Int256.safeNeg a = some v) :
    (v : Int) = -(a : Int) := by
  unfold Verity.Core.Int256.safeNeg at h
  split at h
  · cases h
  · cases h
    exact Verity.Proofs.Stdlib.Int256.toInt_neg_of_not_min a (by assumption)

/-- `tdiv (T * bb) FULL` with `0 ≤ T`, `bb ≤ FULL`: between `0` and `T`. -/
theorem tdiv_of_nonneg_bound (T pr D : Verity.Core.Int256) (bb : Nat) (hT : 0 ≤ (T : Int))
    (hpr : (pr : Int) = (T : Int) * (bb : Int)) (hD : (D : Int) = 100000) (hbb : bb ≤ 100000) :
    0 ≤ ((pr / D : Verity.Core.Int256) : Int) ∧ ((pr / D : Verity.Core.Int256) : Int) ≤ (T : Int) := by
  have hnd : ¬ Verity.Core.Int256.divFails pr D := by
    unfold Verity.Core.Int256.divFails; rw [hD]; omega
  have hq := Verity.Proofs.Stdlib.Int256.toInt_div_of_not_divFails pr D hnd
  have e : pr / D = pr.div D := rfl
  rw [e, hq, hpr, hD]
  have h0 : 0 ≤ (T : Int) * (bb : Int) := Int.mul_nonneg hT (Int.natCast_nonneg _)
  rw [Int.tdiv_eq_ediv_of_nonneg h0]
  constructor
  · exact Int.ediv_nonneg h0 (by norm_num)
  · rw [Int.ediv_le_iff_le_mul (by norm_num)]
    have : (T : Int) * (bb : Int) ≤ (T : Int) * 100000 :=
      Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hbb) hT
    linarith

theorem tranchePrice_eq (t : Address) (s : ContractState) (hN : supplyOf s t ≠ 0) :
    ∃ s1, IdleCDOCreditVault._tranchePrice t s = ContractResult.success
      (if t = s.readAddrSlot IdleCDOCreditVault.AATranche.slot then s.readSlot IdleCDOCreditVault.priceAA.slot
        else s.readSlot IdleCDOCreditVault.priceBB.slot) s1 := by
  obtain ⟨s1, hs1, c, r, rfl⟩ := trancheSupply_eq t s
  unfold IdleCDOCreditVault._tranchePrice
  refine ⟨{ s with calls := c, returndata := r }, ?_⟩
  simp only [Bind.bind, Verity.bind, hs1]
  simp [Verity.bind, getStorageAddr, getStorage, Pure.pure, Verity.pure, ContractState.readAddrSlot,
    ContractState.storageAddr, ContractState.storage,
    ContractState.readSlot, hN]
  split <;> rfl

/-- The saved price `_tranchePrice` returns for tranche `t` (nonzero supply). -/
def savedPrice (s : ContractState) (t : Address) : Nat :=
  if t = s.readAddrSlot IdleCDOCreditVault.AATranche.slot then (s.readSlot IdleCDOCreditVault.priceAA.slot).val
  else (s.readSlot IdleCDOCreditVault.priceBB.slot).val

set_option hygiene false in
macro "peel " a:ident st:ident ha:ident : tactic =>
  `(tactic| (rw [bindM_success] at h; obtain ⟨$a, $st, $ha, h⟩ := h))
set_option hygiene false in
macro "peelu" : tactic =>
  `(tactic| (rw [bindM_success] at h; obtain ⟨_, _, hu, h⟩ := h; rw [pure_success] at hu; obtain ⟨-, rfl⟩ := hu))

/-- Tail after `_totalTrancheGain` is computed inside `_virtualPriceAux` when
`_managementFees = 0`: deducts `trancheFee = 0` and finishes price computation. -/
private theorem fee0_tail_ge {ltn N : Verity.Core.Uint256} {G : Verity.Core.Int256}
    {isAA : Bool} {bbFee : Verity.Core.Uint256} {s s' : ContractState}
    {p : Verity.Core.Uint256} {g' : Verity.Core.Int256}
    (hbf : bbFee = 0) (hltn : ltn.val < 2 ^ 255) (hG : 0 ≤ (G : Int))
    (h : (do
      let mut trancheFee := bbFee
      if isAA then
        let af ← Verity.Stdlib.Math.subPanic (0 : Verity.Core.Uint256) bbFee
        trancheFee := af
      else
        trancheFee := bbFee
      let afterFee ← Verity.Stdlib.Math.subPanic G (Verity.toInt256 trancheFee)
      let newTrancheNAV ← Verity.Stdlib.Math.addPanic (Verity.toInt256 ltn) afterFee
      let scaled ← Verity.Stdlib.Math.mulPanic (Verity.toUint256 newTrancheNAV)
        IdleCDOCreditVault.ONE_TRANCHE_TOKEN
      let vp ← Verity.Stdlib.Math.divPanic scaled N
      Pure.pure (vp, afterFee) : Contract (Verity.Core.Uint256 × Verity.Core.Int256)) s =
        ContractResult.success (p, g') s') :
    ltn.val * 10 ^ 18 / N.val ≤ p.val := by
  subst hbf
  cases isAA
  · simp only [Bool.false_eq_true, if_false] at h
    peelu
    peel af saf haf
    rw [subI_success] at haf
    obtain ⟨haf1, rfl⟩ := haf
    have hafv := safeSub_some haf1
    rw [toInt_toInt256_of_lt 0 (by decide)] at hafv
    norm_num at hafv
    exact tail_ge hltn (by omega) h
  · simp only [if_true] at h
    peel z sz hz
    rw [subU_success] at hz
    obtain ⟨hz1, rfl⟩ := hz
    have hzv := (safeSubU_some hz1).2
    have hz0 : z = 0 := Verity.Core.Uint256.ext (by simpa using hzv)
    subst hz0
    peelu
    peel af saf haf
    rw [subI_success] at haf
    obtain ⟨haf1, rfl⟩ := haf
    have hafv := safeSub_some haf1
    rw [toInt_toInt256_of_lt 0 (by decide)] at hafv
    norm_num at hafv
    exact tail_ge hltn (by omega) h

/-- Gain-split subtree of `_virtualPriceAux` when `_managementFees = 0` and
`0 ≤ T < 2^255` (`T` is `totalGain` after performance-fee deduction and `+ 0`). -/
private theorem split_zero_mgmt_ge (s : ContractState) (t : Address) (c : List Verity.ExternalCall)
    (r : List Nat) (lastNAV ltn : Verity.Core.Uint256) (T : Verity.Core.Int256)
    (p : Verity.Core.Uint256) (g : Verity.Core.Int256) (s' : ContractState)
    (hltn : ltn.val ≤ lastNAV.val) (hlastb : lastNAV.val < 2 ^ 255)
    (hT0 : 0 ≤ (T : Int)) (hTb : (T : Int) < 2 ^ 255)
    (h : (do
      let withMgmt ← Verity.Stdlib.Math.addPanic T (Verity.toInt256 (0 : Verity.Core.Uint256))
      let _AATranche ← getStorageAddr IdleCDOCreditVault.AATranche
      let _isAATranche := t == _AATranche
      let mut bbNav := ltn
      if _isAATranche then
        let b ← Verity.Stdlib.Math.subPanic lastNAV ltn
        bbNav := b
      else
        bbNav := ltn
      let bbFeeProd ← Verity.Stdlib.Math.mulPanic (0 : Verity.Core.Uint256) bbNav
      let bbFee ← Verity.Stdlib.Math.divPanic bbFeeProd lastNAV
      let mut _totalTrancheGain := Verity.toInt256 0
      if lastNAV == ltn then
        _totalTrancheGain := withMgmt
      else
        if withMgmt > Verity.toInt256 0 then
          let _trancheAPRSplitRatio ← getStorage IdleCDOCreditVault.trancheAPRSplitRatio
          let bbShare ← Verity.Stdlib.Math.subPanic IdleCDOCreditVault.FULL_ALLOC _trancheAPRSplitRatio
          let prod ← Verity.Stdlib.Math.mulPanic (Verity.toUint256 withMgmt) bbShare
          let totalBBGainUint ← Verity.Stdlib.Math.divPanic prod IdleCDOCreditVault.FULL_ALLOC
          let totalBBGain := Verity.toInt256 totalBBGainUint
          if _isAATranche then
            let g0 := Verity.Core.Int256.sub withMgmt totalBBGain
            _totalTrancheGain := g0
          else
            _totalTrancheGain := totalBBGain
        else
          let maxBBLoss ← Verity.Stdlib.Math.subPanic (Verity.toInt256 bbFee) (Verity.toInt256 bbNav)
          let mut totalBBLoss := maxBBLoss
          if withMgmt > maxBBLoss then
            totalBBLoss := withMgmt
          else
            Pure.pure ()
          if _isAATranche then
            let g0 := Verity.Core.Int256.sub withMgmt totalBBLoss
            _totalTrancheGain := g0
          else
            _totalTrancheGain := totalBBLoss
      let mut trancheFee := bbFee
      if _isAATranche then
        let af ← Verity.Stdlib.Math.subPanic (0 : Verity.Core.Uint256) bbFee
        trancheFee := af
      else
        trancheFee := bbFee
      let afterFee ← Verity.Stdlib.Math.subPanic _totalTrancheGain (Verity.toInt256 trancheFee)
      let newTrancheNAV ← Verity.Stdlib.Math.addPanic (Verity.toInt256 ltn) afterFee
      let scaled ← Verity.Stdlib.Math.mulPanic (Verity.toUint256 newTrancheNAV)
        IdleCDOCreditVault.ONE_TRANCHE_TOKEN
      let _virtualPrice ← Verity.Stdlib.Math.divPanic scaled (supplyOf s t)
      Pure.pure (_virtualPrice, afterFee) : Contract (Verity.Core.Uint256 × Verity.Core.Int256))
        { s with calls := c, returndata := r } = ContractResult.success (p, g) s') :
    ltn.val * 10 ^ 18 / (supplyOf s t).val ≤ p.val := by
  have hltnb : ltn.val < 2 ^ 255 := by omega
  peel wm swm hwm
  rw [addI_success] at hwm
  obtain ⟨hwm1, rfl⟩ := hwm
  have hwmv := safeAdd_some hwm1
  rw [toInt_toInt256_of_lt 0 (by decide)] at hwmv
  norm_num at hwmv
  have hwm0 : 0 ≤ (wm : Int) := by omega
  have hwmb : (wm : Int) < 2 ^ 255 := by omega
  peel A sA hAd
  obtain ⟨-, rfl⟩ := getStorageAddr_inv hAd
  have hbranch : ∀ (bbNav : Verity.Core.Uint256) (hbbnav_lt : bbNav.val < 2 ^ 255),
      (do
        let bbFeeProd ← Verity.Stdlib.Math.mulPanic (0 : Verity.Core.Uint256) bbNav
        let bbFee ← Verity.Stdlib.Math.divPanic bbFeeProd lastNAV
        let mut _totalTrancheGain := Verity.toInt256 0
        if lastNAV == ltn then
          _totalTrancheGain := wm
        else
          if wm > Verity.toInt256 0 then
            let _trancheAPRSplitRatio ← getStorage IdleCDOCreditVault.trancheAPRSplitRatio
            let bbShare ← Verity.Stdlib.Math.subPanic IdleCDOCreditVault.FULL_ALLOC _trancheAPRSplitRatio
            let prod ← Verity.Stdlib.Math.mulPanic (Verity.toUint256 wm) bbShare
            let totalBBGainUint ← Verity.Stdlib.Math.divPanic prod IdleCDOCreditVault.FULL_ALLOC
            let totalBBGain := Verity.toInt256 totalBBGainUint
            if t == A then
              let g0 := Verity.Core.Int256.sub wm totalBBGain
              _totalTrancheGain := g0
            else
              _totalTrancheGain := totalBBGain
          else
            let maxBBLoss ← Verity.Stdlib.Math.subPanic (Verity.toInt256 bbFee) (Verity.toInt256 bbNav)
            let mut totalBBLoss := maxBBLoss
            if wm > maxBBLoss then
              totalBBLoss := wm
            else
              Pure.pure ()
            if t == A then
              let g0 := Verity.Core.Int256.sub wm totalBBLoss
              _totalTrancheGain := g0
            else
              _totalTrancheGain := totalBBLoss
        let mut trancheFee := bbFee
        if t == A then
          let af ← Verity.Stdlib.Math.subPanic (0 : Verity.Core.Uint256) bbFee
          trancheFee := af
        else
          trancheFee := bbFee
        let afterFee ← Verity.Stdlib.Math.subPanic _totalTrancheGain (Verity.toInt256 trancheFee)
        let newTrancheNAV ← Verity.Stdlib.Math.addPanic (Verity.toInt256 ltn) afterFee
        let scaled ← Verity.Stdlib.Math.mulPanic (Verity.toUint256 newTrancheNAV)
          IdleCDOCreditVault.ONE_TRANCHE_TOKEN
        let _virtualPrice ← Verity.Stdlib.Math.divPanic scaled (supplyOf s t)
        Pure.pure (_virtualPrice, afterFee) : Contract (Verity.Core.Uint256 × Verity.Core.Int256))
          { s with calls := c, returndata := r } = ContractResult.success (p, g) s' →
      ltn.val * 10 ^ 18 / (supplyOf s t).val ≤ p.val := by
    intro bbNav hbbnav_lt h
    peel bfp sbfp hbfp
    rw [mulU_success] at hbfp
    obtain ⟨hbfp1, rfl⟩ := hbfp
    have hbfpv := safeMulU_some hbfp1
    peel bf sbf hbf
    rw [divU_success] at hbf
    obtain ⟨hbf1, rfl⟩ := hbf
    have hbfv := safeDivU_some hbf1
    have hbf0 : bf = 0 := Verity.Core.Uint256.ext (by simp [hbfv, hbfpv])
    by_cases he : (lastNAV == ltn) = true
    · rw [if_pos he] at h
      peelu
      exact fee0_tail_ge hbf0 hltnb hwm0 h
    · rw [if_neg he] at h
      by_cases hTp : wm > Verity.toInt256 0
      · rw [if_pos hTp] at h
        peel sr ssr hsr
        obtain ⟨rfl, rfl⟩ := getStorage_inv hsr
        peel bbs sbbs hbbs
        rw [subU_success] at hbbs
        obtain ⟨hbbs1, rfl⟩ := hbbs
        obtain ⟨hsplit, hbbsv⟩ := safeSubU_some hbbs1
        peel pr spr hpr
        rw [mulU_success] at hpr
        obtain ⟨hpr1, rfl⟩ := hpr
        have hprv := safeMulU_some hpr1
        peel tbu stbu htbu
        rw [divU_success] at htbu
        obtain ⟨htbu1, rfl⟩ := htbu
        have htbuv := safeDivU_some htbu1
        have hfull : ((IdleCDOCreditVault.FULL_ALLOC : Verity.Core.Uint256)).val = 100000 := by decide
        have hwm_word := word_val_of_toInt_nonneg wm hwm0
        have huw : (Verity.toUint256 wm : Verity.Core.Uint256).val = wm.word.val := rfl
        have htbu_le : tbu.val ≤ wm.word.val := by
          rw [htbuv, hprv, huw, hfull]
          have hbbs_le : bbs.val ≤ 100000 := by rw [hbbsv, hfull]; omega
          exact (Nat.div_le_iff_le_mul_add_pred (by decide)).mpr
            (by have := Nat.mul_le_mul_left wm.word.val hbbs_le; omega)
        have htbu_lt : tbu.val < 2 ^ 255 := by omega
        have htbu_int := toInt_toInt256_of_lt tbu htbu_lt
        by_cases hA : (t == A) = true
        · simp only [hA, ite_true] at h
          peelu
          have hsub := sub_int256_of_bounds wm (Verity.toInt256 tbu) hwm0 hwmb
            (by omega) (by omega)
          exact fee0_tail_ge (G := wm.sub (Verity.toInt256 tbu)) (isAA := true) hbf0 hltnb (by omega) (by simpa [hA] using h)
        · simp only [hA, Bool.false_eq_true, ite_false] at h
          peelu
          exact fee0_tail_ge (G := Verity.toInt256 tbu) (isAA := false) hbf0 hltnb (by omega) (by simpa [hA] using h)
      · rw [if_neg hTp] at h
        have hwm_eq0 : (wm : Int) = 0 := by
          simp only [Verity.Core.Int256.lt_def, gt_iff_lt] at hTp
          rw [toInt_toInt256_of_lt 0 (by decide)] at hTp
          simp at hTp
          omega
        peel mx smx hmx
        rw [subI_success] at hmx
        obtain ⟨hmx1, rfl⟩ := hmx
        have hmxv := safeSub_some hmx1
        rw [hbf0, toInt_toInt256_of_lt 0 (by decide), toInt_toInt256_of_lt bbNav hbbnav_lt] at hmxv
        norm_num at hmxv
        by_cases hgt : wm > mx
        · rw [if_pos hgt] at h
          peelu
          by_cases hA : (t == A) = true
          · simp only [hA, ite_true] at h
            peelu
            have hsub := sub_int256_of_bounds wm wm hwm0 hwmb hwm0 (le_refl _)
            exact fee0_tail_ge (G := wm.sub wm) (isAA := true) hbf0 hltnb (by omega) (by simpa [hA] using h)
          · simp only [hA, Bool.false_eq_true, ite_false] at h
            peelu
            exact fee0_tail_ge (isAA := false) hbf0 hltnb hwm0 (by simpa [hA] using h)
        · rw [if_neg hgt] at h
          peelu
          have hmx0 : (mx : Int) = 0 := by
            simp only [Verity.Core.Int256.lt_def, gt_iff_lt, not_lt] at hgt
            omega
          by_cases hA : (t == A) = true
          · simp only [hA, ite_true] at h
            peelu
            have hsub := sub_int256_of_bounds wm mx hwm0 hwmb (by omega) (by omega)
            exact fee0_tail_ge (G := wm.sub mx) (isAA := true) hbf0 hltnb (by omega) (by simpa [hA] using h)
          · simp only [hA, Bool.false_eq_true, ite_false] at h
            peelu
            exact fee0_tail_ge (G := mx) (isAA := false) hbf0 hltnb (by omega) (by simpa [hA] using h)
  by_cases hA0 : (t == A) = true
  · simp only [hA0, ite_true] at h
    peel b sb hb
    rw [subU_success] at hb
    obtain ⟨hb1, rfl⟩ := hb
    have hbv := (safeSubU_some hb1).2
    peelu
    exact hbranch b (by omega) (by simpa [hA0] using h)
  · simp only [hA0, Bool.false_eq_true, ite_false] at h
    peelu
    exact hbranch ltn hltnb (by simpa [hA0] using h)

/-- Non-loss theorem on the generated `_virtualPriceAux` (L289-345) when
`_managementFees = 0`, for every state and every tranche: when the NAV did not
fall (`lastNAV ≤ nav`), the performance fee is at most `FULL_ALLOC`, the NAVs
are below `2^255` (int256 range) and the saved checkpoint is coherent
(`saved * supply ≤ ltn * ONE_TRANCHE_TOKEN`, where `supply` is the tranche
token's own `_totalSupply`, `supplyOf s t`) on a nonempty tranche (`0 < supply`),
a successful run returns a price at least the saved price. -/
theorem virtualPriceAux_ge_saved (s : ContractState) (t : Address)
    (nav lastNAV ltn : Verity.Core.Uint256) (p : Verity.Core.Uint256) (g : Verity.Core.Int256)
    (s' : ContractState)
    (h : IdleCDOCreditVault._virtualPriceAux t nav lastNAV ltn 0 s = ContractResult.success (p, g) s')
    (hnav : nav.val < 2 ^ 255) (hle : lastNAV.val ≤ nav.val) (hltn : ltn.val ≤ lastNAV.val)
    (hfee : (s.readSlot IdleCDOCreditVault.fee.slot).val ≤ 100000)
    (_hbbw : (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val < 2 ^ 255)
    (hsup : 0 < (supplyOf s t).val)
    (hck : savedPrice s t * (supplyOf s t).val ≤ ltn.val * 10 ^ 18) :
    savedPrice s t ≤ p.val := by
  have hltnb : ltn.val < 2 ^ 255 := by omega
  have hlastb : lastNAV.val < 2 ^ 255 := by omega
  have hNne : supplyOf s t ≠ 0 := by
    intro h0; rw [h0] at hsup; exact absurd hsup (by decide)
  suffices hsuf : savedPrice s t ≤ p.val ∨ ltn.val * 10 ^ 18 / (supplyOf s t).val ≤ p.val by
    rcases hsuf with h1 | h1
    · exact h1
    · have : savedPrice s t ≤ ltn.val * 10 ^ 18 / (supplyOf s t).val :=
        (Nat.le_div_iff_mul_le hsup).mpr hck
      omega
  unfold IdleCDOCreditVault._virtualPriceAux at h
  peel sup s1 hsup'
  obtain ⟨s1', hs1, c, r, rfl⟩ := trancheSupply_eq t s
  rw [hs1] at hsup'
  cases hsup'
  have hN0 : (supplyOf s t == 0) = false := by simpa using hNne
  simp only [hN0, Bool.false_eq_true, if_false] at h
  peelu
  by_cases hl0 : (ltn == 0) = true
  · rw [if_pos hl0] at h
    rw [pure_success] at h
    obtain ⟨hp, -⟩ := h
    cases hp
    left
    have hltn0 : ltn.val = 0 := by
      have hl' : ltn = 0 := beq_iff_eq.mp hl0
      rw [hl']; rfl
    rw [hltn0] at hck
    have hm : savedPrice s t * (supplyOf s t).val = 0 := by omega
    have : savedPrice s t = 0 := by
      rcases Nat.mul_eq_zero.mp hm with h0 | h0
      · exact h0
      · omega
    simp [this]
  · rw [if_neg hl0] at h
    peelu
    peel d sd hd
    rw [subI_success] at hd
    obtain ⟨hd1, rfl⟩ := hd
    have hdv := safeSub_some hd1
    rw [toInt_toInt256_of_lt nav hnav, toInt_toInt256_of_lt lastNAV hlastb] at hdv
    have hd0 : 0 ≤ (d : Int) := by omega
    have hdb : (d : Int) < 2 ^ 255 := by omega
    peel sk ssk hsk
    obtain ⟨rfl, rfl⟩ := getStorage_inv hsk
    by_cases hz2 : ((d == Verity.toInt256 0 && ((0 : Verity.Core.Uint256) == 0)) &&
        ({ s with calls := c, returndata := r } : ContractState).readSlot
          IdleCDOCreditVault.skipDefaultCheck.slot == 0) = true
    · rw [if_pos hz2] at h
      peel sv ssv hsv
      obtain ⟨s2, hs2⟩ := tranchePrice_eq t { s with calls := c, returndata := r } hNne
      rw [hs2] at hsv
      cases hsv
      rw [pure_success] at h
      obtain ⟨hp, -⟩ := h
      cases hp
      left
      unfold savedPrice
      split <;> simp_all [ContractState.readAddrSlot, ContractState.readSlot, ContractState.storageAddr, ContractState.storage]
    · rw [if_neg hz2] at h
      peelu
      by_cases hpos : d > Verity.toInt256 0
      · rw [if_pos hpos] at h
        peel pf spf hpf
        unfold IdleCDOCreditVault._performanceFee at hpf
        rw [bindM_success] at hpf
        obtain ⟨f, sf, hf, hpf⟩ := hpf
        obtain ⟨rfl, rfl⟩ := getStorage_inv hf
        rw [bindM_success] at hpf
        obtain ⟨fp, sfp, hfp, hpf⟩ := hpf
        rw [mulU_success] at hfp
        obtain ⟨hfp1, rfl⟩ := hfp
        have hfpv := safeMulU_some hfp1
        rw [bindM_success] at hpf
        obtain ⟨fc, sfc, hfc, hpf⟩ := hpf
        rw [divU_success] at hfc
        obtain ⟨hfc1, rfl⟩ := hfc
        have hfcv := safeDivU_some hfc1
        rw [pure_success] at hpf
        obtain ⟨rfl, rfl⟩ := hpf
        peelu
        have hfull : ((IdleCDOCreditVault.FULL_ALLOC : Verity.Core.Uint256)).val = 100000 := by decide
        have hfee' : (({ s with calls := c, returndata := r } : ContractState).readSlot
            IdleCDOCreditVault.fee.slot).val ≤ 100000 := hfee
        have hdw := word_val_of_toInt_nonneg d hd0
        have huw : (Verity.toUint256 d : Verity.Core.Uint256).val = d.word.val := rfl
        have hfc_le : fc.val ≤ d.word.val := by
          rw [hfcv, hfpv, huw, hfull]
          exact (Nat.div_le_iff_le_mul_add_pred (by decide)).mpr
            (by have := Nat.mul_le_mul_left d.word.val hfee'; omega)
        have hfc_lt : fc.val < 2 ^ 255 := by omega
        have hfc_int := toInt_toInt256_of_lt fc hfc_lt
        have hnet := sub_int256_of_bounds d (Verity.toInt256 fc) hd0 hdb (by omega) (by omega)
        right
        exact split_zero_mgmt_ge s t c r lastNAV ltn (Verity.Core.Int256.sub d (Verity.toInt256 fc))
          p g s' hltn hlastb (by omega) (by omega) h
      · rw [if_neg hpos] at h
        peelu
        right
        exact split_zero_mgmt_ge s t c r lastNAV ltn d p g s' hltn hlastb hd0 hdb h


/-- Explicit BB instantiation of `virtualPriceAux_ge_saved`.  The generated
model does not constrain the two stored tranche addresses to differ, so
`hBBneAA` is named rather than silently treating the BB address as the
otherwise branch of `savedPrice`.  This proves the same non-loss virtual-price
bound for BB under its own saved-NAV checkpoint when `_managementFees = 0`. -/
theorem virtualPriceAux_priceBB_ge_saved (s : ContractState)
    (nav lastNAV ltn : Verity.Core.Uint256) (p : Verity.Core.Uint256) (g : Verity.Core.Int256)
    (s' : ContractState)
    (h : IdleCDOCreditVault._virtualPriceAux (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot)
      nav lastNAV ltn 0 s = ContractResult.success (p, g) s')
    (hnav : nav.val < 2 ^ 255) (hle : lastNAV.val ≤ nav.val) (hltn : ltn.val ≤ lastNAV.val)
    (hfee : (s.readSlot IdleCDOCreditVault.fee.slot).val ≤ 100000)
    (hbbw : (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val < 2 ^ 255)
    (hBBneAA : s.readAddrSlot IdleCDOCreditVault.BBTranche.slot !=
      s.readAddrSlot IdleCDOCreditVault.AATranche.slot)
    (hsup : 0 < (supplyOf s (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot)).val)
    (hck : (s.readSlot IdleCDOCreditVault.priceBB.slot).val *
      (supplyOf s (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot)).val ≤ ltn.val * 10 ^ 18) :
    (s.readSlot IdleCDOCreditVault.priceBB.slot).val ≤ p.val := by
  have hBBneAA' : s.readAddrSlot IdleCDOCreditVault.BBTranche.slot ≠
      s.readAddrSlot IdleCDOCreditVault.AATranche.slot := by
    simpa using hBBneAA
  have hmain := virtualPriceAux_ge_saved s
    (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot) nav lastNAV ltn p g s'
    h hnav hle hltn hfee hbbw hsup (by
      unfold savedPrice
      rw [if_neg hBBneAA']
      exact hck)
  unfold savedPrice at hmain
  rw [if_neg hBBneAA'] at hmain
  exact hmain

theorem staticCall_frame {α : Type} [Contracts.ExternalResult α] (name : String) (target : Address)
    (args : List Verity.Core.Uint256) (adv : AdversaryModel) (arity sid : Nat)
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
      rw [denoteCallJournaled_staticcall_world _ _ _ rfl]
      exact ⟨_, _, rfl⟩
    · cases h
  · cases h
  · cases h
  · cases h


theorem frame_refl (s : ContractState) : Frame s s := ⟨s.calls, s.returndata, rfl⟩

theorem frame_trans {a b c : ContractState} (h1 : Frame a b) (h2 : Frame b c) : Frame a c := by
  obtain ⟨c1, r1, rfl⟩ := h1
  obtain ⟨c2, r2, rfl⟩ := h2
  exact ⟨c2, r2, rfl⟩

theorem contractAddress_inv {s st : ContractState} {x : Address}
    (h : Verity.contractAddress s = ContractResult.success x st) : st = s := by
  simp [Verity.contractAddress] at h
  exact h.2.symm

theorem blockTimestamp_inv {s st : ContractState} {x : Verity.Core.Uint256}
    (h : Verity.blockTimestamp s = ContractResult.success x st) : st = s ∧ x = s.blockTimestamp := by
  simp [Verity.blockTimestamp] at h
  exact ⟨h.2.symm, h.1.symm⟩

theorem addU_success {a b v : Verity.Core.Uint256} {s s' : ContractState} :
    (Verity.Stdlib.Math.addPanic a b : Contract Verity.Core.Uint256) s = ContractResult.success v s' ↔
      Verity.Stdlib.Math.safeAdd a b = some v ∧ s' = s :=
  requireSomeUint_success

theorem safeAddU_some {a b v : Verity.Core.Uint256} (h : Verity.Stdlib.Math.safeAdd a b = some v) :
    v.val = a.val + b.val := by
  unfold Verity.Stdlib.Math.safeAdd at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    have hmax : Verity.Core.Uint256.modulus = Verity.Core.MAX_UINT256 + 1 :=
      Verity.Core.Uint256.max_uint256_succ_eq_modulus.symm
    have hmm : Verity.Stdlib.Math.MAX_UINT256 = Verity.Core.MAX_UINT256 := rfl
    exact Verity.Core.Uint256.add_eq_of_lt (by omega)

theorem setStorage_inv {f : StorageSlot Verity.Core.Uint256} {v : Verity.Core.Uint256}
    {s st : ContractState} {u : Unit}
    (h : setStorage f v s = ContractResult.success u st) : st = s.writeSlot f.slot v := by
  simp [setStorage] at h
  exact h.symm

theorem managedContractValue_frame (ctx : Contracts.ExecutableCallContext) (s s1 : ContractState)
    (v : Verity.Core.Uint256)
    (h : IdleCDOCreditVault._managedContractValue ctx s = ContractResult.success v s1) : Frame s s1 := by
  unfold IdleCDOCreditVault._managedContractValue at h
  peel a sa ha
  obtain ⟨-, rfl⟩ := getStorageAddr_inv ha
  peel bal sb hb
  unfold IdleCDOCreditVault._contractTokenBalance at hb
  rw [bindM_success] at hb
  obtain ⟨self, sself, hself, hb⟩ := hb
  have := contractAddress_inv hself
  subst this
  rw [bindM_success] at hb
  obtain ⟨w, sw, hw, hb⟩ := hb
  have hfw := staticCall_frame _ _ _ _ _ _ _ _ _ hw
  rw [pure_success] at hb
  obtain ⟨-, rfl⟩ := hb
  peel fe sfe hfe
  obtain ⟨-, rfl⟩ := getStorage_inv hfe
  split at h
  · peel n sn hn
    rw [subU_success] at hn
    obtain ⟨-, rfl⟩ := hn
    rw [pure_success] at h
    obtain ⟨-, rfl⟩ := h
    exact hfw
  · rw [pure_success] at h
    obtain ⟨-, rfl⟩ := h
    exact hfw

/-- `_strategyEpochNumber strat` is a view hop into `Strategy.IdleCreditVault.epochNumber`
and changes only the call journal and returndata. -/
theorem strategyEpochNumber_frame {strat : Address} {s st : ContractState} {x : Verity.Core.Uint256}
    (h : IdleCDOCreditVault._strategyEpochNumber strat s = ContractResult.success x st) :
    Frame s st := by
  unfold IdleCDOCreditVault._strategyEpochNumber Contract.hopCallView at h
  by_cases hs : s.thisAddress = strat
  · simp [hs, Strategy.IdleCreditVault.epochNumber, Verity.bind, Bind.bind, Pure.pure, Verity.pure,
      getStorage] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨s.calls, [], by subst hs; rfl⟩
  · simp [hs, Strategy.IdleCreditVault.epochNumber, Verity.bind, Bind.bind, Pure.pure, Verity.pure,
      getStorage] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨_, _, rfl⟩

/-- `_calculateManagementFee` performs a view hop into `epochNumber` and pure arithmetic,
leaving storage unchanged up to a journal/returndata frame. -/
theorem calcFee_state {a b r : Verity.Core.Uint256} {st st' : ContractState}
    (hac : IdleCDOCreditVault._calculateManagementFee a b st = ContractResult.success r st') :
    Frame st st' := by
  unfold IdleCDOCreditVault._calculateManagementFee at hac
  rw [bindM_success] at hac
  obtain ⟨strat, s1, hs, hac⟩ := hac
  obtain ⟨-, rfl⟩ := getStorageAddr_inv hs
  rw [bindM_success] at hac
  obtain ⟨ep, s2, hep, hac⟩ := hac
  have hf := strategyEpochNumber_frame hep
  split at hac
  · rw [pure_success] at hac
    obtain ⟨-, rfl⟩ := hac
    exact hf
  · rw [bindM_success] at hac
    obtain ⟨_, s2', hu, hac⟩ := hac
    rw [pure_success] at hu
    obtain ⟨-, rfl⟩ := hu
    rw [bindM_success] at hac
    obtain ⟨mf, smf, hmf, hac⟩ := hac
    obtain ⟨-, rfl⟩ := getStorage_inv hmf
    rw [bindM_success] at hac
    obtain ⟨p1, sp1, hp1, hac⟩ := hac
    rw [mulU_success] at hp1
    obtain ⟨-, rfl⟩ := hp1
    rw [bindM_success] at hac
    obtain ⟨p2, sp2, hp2, hac⟩ := hac
    rw [mulU_success] at hp2
    obtain ⟨-, rfl⟩ := hp2
    rw [bindM_success] at hac
    obtain ⟨rr, srr, hrr, hac⟩ := hac
    rw [divU_success] at hrr
    obtain ⟨-, rfl⟩ := hrr
    rw [pure_success] at hac
    obtain ⟨-, rfl⟩ := hac
    exact hf

/-- Shape of a successful `_accrueManagementFee`: a journal/returndata frame
followed by the three writes (`pendingManagementFees`, `unclaimedFees`, then
`latestHarvestBlock`), where both fee accumulators advance by the same non-overflowing
`accruedFee`. -/
theorem accrue_shape (ctx : Contracts.ExecutableCallContext) (s s1 : ContractState)
    (h : IdleCDOCreditVault._accrueManagementFee ctx s = ContractResult.success () s1) :
    ∃ f p x y, Frame s f ∧
      s1 = ((f.writeSlot IdleCDOCreditVault.pendingManagementFees.slot p).writeSlot
        IdleCDOCreditVault.unclaimedFees.slot x).writeSlot
        IdleCDOCreditVault.latestHarvestBlock.slot y ∧
      (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val ≤ x.val ∧
      p.val = (s.readSlot IdleCDOCreditVault.pendingManagementFees.slot).val +
        (x.val - (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val) := by
  unfold IdleCDOCreditVault._accrueManagementFee at h
  peel nv snv hnv
  have hf1 := managedContractValue_frame ctx s snv nv hnv
  peel now snow hnow
  obtain ⟨e1, -⟩ := blockTimestamp_inv hnow
  subst e1
  peel lh slh hlh
  obtain ⟨-, e2⟩ := getStorage_inv hlh
  subst e2
  peel el sel hel
  rw [subU_success] at hel
  obtain ⟨-, e3⟩ := hel
  subst e3
  peel ac sac hac
  have hf2 := calcFee_state hac
  have hf : Frame s sac := frame_trans hf1 hf2
  peel pf spf hpf
  obtain ⟨hpfe, e4⟩ := getStorage_inv hpf
  subst e4
  peel np snp hnp
  rw [addU_success] at hnp
  obtain ⟨hnp_add, e5⟩ := hnp
  subst e5
  have hnp_val := safeAddU_some hnp_add
  peel u0 su0 hu0
  have e6 := setStorage_inv hu0
  subst e6
  peel uf suf huf
  obtain ⟨hufe, e7⟩ := getStorage_inv huf
  subst e7
  peel nf snf hnf
  rw [addU_success] at hnf
  obtain ⟨hnf_add, e8⟩ := hnf
  subst e8
  have hnf_val := safeAddU_some hnf_add
  peel u1 su1 hu1
  have e9 := setStorage_inv hu1
  subst e9
  have e10 := setStorage_inv h
  have hpf_eq : pf = s.readSlot IdleCDOCreditVault.pendingManagementFees.slot := by
    rw [hpfe]
    obtain ⟨_, _, rfl⟩ := hf
    rfl
  have huf_eq : uf = s.readSlot IdleCDOCreditVault.unclaimedFees.slot := by
    rw [hufe, ContractState.readSlot_writeSlot_other _ (by decide)]
    obtain ⟨_, _, rfl⟩ := hf
    rfl
  refine ⟨_, np, nf, now, hf, e10, ?_, ?_⟩
  · rw [← huf_eq, hnf_val]
    omega
  · rw [← hpf_eq, ← huf_eq, hnp_val, hnf_val]
    omega

theorem getContractValue_frame (ctx : Contracts.ExecutableCallContext) (s s1 : ContractState)
    (v : Verity.Core.Uint256)
    (h : IdleCDOCreditVault.getContractValue ctx s = ContractResult.success v s1) : Frame s s1 := by
  unfold IdleCDOCreditVault.getContractValue at h
  peel self sself hself
  have := contractAddress_inv hself
  subst this
  peel a sa ha
  obtain ⟨-, rfl⟩ := getStorageAddr_inv ha
  peel b1 sb1 hb1
  unfold IdleCDOCreditVault._erc20BalanceOf at hb1
  rw [bindM_success] at hb1
  obtain ⟨w1, sw1, hw1, hb1⟩ := hb1
  have hf1 := staticCall_frame _ _ _ _ _ _ _ _ _ hw1
  rw [pure_success] at hb1
  obtain ⟨-, rfl⟩ := hb1
  peel tk stk htk
  obtain ⟨-, rfl⟩ := getStorageAddr_inv htk
  peel b2 sb2 hb2
  unfold IdleCDOCreditVault._erc20BalanceOf at hb2
  rw [bindM_success] at hb2
  obtain ⟨w2, sw2, hw2, hb2⟩ := hb2
  have hf2 := staticCall_frame _ _ _ _ _ _ _ _ _ hw2
  rw [pure_success] at hb2
  obtain ⟨-, rfl⟩ := hb2
  peel uf suf huf
  obtain ⟨-, rfl⟩ := getStorage_inv huf
  peel gr sgr hgr
  rw [addU_success] at hgr
  obtain ⟨-, rfl⟩ := hgr
  peel vv svv hvv
  rw [subU_success] at hvv
  obtain ⟨-, rfl⟩ := hvv
  rw [pure_success] at h
  obtain ⟨-, rfl⟩ := h
  exact frame_trans hf1 hf2


theorem last_write {X Y : Verity.Core.Uint256} {z : Bool} {st s' : ContractState} {b : Bool}
    (h : (do
      setStorage IdleCDOCreditVault.priceAA X
      setStorage IdleCDOCreditVault.priceBB Y
      Pure.pure z : Contract Bool) st = ContractResult.success b s') :
    s'.readSlot IdleCDOCreditVault.priceAA.slot = X := by
  rw [bindM_success] at h
  obtain ⟨_, s1, h1, h⟩ := h
  have e1 := setStorage_inv h1
  subst e1
  rw [bindM_success] at h
  obtain ⟨_, s2, h2, h⟩ := h
  have e2 := setStorage_inv h2
  subst e2
  rw [pure_success] at h
  obtain ⟨-, rfl⟩ := h
  rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  exact ContractState.readSlot_writeSlot_same _ _ _

theorem revert_bind {K : Unit → Contract Bool} {st s' : ContractState} {b : Bool}
    (h : (Contracts.revertCustomError "Default" [] >>= K) st = ContractResult.success b s') : False := by
  rw [bindM_success] at h
  obtain ⟨_, _, h1, -⟩ := h
  simp [Contracts.revertCustomError, Verity.bind, Bind.bind, Verity.require] at h1


theorem frame_readSlot {a b : ContractState} (h : Frame a b) (n : Nat) : b.readSlot n = a.readSlot n := by
  obtain ⟨c, r, rfl⟩ := h
  rfl

theorem frame_readAddrSlot {a b : ContractState} (h : Frame a b) (n : Nat) :
    b.readAddrSlot n = a.readAddrSlot n := by
  obtain ⟨c, r, rfl⟩ := h
  rfl

theorem readAddrSlot_writeSlot' (s : ContractState) (n m : Nat) (v : Verity.Core.Uint256) :
    (s.writeSlot n v).readAddrSlot m = s.readAddrSlot m := by
  simp [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot]

set_option maxHeartbeats 2000000 in
/-- PRICE-1 (revised) on the generated accounting step, for every state and
every call context: under the named assumptions A-P1 (checkpoint coherence),
A-P2 (no unregistered NAV drop: the contract value the step observes, plus the
management fee this step accrues, is at least the saved NAV, and fits int256),
A-P3 (performance fee at most `FULL_ALLOC`, `lastNAVBB` in int256 range), a
successful `_updateAccounting` either keeps or raises the saved AA price, or
accrues a positive management fee. -/
theorem updateAccounting_priceAA_ge (ctx : Contracts.ExecutableCallContext) (s s' : ContractState)
    (b : Bool)
    (h : IdleCDOCreditVault._updateAccounting ctx s = ContractResult.success b s')
    (hsup : 0 < (supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val)
    (hck : (s.readSlot IdleCDOCreditVault.priceAA.slot).val *
        (supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val ≤
      (s.readSlot IdleCDOCreditVault.lastNAVAA.slot).val * 10 ^ 18)
    (hfee0 : (s.readSlot IdleCDOCreditVault.fee.slot).val ≤ 100000)
    (hbbw : (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val < 2 ^ 255)
    (hN : ∀ s1 s2 nav, IdleCDOCreditVault._accrueManagementFee ctx s = ContractResult.success () s1 →
      IdleCDOCreditVault.getContractValue ctx s1 = ContractResult.success nav s2 →
      nav.val < 2 ^ 255 ∧
      (s.readSlot IdleCDOCreditVault.lastNAVAA.slot).val + (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val ≤
        nav.val + ((s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
          (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val)) :
    (s.readSlot IdleCDOCreditVault.priceAA.slot).val ≤ (s'.readSlot IdleCDOCreditVault.priceAA.slot).val ∨
    ∃ s1, IdleCDOCreditVault._accrueManagementFee ctx s = ContractResult.success () s1 ∧
      0 < (s.readSlot IdleCDOCreditVault.pendingManagementFees.slot).val +
        ((s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
          (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val) := by
  unfold IdleCDOCreditVault._updateAccounting at h
  peel u s1 hu
  by_cases hacc : 0 < (s.readSlot IdleCDOCreditVault.pendingManagementFees.slot).val +
      ((s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
        (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val)
  · exact Or.inr ⟨s1, hu, hacc⟩
  have hNs := hN s1
  obtain ⟨f, p, x, y, hf, rfl, hxle, hpval⟩ := accrue_shape ctx s s1 hu
  have hs1_uf : ((((f.writeSlot IdleCDOCreditVault.pendingManagementFees.slot p).writeSlot
      IdleCDOCreditVault.unclaimedFees.slot x).writeSlot
      IdleCDOCreditVault.latestHarvestBlock.slot y).readSlot
      IdleCDOCreditVault.unclaimedFees.slot).val = x.val := by
    simp (disch := decide) only [ContractState.readSlot_writeSlot_other,
      ContractState.readSlot_writeSlot_same]
  rw [hs1_uf] at hacc
  have hpz : p.val = 0 := by omega
  have hp0 : p = 0 := Verity.Core.Uint256.ext hpz
  peel lA sA hlA
  obtain ⟨hlAe, rfl⟩ := getStorage_inv hlA
  peel lB sB hlB
  obtain ⟨hlBe, rfl⟩ := getStorage_inv hlB
  peel L sL hL
  rw [addU_success] at hL
  obtain ⟨hL1, rfl⟩ := hL
  have hLv := safeAddU_some hL1
  peel nav s2 hnav
  have hf2 := getContractValue_frame ctx _ _ _ hnav
  obtain ⟨hnavb, hNle⟩ := hNs _ _ hu hnav
  have hlA' : lA = s.readSlot IdleCDOCreditVault.lastNAVAA.slot := by
    rw [hlAe]; simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, readAddrSlot_writeSlot', frame_readAddrSlot hf]
  have hlB' : lB = s.readSlot IdleCDOCreditVault.lastNAVBB.slot := by
    rw [hlBe]; simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, readAddrSlot_writeSlot', frame_readAddrSlot hf]
  have hLle : L.val ≤ nav.val := by
    rw [hLv, hlA', hlB']
    rw [hs1_uf] at hNle
    omega
  have hzero : nav = 0 → (s.readSlot IdleCDOCreditVault.priceAA.slot).val = 0 := by
    intro hn
    have : nav.val = 0 := by rw [hn]; rfl
    have : (s.readSlot IdleCDOCreditVault.lastNAVAA.slot).val = 0 := by omega
    rw [this] at hck
    have hm : (s.readSlot IdleCDOCreditVault.priceAA.slot).val *
        (supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val = 0 := by omega
    rcases Nat.mul_eq_zero.mp hm with h0 | h0
    · exact h0
    · omega
  split at h
  · peel gain sg hg
    rw [subU_success] at hg
    obtain ⟨-, rfl⟩ := hg
    peel fa sfa hfa
    unfold IdleCDOCreditVault._performanceFee at hfa
    rw [bindM_success] at hfa
    obtain ⟨fe, sfe, hfe, hfa⟩ := hfa
    obtain ⟨-, rfl⟩ := getStorage_inv hfe
    rw [bindM_success] at hfa
    obtain ⟨fp, sfp, hfp, hfa⟩ := hfa
    rw [mulU_success] at hfp
    obtain ⟨-, rfl⟩ := hfp
    rw [bindM_success] at hfa
    obtain ⟨far, sfar, hfar, hfa⟩ := hfa
    rw [divU_success] at hfar
    obtain ⟨-, rfl⟩ := hfar
    rw [pure_success] at hfa
    obtain ⟨-, rfl⟩ := hfa
    peel uf suf huf
    obtain ⟨hufe, rfl⟩ := getStorage_inv huf
    peel nx snx hnx
    rw [addU_success] at hnx
    obtain ⟨-, rfl⟩ := hnx
    peel u4 s3 hu4
    have e3 := setStorage_inv hu4
    subst e3
    dsimp only at h
    peel pm spm hpm
    obtain ⟨hpme, rfl⟩ := getStorage_inv hpm
    have hpm0 : pm = 0 := by
      rw [hpme]
      simp (disch := decide) only [ContractState.readSlot_writeSlot_other,
        ContractState.readSlot_writeSlot_same, frame_readSlot hf2]
      exact hp0
    rw [hpm0] at h
    peel AA sAA hAA
    obtain ⟨hAAe, rfl⟩ := getStorageAddr_inv hAA
    peel BB sBB hBB
    obtain ⟨hBBe, rfl⟩ := getStorageAddr_inv hBB
    peel dA sdA hdA
    obtain ⟨pAA0, gAA⟩ := dA
    have hAAge : (s.readSlot IdleCDOCreditVault.priceAA.slot).val ≤ pAA0.val := by
      have hA := virtualPriceAux_ge_saved _ AA nav L lA pAA0 gAA sdA hdA hnavb hLle
        (by rw [hLv]; omega) (by simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2]; exact hfee0) (by simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2]; exact hbbw)
        (by rw [hAAe]; simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2, supplyOf_frame hf, supplyOf_frame hf2, supplyOf_writeSlot]; exact hsup)
        (by unfold savedPrice; rw [if_pos hAAe, hAAe]; simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2, supplyOf_frame hf, supplyOf_frame hf2, supplyOf_writeSlot]; rw [hlA']; exact hck)
      unfold savedPrice at hA
      rw [if_pos hAAe] at hA
      simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2] at hA
      exact hA
    dsimp only at h
    peel dB sdB hdB
    obtain ⟨pBB, gBB⟩ := dB
    dsimp only at h
    peel nA snA hnA
    peel u2 su2 hu2
    peel nB snB hnB
    peel u3 su3 hu3
    repeat' (first
      | (have hfin := last_write h; clear h)
      | (exfalso; exact revert_bind h)
      | split at h
      | (rw [bindM_success] at h; obtain ⟨_, _, _, h⟩ := h))
    all_goals (left; rw [hfin]; try simp only [beq_iff_eq] at *)
    all_goals first
      | exact hAAge
      | (rw [hzero (by assumption)]; simp)
  · peelu
    dsimp only at h
    peel pm spm hpm
    obtain ⟨hpme, rfl⟩ := getStorage_inv hpm
    have hpm0 : pm = 0 := by
      rw [hpme]
      simp (disch := decide) only [ContractState.readSlot_writeSlot_other,
        ContractState.readSlot_writeSlot_same, frame_readSlot hf2]
      exact hp0
    rw [hpm0] at h
    peel AA sAA hAA
    obtain ⟨hAAe, rfl⟩ := getStorageAddr_inv hAA
    peel BB sBB hBB
    obtain ⟨hBBe, rfl⟩ := getStorageAddr_inv hBB
    peel dA sdA hdA
    obtain ⟨pAA0, gAA⟩ := dA
    have hAAge : (s.readSlot IdleCDOCreditVault.priceAA.slot).val ≤ pAA0.val := by
      have hA := virtualPriceAux_ge_saved _ AA nav L lA pAA0 gAA sdA hdA hnavb hLle
        (by rw [hLv]; omega) (by simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2]; exact hfee0) (by simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2]; exact hbbw)
        (by rw [hAAe]; simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2, supplyOf_frame hf, supplyOf_frame hf2, supplyOf_writeSlot]; exact hsup)
        (by unfold savedPrice; rw [if_pos hAAe, hAAe]; simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2, supplyOf_frame hf, supplyOf_frame hf2, supplyOf_writeSlot]; rw [hlA']; exact hck)
      unfold savedPrice at hA
      rw [if_pos hAAe] at hA
      simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2] at hA
      exact hA
    dsimp only at h
    peel dB sdB hdB
    obtain ⟨pBB, gBB⟩ := dB
    dsimp only at h
    peel nA snA hnA
    peel u2 su2 hu2
    peel nB snB hnB
    peel u3 su3 hu3
    repeat' (first
      | (have hfin := last_write h; clear h)
      | (exfalso; exact revert_bind h)
      | split at h
      | (rw [bindM_success] at h; obtain ⟨_, _, _, h⟩ := h))
    all_goals (left; rw [hfin]; try simp only [beq_iff_eq] at *)
    all_goals first
      | exact hAAge
      | (rw [hzero (by assumption)]; simp)

set_option maxHeartbeats 2000000 in
/-- The same statement for the accounting step of the DEPLOYED contract.
`IdleCDOEpochVariant` does not override `_updateAccounting`, but it does
override `_emergencyShutdown` (source L1063-1071: pause, clear the withdraw
flags, set `skipDefaultCheck`), which the shutdown branch of the accounting
step calls, so the child's `_updateAccounting` is a genuinely different
program from the parent's and the parent's theorem does not transport to it.
Every other constant the two bodies mention is shared (`_accrueManagementFee`,
`getContractValue`, `_virtualPriceAux`, and the storage slots), which is what
the leaf rewrites below establish; the proof script is then the parent's, with
the extra shutdown-path writes peeled by the same generic loop.  None of them
touches `priceAA`. -/
theorem epochUpdateAccounting_priceAA_ge (ctx : Contracts.ExecutableCallContext) (s s' : ContractState)
    (b : Bool)
    (h : IdleCDOEpochVariant._updateAccounting ctx s = ContractResult.success b s')
    (hsup : 0 < (supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val)
    (hck : (s.readSlot IdleCDOCreditVault.priceAA.slot).val *
        (supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val ≤
      (s.readSlot IdleCDOCreditVault.lastNAVAA.slot).val * 10 ^ 18)
    (hfee0 : (s.readSlot IdleCDOCreditVault.fee.slot).val ≤ 100000)
    (hbbw : (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val < 2 ^ 255)
    (hN : ∀ s1 s2 nav, IdleCDOCreditVault._accrueManagementFee ctx s = ContractResult.success () s1 →
      IdleCDOCreditVault.getContractValue ctx s1 = ContractResult.success nav s2 →
      nav.val < 2 ^ 255 ∧
      (s.readSlot IdleCDOCreditVault.lastNAVAA.slot).val + (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val ≤
        nav.val + ((s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
          (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val)) :
    (s.readSlot IdleCDOCreditVault.priceAA.slot).val ≤ (s'.readSlot IdleCDOCreditVault.priceAA.slot).val ∨
    ∃ s1, IdleCDOCreditVault._accrueManagementFee ctx s = ContractResult.success () s1 ∧
      0 < (s.readSlot IdleCDOCreditVault.pendingManagementFees.slot).val +
        ((s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
          (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val) := by
  unfold IdleCDOEpochVariant._updateAccounting at h
  have eAcc : ∀ c, IdleCDOEpochVariant._accrueManagementFee c =
      IdleCDOCreditVault._accrueManagementFee c := fun _ => rfl
  have eGcv : ∀ c, IdleCDOEpochVariant.getContractValue c =
      IdleCDOCreditVault.getContractValue c := fun _ => rfl
  have ePfe : ∀ g, IdleCDOEpochVariant._performanceFee g =
      IdleCDOCreditVault._performanceFee g := fun _ => rfl
  have eVpa : ∀ a b d e f, IdleCDOEpochVariant._virtualPriceAux a b d e f =
      IdleCDOCreditVault._virtualPriceAux a b d e f := fun _ _ _ _ _ => rfl
  have eAA : IdleCDOEpochVariant.AATranche = IdleCDOCreditVault.AATranche := rfl
  have eBB : IdleCDOEpochVariant.BBTranche = IdleCDOCreditVault.BBTranche := rfl
  have eFA : IdleCDOEpochVariant.FULL_ALLOC = IdleCDOCreditVault.FULL_ALLOC := rfl
  have eFee : IdleCDOEpochVariant.fee = IdleCDOCreditVault.fee := rfl
  have eNA : IdleCDOEpochVariant.lastNAVAA = IdleCDOCreditVault.lastNAVAA := rfl
  have eNB : IdleCDOEpochVariant.lastNAVBB = IdleCDOCreditVault.lastNAVBB := rfl
  have ePA : IdleCDOEpochVariant.priceAA = IdleCDOCreditVault.priceAA := rfl
  have ePB : IdleCDOEpochVariant.priceBB = IdleCDOCreditVault.priceBB := rfl
  have ePm : IdleCDOEpochVariant.pendingManagementFees = IdleCDOCreditVault.pendingManagementFees := rfl
  have eSk : IdleCDOEpochVariant.skipDefaultCheck = IdleCDOCreditVault.skipDefaultCheck := rfl
  have eSp : IdleCDOEpochVariant.trancheAPRSplitRatio =
      IdleCDOCreditVault.trancheAPRSplitRatio := rfl
  have eUf : IdleCDOEpochVariant.unclaimedFees = IdleCDOCreditVault.unclaimedFees := rfl
  simp (config := { zeta := false, zetaDelta := false, maxSteps := 4000000 }) only
    [eAcc, eGcv, ePfe, eVpa, eAA, eBB, eFA, eFee, eNA, eNB, ePA, ePB, ePm, eSk, eSp, eUf] at h
  peel u s1 hu
  by_cases hacc : 0 < (s.readSlot IdleCDOCreditVault.pendingManagementFees.slot).val +
      ((s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
        (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val)
  · exact Or.inr ⟨s1, hu, hacc⟩
  have hNs := hN s1
  obtain ⟨f, p, x, y, hf, rfl, hxle, hpval⟩ := accrue_shape ctx s s1 hu
  have hs1_uf : ((((f.writeSlot IdleCDOCreditVault.pendingManagementFees.slot p).writeSlot
      IdleCDOCreditVault.unclaimedFees.slot x).writeSlot
      IdleCDOCreditVault.latestHarvestBlock.slot y).readSlot
      IdleCDOCreditVault.unclaimedFees.slot).val = x.val := by
    simp (disch := decide) only [ContractState.readSlot_writeSlot_other,
      ContractState.readSlot_writeSlot_same]
  rw [hs1_uf] at hacc
  have hpz : p.val = 0 := by omega
  have hp0 : p = 0 := Verity.Core.Uint256.ext hpz
  peel lA sA hlA
  obtain ⟨hlAe, rfl⟩ := getStorage_inv hlA
  peel lB sB hlB
  obtain ⟨hlBe, rfl⟩ := getStorage_inv hlB
  peel L sL hL
  rw [addU_success] at hL
  obtain ⟨hL1, rfl⟩ := hL
  have hLv := safeAddU_some hL1
  peel nav s2 hnav
  have hf2 := getContractValue_frame ctx _ _ _ hnav
  obtain ⟨hnavb, hNle⟩ := hNs _ _ hu hnav
  have hlA' : lA = s.readSlot IdleCDOCreditVault.lastNAVAA.slot := by
    rw [hlAe]; simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, readAddrSlot_writeSlot', frame_readAddrSlot hf]
  have hlB' : lB = s.readSlot IdleCDOCreditVault.lastNAVBB.slot := by
    rw [hlBe]; simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, readAddrSlot_writeSlot', frame_readAddrSlot hf]
  have hLle : L.val ≤ nav.val := by
    rw [hLv, hlA', hlB']
    rw [hs1_uf] at hNle
    omega
  have hzero : nav = 0 → (s.readSlot IdleCDOCreditVault.priceAA.slot).val = 0 := by
    intro hn
    have : nav.val = 0 := by rw [hn]; rfl
    have : (s.readSlot IdleCDOCreditVault.lastNAVAA.slot).val = 0 := by omega
    rw [this] at hck
    have hm : (s.readSlot IdleCDOCreditVault.priceAA.slot).val *
        (supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val = 0 := by omega
    rcases Nat.mul_eq_zero.mp hm with h0 | h0
    · exact h0
    · omega
  split at h
  · peel gain sg hg
    rw [subU_success] at hg
    obtain ⟨-, rfl⟩ := hg
    peel fa sfa hfa
    unfold IdleCDOCreditVault._performanceFee at hfa
    rw [bindM_success] at hfa
    obtain ⟨fe, sfe, hfe, hfa⟩ := hfa
    obtain ⟨-, rfl⟩ := getStorage_inv hfe
    rw [bindM_success] at hfa
    obtain ⟨fp, sfp, hfp, hfa⟩ := hfa
    rw [mulU_success] at hfp
    obtain ⟨-, rfl⟩ := hfp
    rw [bindM_success] at hfa
    obtain ⟨far, sfar, hfar, hfa⟩ := hfa
    rw [divU_success] at hfar
    obtain ⟨-, rfl⟩ := hfar
    rw [pure_success] at hfa
    obtain ⟨-, rfl⟩ := hfa
    peel uf suf huf
    obtain ⟨hufe, rfl⟩ := getStorage_inv huf
    peel nx snx hnx
    rw [addU_success] at hnx
    obtain ⟨-, rfl⟩ := hnx
    peel u4 s3 hu4
    have e3 := setStorage_inv hu4
    subst e3
    dsimp only at h
    peel pm spm hpm
    obtain ⟨hpme, rfl⟩ := getStorage_inv hpm
    have hpm0 : pm = 0 := by
      rw [hpme]
      simp (disch := decide) only [ContractState.readSlot_writeSlot_other,
        ContractState.readSlot_writeSlot_same, frame_readSlot hf2]
      exact hp0
    rw [hpm0] at h
    peel AA sAA hAA
    obtain ⟨hAAe, rfl⟩ := getStorageAddr_inv hAA
    peel BB sBB hBB
    obtain ⟨hBBe, rfl⟩ := getStorageAddr_inv hBB
    peel dA sdA hdA
    obtain ⟨pAA0, gAA⟩ := dA
    have hAAge : (s.readSlot IdleCDOCreditVault.priceAA.slot).val ≤ pAA0.val := by
      have hA := virtualPriceAux_ge_saved _ AA nav L lA pAA0 gAA sdA hdA hnavb hLle
        (by rw [hLv]; omega) (by simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2]; exact hfee0) (by simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2]; exact hbbw)
        (by rw [hAAe]; simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2, supplyOf_frame hf, supplyOf_frame hf2, supplyOf_writeSlot]; exact hsup)
        (by unfold savedPrice; rw [if_pos hAAe, hAAe]; simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2, supplyOf_frame hf, supplyOf_frame hf2, supplyOf_writeSlot]; rw [hlA']; exact hck)
      unfold savedPrice at hA
      rw [if_pos hAAe] at hA
      simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2] at hA
      exact hA
    dsimp only at h
    peel dB sdB hdB
    obtain ⟨pBB, gBB⟩ := dB
    dsimp only at h
    peel nA snA hnA
    peel u2 su2 hu2
    peel nB snB hnB
    peel u3 su3 hu3
    repeat' (first
      | (have hfin := last_write h; clear h)
      | (exfalso; exact revert_bind h)
      | split at h
      | (rw [bindM_success] at h; obtain ⟨_, _, _, h⟩ := h))
    all_goals (left; rw [hfin]; try simp only [beq_iff_eq] at *)
    all_goals first
      | exact hAAge
      | (rw [hzero (by assumption)]; simp)
  · peelu
    dsimp only at h
    peel pm spm hpm
    obtain ⟨hpme, rfl⟩ := getStorage_inv hpm
    have hpm0 : pm = 0 := by
      rw [hpme]
      simp (disch := decide) only [ContractState.readSlot_writeSlot_other,
        ContractState.readSlot_writeSlot_same, frame_readSlot hf2]
      exact hp0
    rw [hpm0] at h
    peel AA sAA hAA
    obtain ⟨hAAe, rfl⟩ := getStorageAddr_inv hAA
    peel BB sBB hBB
    obtain ⟨hBBe, rfl⟩ := getStorageAddr_inv hBB
    peel dA sdA hdA
    obtain ⟨pAA0, gAA⟩ := dA
    have hAAge : (s.readSlot IdleCDOCreditVault.priceAA.slot).val ≤ pAA0.val := by
      have hA := virtualPriceAux_ge_saved _ AA nav L lA pAA0 gAA sdA hdA hnavb hLle
        (by rw [hLv]; omega) (by simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2]; exact hfee0) (by simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2]; exact hbbw)
        (by rw [hAAe]; simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2, supplyOf_frame hf, supplyOf_frame hf2, supplyOf_writeSlot]; exact hsup)
        (by unfold savedPrice; rw [if_pos hAAe, hAAe]; simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2, supplyOf_frame hf, supplyOf_frame hf2, supplyOf_writeSlot]; rw [hlA']; exact hck)
      unfold savedPrice at hA
      rw [if_pos hAAe] at hA
      simp (disch := decide) only [ContractState.readSlot_writeSlot_other, frame_readSlot hf, frame_readSlot hf2, readAddrSlot_writeSlot', frame_readAddrSlot hf, frame_readAddrSlot hf2] at hA
      exact hA
    dsimp only at h
    peel dB sdB hdB
    obtain ⟨pBB, gBB⟩ := dB
    dsimp only at h
    peel nA snA hnA
    peel u2 su2 hu2
    peel nB snB hnB
    peel u3 su3 hu3
    repeat' (first
      | (have hfin := last_write h; clear h)
      | (exfalso; exact revert_bind h)
      | split at h
      | (rw [bindM_success] at h; obtain ⟨_, _, _, h⟩ := h))
    all_goals (left; rw [hfin]; try simp only [beq_iff_eq] at *)
    all_goals first
      | exact hAAge
      | (rw [hzero (by assumption)]; simp)

/-! ### Instantiation of the revised PRICE-1 predicate -/

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- A-P1 (checkpoint coherence) and A-P3 (parameter and word bounds): the
state-shape half of the named assumptions, for the faithful deployment context
`Price1.ctx`.  Split out from A-P2 so that the entry-point closure below can
require it on every arm while A-P2 is required only on the arms whose proof
actually uses it. -/
def PriceBounds (s : ContractState) : Prop :=
  0 < (supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val ∧
  (s.readSlot IdleCDOCreditVault.priceAA.slot).val *
      (supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val ≤
    (s.readSlot IdleCDOCreditVault.lastNAVAA.slot).val * 10 ^ 18 ∧
  (s.readSlot IdleCDOCreditVault.fee.slot).val ≤ 100000 ∧
  (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val < 2 ^ 255

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- A-P2 alone: no unregistered NAV drop observed by an accounting step
started from `s`.  A registered loss or a default write-down is exactly what
violates it, which is why the exceptional arms of the entry-point closure must
not carry it. -/
def NoUnregisteredNavDrop (s : ContractState) : Prop :=
  ∀ s1 s2 nav, IdleCDOCreditVault._accrueManagementFee ctx s = ContractResult.success () s1 →
    IdleCDOCreditVault.getContractValue ctx s1 = ContractResult.success nav s2 →
    nav.val < 2 ^ 255 ∧
    (s.readSlot IdleCDOCreditVault.lastNAVAA.slot).val + (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val ≤
      nav.val + ((s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
        (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val)

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- The named assumptions A-P1 (coherence), A-P3 (bounds) and A-P2 (no
unregistered NAV drop observed by the step), for the faithful deployment
context `Price1.ctx`.  Unchanged in content; only the grouping is new. -/
def PriceAssumptions (s : ContractState) : Prop :=
  PriceBounds s ∧ NoUnregisteredNavDrop s

theorem run_success {α : Type} {c : Contract α} {s s' : ContractState} {a : α}
    (h : c.run s = ContractResult.success a s') : c s = ContractResult.success a s' := by
  unfold Contract.run at h
  cases hc : c s <;> simp_all

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- PRICE-1 (revised statement) on the generated accounting step, under the
named assumptions: a strict reduction of the saved AA price is a
management-fee accrual. -/
theorem price1_revised_under_assumptions :
    ParetoCreditVault.Audit.Spec.PricePreservationWithFees stepUpdateAccounting
      (fun s => initializedNonemptyAA s ∧ PriceAssumptions s) priceAAOf
      noLossInStep noDefaultInStep managementFeeAccrualInStep := by
  intro s s' hstep hdom hlt
  obtain ⟨b, hrun⟩ := hstep
  obtain ⟨-, ⟨h0, h1, h2, h3⟩, h4⟩ := hdom
  rcases updateAccounting_priceAA_ge ctx s s' b (run_success hrun) h0 h1 h2 h3 h4 with hge | ⟨s1, hacc, hlt'⟩
  · exact absurd hge (Nat.not_le.mpr hlt)
  · right; right
    show 0 < managementFeeAccruedOf s
    unfold managementFeeAccruedOf
    simp only [Contract.run, hacc]
    dsimp only [unclaimedFeesOf, pendingManagementFeesOf]
    omega

/-! ### The public accounting entry point (composite)

The arm above is the INTERNAL `_updateAccounting`.  The deployed contract
exposes accounting through `IdleCDOEpochVariant.updateAccounting` (source
L157-161), which is a composite: the owner/guardian guard, the inlined
`_skimDonatedAssets` (L794-796), then `_forceUpdateAccounting` -
`skipDefaultCheck := 1`, the accounting step, and a conditional restore of
that word.  The lemmas below factor a successful composite run through its
inner accounting step and show that neither the prefix nor the suffix changes
any scalar storage word of the CDO.

The skim is a real interaction, not a stub: `IERC20Detailed.transfer` is a
bound link, so it lowers to `Contract.hopCall token (Tokens.ERC20.transfer ..)`
and does move underlying tokens in the token contract's own world.  What it
cannot do is change the CDO's scalar slots, because the hop parks them under
`StorageKey.contractSlot` and the ERC-20 body writes only its `_balances`
mapping channel (`erc20_transfer_nonMap`).  It does change the NAV the inner
accounting step observes, which is exactly why A-P2 is imposed on the state
that step starts from (`compositeEntry`) and not on the caller's pre-state.
-/

/-- Agreement on every scalar storage word of the executing contract.  Weaker
than `Frame`: the skim changes the token contract's mapping channel. -/
abbrev SlotAgree (s t : ContractState) : Prop := ∀ n, t.readSlot n = s.readSlot n

theorem slotAgree_refl (s : ContractState) : SlotAgree s s := fun _ => rfl

theorem slotAgree_trans {a b c : ContractState} (h1 : SlotAgree a b) (h2 : SlotAgree b c) :
    SlotAgree a c := fun n => (h2 n).trans (h1 n)

theorem frame_slotAgree {a b : ContractState} (h : Frame a b) : SlotAgree a b :=
  fun n => frame_readSlot h n

theorem require_inv {b : Bool} {msg : String} {s st : ContractState} {u : Unit}
    (h : Verity.require b msg s = ContractResult.success u st) : st = s := by
  unfold Verity.require at h
  split at h
  · simp only [ContractResult.success.injEq] at h
    exact h.2.symm
  · exact absurd h (by simp)

theorem setMapping_nonMap {f : StorageSlot (Address → Verity.Core.Uint256)} {k : Address}
    {v : Verity.Core.Uint256} {s st : ContractState} {u : Unit}
    (h : Verity.setMapping f k v s = ContractResult.success u st) (key : StorageKey)
    (hk : ∀ n a, key ≠ .map n a) : st.storageWords key = s.storageWords key := by
  simp only [Verity.setMapping, ContractResult.success.injEq] at h
  obtain ⟨-, rfl⟩ := h
  simp only [ContractState.writeMap]
  rw [if_neg]
  simp only [beq_iff_eq]
  exact hk _ _

theorem getMapping_inv {f : StorageSlot (Address → Verity.Core.Uint256)} {k : Address}
    {s st : ContractState} {x : Verity.Core.Uint256}
    (h : Verity.getMapping f k s = ContractResult.success x st) : st = s := by
  simp only [Verity.getMapping, ContractResult.success.injEq] at h
  exact h.2.symm

/-- The generated `Tokens.ERC20.transfer` writes only its `_balances` mapping
channel: every other storage key - in particular every `.slot` and every
`.contractSlot` word - is unchanged. -/
theorem erc20_transfer_nonMap (dst : Address) (amt : Verity.Core.Uint256)
    (s s' : ContractState) (v : Bool)
    (h : Tokens.ERC20.transfer dst amt s = ContractResult.success v s')
    (key : StorageKey) (hk : ∀ n a, key ≠ .map n a) :
    s'.storageWords key = s.storageWords key := by
  unfold Tokens.ERC20.transfer at h
  rw [bindM_success] at h
  obtain ⟨o, s1, h1, h⟩ := h
  simp only [Verity.msgSender, ContractResult.success.injEq] at h1
  rw [← h1.2] at h
  rw [bindM_success] at h
  obtain ⟨un, s2, h2, h⟩ := h
  rw [pure_success] at h
  rw [← h.2]
  unfold Tokens.ERC20._transfer Tokens.ERC20._beforeTokenTransfer
    Tokens.ERC20._afterTokenTransfer at h2
  rw [bindM_success] at h2
  obtain ⟨u1, t1, r1, h2⟩ := h2
  rw [require_inv r1] at h2
  rw [bindM_success] at h2
  obtain ⟨u2, t2, r2, h2⟩ := h2
  rw [require_inv r2] at h2
  rw [bindM_success] at h2
  obtain ⟨u3, t3, r3, h2⟩ := h2
  rw [pure_success] at r3
  rw [← r3.2] at h2
  rw [bindM_success] at h2
  obtain ⟨fb, t4, r4, h2⟩ := h2
  rw [getMapping_inv r4] at h2
  rw [bindM_success] at h2
  obtain ⟨u5, t5, r5, h2⟩ := h2
  rw [require_inv r5] at h2
  rw [bindM_success] at h2
  obtain ⟨u6, t6, r6, h2⟩ := h2
  have e6 := setMapping_nonMap r6 key hk
  rw [bindM_success] at h2
  obtain ⟨tb, t7, r7, h2⟩ := h2
  rw [getMapping_inv r7] at h2
  rw [bindM_success] at h2
  obtain ⟨u8, t8, r8, h2⟩ := h2
  have e8 := setMapping_nonMap r8 key hk
  rw [bindM_success] at h2
  obtain ⟨u9, t9, r9, h2⟩ := h2
  have e9 : t9.storageWords key = t8.storageWords key := by
    simp only [Contracts.emit, Verity.bind, Bind.bind, Pure.pure, Verity.pure,
      Contracts.EventArg.toWord, List.mapM, List.mapM.loop, Verity.emitEvent,
      ContractResult.success.injEq] at r9
    rw [← r9.2]
  rw [pure_success] at h2
  rw [← h2.2, e9, e8, e6]

/-- A CALL-shaped hop into the generated ERC-20 leaves every scalar slot of
the caller unchanged: the hop parks them under `.contractSlot`, and the
callee's only writes are in its `_balances` mapping channel. -/
theorem hopCall_erc20_transfer_slotAgree (callee dst : Address) (amt : Verity.Core.Uint256)
    (s s' : ContractState) (v : Bool)
    (h : Contract.hopCall callee (Tokens.ERC20.transfer dst amt) s =
      ContractResult.success v s') : SlotAgree s s' := by
  intro n
  unfold Contract.hopCall at h
  split at h
  · unfold Contract.selfCall at h
    dsimp only at h
    split at h
    · rename_i r hr
      simp only [ContractResult.success.injEq] at h
      rw [← h.2]
      show r.storageWords (.slot n) = _
      rw [erc20_transfer_nonMap _ _ _ _ _ hr _ (by intro m a; exact StorageKey.noConfusion)]
      rfl
    · exact absurd h (by simp)
  · split at h
    · rename_i r hr
      simp only [ContractResult.success.injEq] at h
      rw [← h.2]
      have e1 : (ContractState.exitHop s r s.thisAddress callee).readSlot n =
          r.storageWords (.contractSlot s.thisAddress.toNat n) := rfl
      have e2 : (ContractState.enterHop s s.thisAddress callee).storageWords
            (.contractSlot s.thisAddress.toNat n) = s.storageWords (.slot n) :=
        ContractState.switchSlotWorld_contractSlot_park s s.thisAddress.toNat callee.toNat n
      rw [e1, erc20_transfer_nonMap _ _ _ _ _ hr _ (by intro m a; exact StorageKey.noConfusion), e2]
      rfl
    · exact absurd h (by simp)

/-- Agreement on every word `PriceBounds` reads: the executing address, every
scalar slot, every address slot, and every tranche token's total supply
(`supplyOf`).  Stronger than `SlotAgree`: it also covers the tranche tokens'
namespaced worlds, which the real tranche dispatch (Verity PR #2458) reads. -/
def PriceView (s t : ContractState) : Prop :=
  t.thisAddress = s.thisAddress ∧ SlotAgree s t ∧
  (∀ n, t.readAddrSlot n = s.readAddrSlot n) ∧ (∀ a, supplyOf t a = supplyOf s a)

theorem priceView_refl (s : ContractState) : PriceView s s :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem priceView_trans {a b c : ContractState} (h1 : PriceView a b) (h2 : PriceView b c) :
    PriceView a c :=
  ⟨h2.1.trans h1.1, fun n => (h2.2.1 n).trans (h1.2.1 n),
    fun n => (h2.2.2.1 n).trans (h1.2.2.1 n), fun x => (h2.2.2.2 x).trans (h1.2.2.2 x)⟩

theorem frame_priceView {a b : ContractState} (h : Frame a b) : PriceView a b := by
  obtain ⟨c, r, rfl⟩ := h
  exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A CALL-shaped hop into the generated ERC-20 `transfer` preserves the
caller's view: its scalar and address slots, and the total supply of every
tranche token (the ERC-20 body writes only its `_balances` mapping channel, so
no `.slot`/`.contractSlot`/`.addr` word moves, whichever contract the hop
targets). -/
theorem hopCall_erc20_transfer_priceView (callee dst : Address) (amt : Verity.Core.Uint256)
    (s s' : ContractState) (v : Bool)
    (h : Contract.hopCall callee (Tokens.ERC20.transfer dst amt) s =
      ContractResult.success v s') : PriceView s s' := by
  have hsa := hopCall_erc20_transfer_slotAgree callee dst amt s s' v h
  unfold Contract.hopCall at h
  split at h
  · unfold Contract.selfCall at h
    dsimp only at h
    split at h
    · rename_i r hr
      simp only [ContractResult.success.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have E := fun key hk => erc20_transfer_nonMap _ _ _ _ _ hr key hk
      refine ⟨rfl, hsa, ?_, ?_⟩
      · intro n
        show wordToAddress (r.storageWords (.addr n)) = wordToAddress (s.storageWords (.addr n))
        rw [E _ (by intro m a; exact StorageKey.noConfusion)]
      · intro a
        refine supplyOf_congr a rfl (hsa _) (fun _ => ?_)
        show r.storageWords _ = s.storageWords _
        rw [E _ (by intro m a; exact StorageKey.noConfusion)]
    · exact absurd h (by simp)
  · split at h
    · rename_i r hr
      simp only [ContractResult.success.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have E := fun key hk => erc20_transfer_nonMap _ _ _ _ _ hr key hk
      refine ⟨rfl, hsa, ?_, ?_⟩
      · intro n
        show wordToAddress ((s.exitHop r s.thisAddress callee).storageWords (.addr n)) =
          wordToAddress (s.storageWords (.addr n))
        rw [ContractState.exitHop_storageWords_plainNonSlot _ _ _ _ _ rfl,
          E _ (by intro m a; exact StorageKey.noConfusion),
          ContractState.enterHop_scoped_caller _ _ _ _ rfl]
      · intro a
        refine supplyOf_congr a rfl (hsa _) (fun hta => ?_)
        · by_cases hac : a = callee
          · subst hac
            rw [ContractState.exitHop_contractSlot_callee, E _ (by intro m a; exact StorageKey.noConfusion)]
            rfl
          · have h1 : a.toNat ≠ callee.toNat := fun he => hac (Verity.Core.Address.ext he)
            have h2 : a.toNat ≠ s.thisAddress.toNat := fun he => hta (Verity.Core.Address.ext he).symm
            rw [show (s.exitHop r s.thisAddress callee).storageWords =
              (r.switchSlotWorld callee.toNat s.thisAddress.toNat).storageWords from rfl]
            rw [ContractState.switchSlotWorld_contractSlot_other _ _ _ _ _ h1,
              E _ (by intro m a; exact StorageKey.noConfusion)]
            exact ContractState.switchSlotWorld_contractSlot_other s s.thisAddress.toNat callee.toNat _ _ h2
    · exact absurd h (by simp)

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- The owner/guardian guard is a pure read: on the success path it preserves
the state. -/
theorem checkOnlyOwnerOrGuardian_inv {s st : ContractState} {u : Unit}
    (h : IdleCDOCreditVault._checkOnlyOwnerOrGuardian s = ContractResult.success u st) :
    st = s := by
  unfold IdleCDOCreditVault._checkOnlyOwnerOrGuardian at h
  rw [bindM_success] at h
  obtain ⟨sender, s1, h1, h⟩ := h
  simp only [Verity.msgSender, ContractResult.success.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  rw [bindM_success] at h
  obtain ⟨g, s2, h2, h⟩ := h
  obtain ⟨-, rfl⟩ := getStorageAddr_inv h2
  rw [bindM_success] at h
  obtain ⟨o, s3, h3, h⟩ := h
  unfold IdleCDOCreditVault.owner at h3
  rw [bindM_success] at h3
  obtain ⟨o', s4, h4, h3⟩ := h3
  obtain ⟨-, rfl⟩ := getStorageAddr_inv h4
  rw [pure_success] at h3
  obtain ⟨-, rfl⟩ := h3
  unfold IdleCDOCreditVault._checkNotAuthorized at h
  split at h
  · exact absurd h (by simp [Contracts.revertCustomError, Verity.bind, Bind.bind,
      Verity.require, Pure.pure, Verity.pure])
  · rw [pure_success] at h
    obtain ⟨-, rfl⟩ := h
    rfl

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- The deployed public accounting entry point (source L157-161). -/
abbrev publicUpdateAccountingStep (s s' : ContractState) : Prop :=
  (IdleCDOEpochVariant.updateAccounting ctx).run s = ContractResult.success () s'

theorem epoch_checkOnlyOwnerOrGuardian_inv {s st : ContractState} {u : Unit}
    (h : IdleCDOEpochVariant._checkOnlyOwnerOrGuardian s = ContractResult.success u st) :
    st = s :=
  checkOnlyOwnerOrGuardian_inv h

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- The balance read of the skim is a static external call: it changes only
the call journal and the returndata. -/
theorem contractTokenBalance_slotAgree {tk : Address} {s st : ContractState}
    {bal : Verity.Core.Uint256}
    (h : IdleCDOEpochVariant._contractTokenBalance ctx tk s = ContractResult.success bal st) :
    SlotAgree s st := by
  unfold IdleCDOEpochVariant._contractTokenBalance at h
  rw [bindM_success] at h
  obtain ⟨self, s1, h1, h⟩ := h
  rw [contractAddress_inv h1] at h
  rw [bindM_success] at h
  obtain ⟨w, s2, h2, h⟩ := h
  have hf := frame_slotAgree (staticCall_frame _ _ _ _ _ _ _ _ _ h2)
  rw [pure_success] at h
  rw [← h.2]
  exact hf

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- The donation skim itself: either a no-op (zero amount) or a CALL-shaped
hop into the generated ERC-20.  It moves underlying tokens in the token
contract's own world, but changes no scalar slot of the CDO. -/
theorem transferUnderlyings_slotAgree {fr : Address} {bal : Verity.Core.Uint256}
    {s st : ContractState} {u : Unit}
    (h : IdleCDOEpochVariant._transferUnderlyings ctx fr bal s = ContractResult.success u st) :
    SlotAgree s st := by
  unfold IdleCDOEpochVariant._transferUnderlyings at h
  split at h
  · rw [pure_success] at h
    rw [← h.2]
    exact slotAgree_refl _
  · rw [bindM_success] at h
    obtain ⟨tok, s1, h1, h⟩ := h
    rw [(getStorageAddr_inv h1).2] at h
    unfold IdleCDOEpochVariant._safeTransfer at h
    rw [bindM_success] at h
    obtain ⟨ok, s2, h2, h⟩ := h
    have hf := hopCall_erc20_transfer_slotAgree _ _ _ _ _ _ h2
    rw [require_inv h]
    exact hf

open ParetoCreditVault.Audit.Verity.Source.Price1 in
theorem contractTokenBalance_priceView {tk : Address} {s st : ContractState}
    {bal : Verity.Core.Uint256}
    (h : IdleCDOEpochVariant._contractTokenBalance ctx tk s = ContractResult.success bal st) :
    PriceView s st := by
  unfold IdleCDOEpochVariant._contractTokenBalance at h
  rw [bindM_success] at h
  obtain ⟨self, s1, h1, h⟩ := h
  rw [contractAddress_inv h1] at h
  rw [bindM_success] at h
  obtain ⟨w, s2, h2, h⟩ := h
  have hf := frame_priceView (staticCall_frame _ _ _ _ _ _ _ _ _ h2)
  rw [pure_success] at h
  rw [← h.2]
  exact hf

open ParetoCreditVault.Audit.Verity.Source.Price1 in
theorem transferUnderlyings_priceView {fr : Address} {bal : Verity.Core.Uint256}
    {s st : ContractState} {u : Unit}
    (h : IdleCDOEpochVariant._transferUnderlyings ctx fr bal s = ContractResult.success u st) :
    PriceView s st := by
  unfold IdleCDOEpochVariant._transferUnderlyings at h
  split at h
  · rw [pure_success] at h
    rw [← h.2]
    exact priceView_refl _
  · rw [bindM_success] at h
    obtain ⟨tok, s1, h1, h⟩ := h
    rw [(getStorageAddr_inv h1).2] at h
    unfold IdleCDOEpochVariant._safeTransfer at h
    rw [bindM_success] at h
    obtain ⟨ok, s2, h2, h⟩ := h
    have hf := hopCall_erc20_transfer_priceView _ _ _ _ _ _ h2
    rw [require_inv h]
    exact hf

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- The state the composite's inner accounting step starts from: the literal
chain of generated calls the public entry point runs before it - the
owner/guardian guard, the inlined `_skimDonatedAssets`, and the
`skipDefaultCheck := 1` of `_forceUpdateAccounting`.

Spelled out as the actual chain, not as "any state agreeing with `s` on the
scalar slots": the skim leaves the token balances free, and A-P2 bounds the
observed NAV by `2^255`, so an over-approximating class of entry states would
make the A-P2 side condition below unsatisfiable and the composite arm
vacuous. -/
abbrev compositeEntry (s t : ContractState) : Prop :=
  ∃ g sg fr sfr tk stk bal sbal u str was swas,
    IdleCDOEpochVariant._checkOnlyOwnerOrGuardian s = ContractResult.success g sg ∧
    getStorageAddr IdleCDOEpochVariant.feeReceiver sg = ContractResult.success fr sfr ∧
    getStorageAddr IdleCDOEpochVariant.token sfr = ContractResult.success tk stk ∧
    IdleCDOEpochVariant._contractTokenBalance ctx tk stk = ContractResult.success bal sbal ∧
    IdleCDOEpochVariant._transferUnderlyings ctx fr bal sbal = ContractResult.success u str ∧
    getStorage IdleCDOEpochVariant.skipDefaultCheck str = ContractResult.success was swas ∧
    t = swas.writeSlot IdleCDOCreditVault.skipDefaultCheck.slot 1

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- A `compositeEntry` state is the caller's pre-state on every scalar slot,
with `skipDefaultCheck` forced to 1. -/
theorem compositeEntry_slotAgree {s t : ContractState} (he : compositeEntry s t) :
    ∃ p, SlotAgree s p ∧ t = p.writeSlot IdleCDOCreditVault.skipDefaultCheck.slot 1 := by
  obtain ⟨g, sg, fr, sfr, tk, stk, bal, sbal, u, str, was, swas,
    hg, hfr, htk, hbal, htr, hwas, rfl⟩ := he
  refine ⟨swas, ?_, rfl⟩
  have e1 : sg = s := epoch_checkOnlyOwnerOrGuardian_inv hg
  have e2 : sfr = sg := (getStorageAddr_inv hfr).2
  have e3 : stk = sfr := (getStorageAddr_inv htk).2
  have e6 : swas = str := (getStorage_inv hwas).2
  have a : SlotAgree stk str :=
    slotAgree_trans (contractTokenBalance_slotAgree hbal) (transferUnderlyings_slotAgree htr)
  rw [e3, e2, e1] at a
  rw [e6]
  exact a

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- A `compositeEntry` state is the caller's pre-state on everything
`PriceBounds` reads (scalar and address slots, tranche supplies), with
`skipDefaultCheck` forced to 1. -/
theorem compositeEntry_priceView {s t : ContractState} (he : compositeEntry s t) :
    ∃ p, PriceView s p ∧ t = p.writeSlot IdleCDOCreditVault.skipDefaultCheck.slot 1 := by
  obtain ⟨g, sg, fr, sfr, tk, stk, bal, sbal, u, str, was, swas,
    hg, hfr, htk, hbal, htr, hwas, rfl⟩ := he
  refine ⟨swas, ?_, rfl⟩
  have e1 : sg = s := epoch_checkOnlyOwnerOrGuardian_inv hg
  have e2 : sfr = sg := (getStorageAddr_inv hfr).2
  have e3 : stk = sfr := (getStorageAddr_inv htk).2
  have e6 : swas = str := (getStorage_inv hwas).2
  have a : PriceView stk str :=
    priceView_trans (contractTokenBalance_priceView hbal) (transferUnderlyings_priceView htr)
  rw [e3, e2, e1] at a
  rw [e6]
  exact a

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- A successful public `updateAccounting` run factors through an inner
accounting step started from the `compositeEntry` state, and the composite's
final `priceAA` is the one that step wrote. -/
theorem publicUpdateAccounting_factors (s s' : ContractState)
    (h : publicUpdateAccountingStep s s') :
    ∃ t b s2, compositeEntry s t ∧
      IdleCDOEpochVariant._updateAccounting ctx t = ContractResult.success b s2 ∧
      s'.readSlot IdleCDOCreditVault.priceAA.slot =
        s2.readSlot IdleCDOCreditVault.priceAA.slot := by
  replace h := run_success h
  unfold IdleCDOEpochVariant.updateAccounting at h
  peel g sg hg
  peel fr sfr hfr
  peel tk stk htk
  peel bal sbal hbal
  peel tr str htr
  unfold IdleCDOEpochVariant._forceUpdateAccounting at h
  peel was swas hwas
  peel un sun hun
  peel sd ssd hsd
  refine ⟨sun, sd, ssd,
    ⟨g, sg, fr, sfr, tk, stk, bal, sbal, tr, str, was, swas,
      hg, hfr, htk, hbal, htr, hwas, setStorage_inv hun⟩, hsd, ?_⟩
  split at h
  · rw [pure_success] at h
    rw [← h.2]
  · rw [setStorage_inv h]
    rw [ContractState.readSlot_writeSlot_other _ (by decide)]

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- A-P2 for the composite: imposed on every state its inner accounting step
can start from, NOT on the caller's pre-state.  The skim is a real transfer,
so it changes the NAV the step observes; the caller's pre-state says nothing
about that. -/
abbrev compositeNoUnregisteredNavDrop (s : ContractState) : Prop :=
  ∀ t, compositeEntry s t → NoUnregisteredNavDrop t

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- The management-fee exception of the composite: the fee accrued by the
accounting step the composite runs. -/
abbrev compositeManagementFeeAccrual (s _ : ContractState) : Prop :=
  ∃ t, compositeEntry s t ∧ 0 < managementFeeAccruedOf t

/-- A `compositeEntry` state agrees with the caller's pre-state on every
scalar slot except `skipDefaultCheck`. -/
theorem compositeEntry_readSlot {s t : ContractState} (he : compositeEntry s t) (n : Nat)
    (hn : n ≠ IdleCDOCreditVault.skipDefaultCheck.slot) : t.readSlot n = s.readSlot n := by
  obtain ⟨p, hp, rfl⟩ := compositeEntry_slotAgree he
  rw [ContractState.readSlot_writeSlot_other _ hn]
  exact hp n

theorem priceBounds_of_compositeEntry {s t : ContractState} (he : compositeEntry s t)
    (hb : PriceBounds s) : PriceBounds t := by
  obtain ⟨p, ⟨-, hsl, hadr, hsup⟩, rfl⟩ := compositeEntry_priceView he
  obtain ⟨h0, h1, h2, h3⟩ := hb
  have eA : (p.writeSlot IdleCDOCreditVault.skipDefaultCheck.slot 1).readAddrSlot
      IdleCDOCreditVault.AATranche.slot = s.readAddrSlot IdleCDOCreditVault.AATranche.slot := by
    rw [readAddrSlot_writeSlot', hadr]
  have eS : ∀ a, supplyOf (p.writeSlot IdleCDOCreditVault.skipDefaultCheck.slot 1) a =
      supplyOf s a := fun a => by
    rw [supplyOf_writeSlot _ _ _ (by decide), hsup]
  have eR : ∀ n, n ≠ IdleCDOCreditVault.skipDefaultCheck.slot →
      (p.writeSlot IdleCDOCreditVault.skipDefaultCheck.slot 1).readSlot n = s.readSlot n :=
    fun n hn => by rw [ContractState.readSlot_writeSlot_other _ hn, hsl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eA, eS]; exact h0
  · rw [eA, eS, eR _ (by decide), eR _ (by decide)]; exact h1
  · rw [eR _ (by decide)]; exact h2
  · rw [eR _ (by decide)]; exact h3

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- PRICE-1 (revised) on the DEPLOYED public accounting entry point: under
A-P1/A-P3 on the caller's pre-state and A-P2 on the states its inner
accounting step can start from, a successful public `updateAccounting` either
keeps or raises the saved AA price, or accrues a positive management fee. -/
theorem publicUpdateAccounting_priceAA_ge (s s' : ContractState)
    (h : publicUpdateAccountingStep s s')
    (hb : PriceBounds s) (ha2 : compositeNoUnregisteredNavDrop s) :
    priceAAOf s ≤ priceAAOf s' ∨ compositeManagementFeeAccrual s s' := by
  obtain ⟨t, b, s2, he, hstep, hprice⟩ := publicUpdateAccounting_factors s s' h
  obtain ⟨hb0, hb1, hb2, hb3⟩ := priceBounds_of_compositeEntry he hb
  rcases epochUpdateAccounting_priceAA_ge ctx t s2 b hstep hb0 hb1 hb2 hb3 (ha2 t he) with
    hge | ⟨s1, hacc, hlt⟩
  · left
    show (s.readSlot IdleCDOCreditVault.priceAA.slot).val ≤
      (s'.readSlot IdleCDOCreditVault.priceAA.slot).val
    rw [hprice, ← compositeEntry_readSlot he IdleCDOCreditVault.priceAA.slot (by decide)]
    exact hge
  · right
    refine ⟨t, he, ?_⟩
    show 0 < managementFeeAccruedOf t
    unfold managementFeeAccruedOf
    simp only [Contract.run, hacc]
    dsimp only [unclaimedFeesOf, pendingManagementFeesOf]
    omega

/-! ### Source-entry-point closure

The exceptional paths are represented by their generated public entry points,
rather than by a bare `_updateAccounting` call, and the ordinary accounting
path is represented BOTH by the internal step and by the deployed public
composite `IdleCDOEpochVariant.updateAccounting`.  This deliberately does not
claim an episode invariant: the lowering models strategy calls as external
interactions, so proving that *all* ways the strategy balance can fall are
preceded by one of these calls remains an inter-transaction reachability
obligation.

A-P2 is carried by the two accounting arms only, as a side condition of those
arms rather than a restriction of the domain.  A-P2 constrains what an
accounting step observes at the state it starts from; the loss and default
arms are classified by the successful public call itself and never use it, so
carrying it in the domain only restricted them to pre-states satisfying an
assumption their conclusion does not need - and, whenever the write-down is
already visible at the entry point's own pre-state, excluded exactly the
transitions the exception exists for.  On the composite arm the assumption is
on the states its inner step can start from (`compositeNoUnregisteredNavDrop`),
because the skim runs before that step and moves underlying tokens.
-/

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- The two accounting entry points (internal step, deployed public composite)
together with the two source-faithful exceptional entry points which can
crystallize a price reduction.  The registered-loss arm is the public
`stopEpochWithDuration` call with its nonzero `_lossAmount`; the default arm is
public `finalizeDefault`. -/
abbrev sourcePriceStep (s s' : ContractState) : Prop :=
  (stepUpdateAccounting s s' ∧ NoUnregisteredNavDrop s) ∨
  (publicUpdateAccountingStep s s' ∧ compositeNoUnregisteredNavDrop s) ∨
  (∃ newApr interest duration loss,
    loss != 0 ∧
    (IdleCDOEpochVariant.stopEpochWithDuration ctx newApr interest duration loss).run s =
      ContractResult.success () s') ∨
  (∃ recovered recoverySource,
    (IdleCDOEpochVariant.finalizeDefault ctx recovered recoverySource).run s =
      ContractResult.success () s')

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- The registered-loss exception is tied to the actual public source entry
point and a nonzero loss argument, not merely to an abstract boolean label. -/
abbrev registeredLossInSourceStep (s s' : ContractState) : Prop :=
  ∃ newApr interest duration loss,
    loss != 0 ∧
    (IdleCDOEpochVariant.stopEpochWithDuration ctx newApr interest duration loss).run s =
      ContractResult.success () s'

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- The hard-default exception is tied to the actual public source entry
point which writes default recovery NAVs before forcing accounting. -/
abbrev defaultFinalizationInSourceStep (s s' : ContractState) : Prop :=
  ∃ recovered recoverySource,
    (IdleCDOEpochVariant.finalizeDefault ctx recovered recoverySource).run s =
      ContractResult.success () s'

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- The management-fee exception over the whole surface: the fee accrued by
the bare step, or the fee accrued by the composite's inner step. -/
abbrev managementFeeAccrualInSourceStep (s s' : ContractState) : Prop :=
  managementFeeAccrualInStep s s' ∨ compositeManagementFeeAccrual s s'

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- PRICE-1 over the actual source entry-point surface covered here.  The
domain carries A-P1/A-P3 only; A-P2 travels with the accounting arms.  A price
reduction on an accounting arm is discharged by the corresponding step
theorem; reductions on the other arms are classified by the successful
generated public call itself, with no A-P2 hypothesis anywhere on those
arms. -/
theorem price1_source_entrypoints_under_assumptions :
    ParetoCreditVault.Audit.Spec.PricePreservationWithFees sourcePriceStep
      (fun s => initializedNonemptyAA s ∧ PriceBounds s) priceAAOf
      registeredLossInSourceStep defaultFinalizationInSourceStep
      managementFeeAccrualInSourceStep := by
  intro s s' hstep hdom hlt
  obtain ⟨hinit, hb⟩ := hdom
  rcases hstep with ⟨hacc, ha2⟩ | ⟨hpub, ha2⟩ | hl | hd
  · rcases price1_revised_under_assumptions s s' hacc ⟨hinit, hb, ha2⟩ hlt with
      hnoLoss | hnoDefault | hfee
    · exact False.elim hnoLoss
    · exact False.elim hnoDefault
    · exact Or.inr (Or.inr (Or.inl hfee))
  · rcases publicUpdateAccounting_priceAA_ge s s' hpub hb ha2 with hge | hfee
    · exact absurd hge (Nat.not_le.mpr hlt)
    · exact Or.inr (Or.inr (Or.inr hfee))
  · exact Or.inl hl
  · exact Or.inr (Or.inl hd)

/-! ### Non-vacuity: the CE-1 states satisfy the named assumptions -/

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- A-P2 evaluated on a concrete state (kernel evaluation of the generated
`_accrueManagementFee` and `getContractValue` with the faithful context). -/
def ap2Check (s : ContractState) : Bool :=
  match IdleCDOCreditVault._accrueManagementFee ctx s with
  | .success _ s1 =>
    match IdleCDOCreditVault.getContractValue ctx s1 with
    | .success nav _ =>
      decide (nav.val < 2 ^ 255 ∧
        (s.readSlot IdleCDOCreditVault.lastNAVAA.slot).val + (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val ≤
          nav.val + ((s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
            (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val))
    | .revert _ _ => true
  | .revert _ _ => true

open ParetoCreditVault.Audit.Verity.Source.Price1 in
theorem ap2_of_check (s : ContractState) (hc : ap2Check s = true) :
    ∀ s1 s2 nav, IdleCDOCreditVault._accrueManagementFee ctx s = ContractResult.success () s1 →
      IdleCDOCreditVault.getContractValue ctx s1 = ContractResult.success nav s2 →
      nav.val < 2 ^ 255 ∧
      (s.readSlot IdleCDOCreditVault.lastNAVAA.slot).val + (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val ≤
        nav.val + ((s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
          (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val) := by
  intro s1 s2 nav h1 h2
  unfold ap2Check at hc
  rw [h1] at hc
  simp only [h2] at hc
  exact of_decide_eq_true hc

open ParetoCreditVault.Audit.Verity.Source.Price1 in
theorem ce1_ap2 : ap2Check preState = true := by decide

open ParetoCreditVault.Audit.Verity.Source.Price1 in
theorem noFee_ap2 : ap2Check preStateNoFee = true := by decide

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- The CE-1 pre-state satisfies every named assumption: the price drop CE-1
exhibits is therefore exactly the management-fee exception of the theorem. -/
theorem ce1_satisfies_assumptions : PriceAssumptions preState :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, ap2_of_check _ ce1_ap2⟩

open ParetoCreditVault.Audit.Verity.Source.Price1 in
/-- The no-fee variant satisfies them too (so the theorem, not only the
concrete witness `no_management_fee_keeps_priceAA`, covers its step). -/
theorem noFee_satisfies_assumptions : PriceAssumptions preStateNoFee :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, ap2_of_check _ noFee_ap2⟩

end ParetoCreditVault.Audit.Verity.Source.Price1Proof
