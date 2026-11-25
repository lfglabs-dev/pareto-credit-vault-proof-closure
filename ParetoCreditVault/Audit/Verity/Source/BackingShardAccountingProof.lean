import ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting

/-!
Gen-2 Backing, accounting shard: proofs of `UpdateAccountingBackingNe` and
`BackingAccountingNe` (WIP). Word arithmetic uses the carry form
(`∃ k ≤ 1, linear equation`) so that `omega` closes the goals without
unfolding `% 2^256`.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardAccountingProof
open _root_.Verity

theorem mod_eq : Core.Uint256.modulus = 2 ^ 256 := rfl

theorem w_lt (a : Uint256) : a.val < 2 ^ 256 := mod_eq ▸ a.isLt

theorem w_add (a b : Uint256) :
    ∃ k, k ≤ 1 ∧ (EVM.Uint256.add a b).val + k * 2 ^ 256 = a.val + b.val := by
  have ha := w_lt a
  have hb := w_lt b
  show ∃ k, k ≤ 1 ∧ (Core.Uint256.add a b).val + k * 2 ^ 256 = a.val + b.val
  unfold Core.Uint256.add
  rw [Core.Uint256.val_ofNat, mod_eq]
  by_cases h : a.val + b.val < 2 ^ 256
  · exact ⟨0, by omega, by rw [Nat.mod_eq_of_lt h]; omega⟩
  · refine ⟨1, le_refl _, ?_⟩
    have e : a.val + b.val = (a.val + b.val - 2 ^ 256) + 2 ^ 256 := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem w_sub (a b : Uint256) :
    ∃ k, k ≤ 1 ∧ (EVM.Uint256.sub a b).val + b.val = a.val + k * 2 ^ 256 := by
  have ha := w_lt a
  have hb := w_lt b
  show ∃ k, k ≤ 1 ∧ (Core.Uint256.sub a b).val + b.val = a.val + k * 2 ^ 256
  unfold Core.Uint256.sub
  split
  · rename_i h
    rw [Core.Uint256.val_ofNat, mod_eq, Nat.mod_eq_of_lt (by omega)]
    exact ⟨0, by omega, by omega⟩
  · rename_i h
    rw [Core.Uint256.val_ofNat, mod_eq, Nat.mod_eq_of_lt (by omega)]
    exact ⟨1, le_refl _, by omega⟩

/-- Gain/fee split conservation: if neither new tranche NAV overflows when
scaled by `ONE_TRANCHE_TOKEN`, the AA and BB NAVs sum to the contract NAV. -/
theorem core_gne (lA lB nav mf bp bf : Uint256)
    (hA : (EVM.Uint256.add lA (EVM.Uint256.sub (EVM.Uint256.sub
        (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp)
        (EVM.Uint256.sub mf bf))).val * 1000000000000000000 < 2 ^ 256)
    (hB : (EVM.Uint256.add lB (EVM.Uint256.sub bp bf)).val * 1000000000000000000 < 2 ^ 256) :
    (EVM.Uint256.add lA (EVM.Uint256.sub (EVM.Uint256.sub
        (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp)
        (EVM.Uint256.sub mf bf))).val + (EVM.Uint256.add lB (EVM.Uint256.sub bp bf)).val = nav.val := by
  have h1 := w_lt lA; have h2 := w_lt lB; have h3 := w_lt nav
  obtain ⟨k1, hk1, e1⟩ := w_add lA lB
  obtain ⟨k2, hk2, e2⟩ := w_sub nav (EVM.Uint256.add lA lB)
  obtain ⟨k3, hk3, e3⟩ := w_add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf
  obtain ⟨k4, hk4, e4⟩ := w_sub (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp
  obtain ⟨k5, hk5, e5⟩ := w_sub mf bf
  obtain ⟨k6, hk6, e6⟩ := w_sub (EVM.Uint256.sub
        (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp) (EVM.Uint256.sub mf bf)
  obtain ⟨k7, hk7, e7⟩ := w_add lA (EVM.Uint256.sub (EVM.Uint256.sub
        (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp) (EVM.Uint256.sub mf bf))
  obtain ⟨k8, hk8, e8⟩ := w_sub bp bf
  obtain ⟨k9, hk9, e9⟩ := w_add lB (EVM.Uint256.sub bp bf)
  generalize (EVM.Uint256.add lA (EVM.Uint256.sub (EVM.Uint256.sub
        (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp)
        (EVM.Uint256.sub mf bf))).val = A at *
  generalize (EVM.Uint256.add lB (EVM.Uint256.sub bp bf)).val = B at *
  generalize (EVM.Uint256.sub (EVM.Uint256.sub
        (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp)
        (EVM.Uint256.sub mf bf)).val = x6 at *
  generalize (EVM.Uint256.sub (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp).val = x4 at *
  generalize (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf).val = x3 at *
  generalize (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)).val = x2 at *
  generalize (EVM.Uint256.add lA lB).val = x1 at *
  generalize (EVM.Uint256.sub mf bf).val = x5 at *
  generalize (EVM.Uint256.sub bp bf).val = x8 at *
  omega

end ParetoCreditVault.Audit.Verity.Source.BackingShardAccountingProof
