import ParetoCreditVault.Audit.Verity.Source.BackingAccountingFacts
import ParetoCreditVault.Audit.Verity.Source.BackingShardAccountingProof

/-!
Gen-2 Backing, accounting shard: the saved-NAV sum after `_updateAccounting` is at
most the contract NAV. Case split on the `_virtualPriceAux` branch of each tranche
(early / saved / main); word arithmetic in carry form.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingAccountingSum
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.BackingAccountingFacts
open ParetoCreditVault.Audit.Verity.Source.BackingShardAccountingProof

set_option maxRecDepth 8192

theorem max_eq : _root_.Verity.Core.MAX_UINT256 = 2 ^ 256 - 1 := rfl

theorem weq {a b : Uint256} (h : a.val = b.val) : a = b := Core.Uint256.ext h

theorem beq_u {a b : Uint256} (h : (a == b) = true) : a = b := by simpa using h

theorem gain_zero (a : Uint256) : (Core.Int256.add (toInt256 a) (toInt256 0)).word = a := by
  apply weq
  obtain ⟨k, hk, e⟩ := w_add a 0
  have := w_lt a
  have e' : (Core.Int256.add (toInt256 a) (toInt256 0)).word = EVM.Uint256.add a 0 := rfl
  rw [e']
  have := w_lt (EVM.Uint256.add a 0)
  simp only [Core.Uint256.val_zero] at e
  omega

theorem sub_add_cancel_w (a b : Uint256) : EVM.Uint256.sub (EVM.Uint256.add a b) a = b := by
  apply weq
  obtain ⟨k1, _, e1⟩ := w_add a b
  obtain ⟨k2, _, e2⟩ := w_sub (EVM.Uint256.add a b) a
  have := w_lt a; have := w_lt b; have := w_lt (EVM.Uint256.add a b)
  have := w_lt (EVM.Uint256.sub (EVM.Uint256.add a b) a)
  generalize (EVM.Uint256.sub (EVM.Uint256.add a b) a).val = x at *
  generalize (EVM.Uint256.add a b).val = y at *
  omega

/-- Both fee-only cases reduce to this word identity. -/
theorem shape_eq (x N mf f : Uint256) (hf : f.val = mf.val) :
    (EVM.Uint256.add x (EVM.Uint256.sub (EVM.Uint256.add (EVM.Uint256.sub N x) mf) f)).val = N.val := by
  obtain ⟨k1, _, e1⟩ := w_sub N x
  obtain ⟨k2, _, e2⟩ := w_add (EVM.Uint256.sub N x) mf
  obtain ⟨k3, _, e3⟩ := w_sub (EVM.Uint256.add (EVM.Uint256.sub N x) mf) f
  obtain ⟨k4, _, e4⟩ := w_add x (EVM.Uint256.sub (EVM.Uint256.add (EVM.Uint256.sub N x) mf) f)
  have := w_lt x; have := w_lt N; have := w_lt mf
  have := w_lt (EVM.Uint256.sub N x)
  have := w_lt (EVM.Uint256.add (EVM.Uint256.sub N x) mf)
  have := w_lt (EVM.Uint256.sub (EVM.Uint256.add (EVM.Uint256.sub N x) mf) f)
  have := w_lt (EVM.Uint256.add x (EVM.Uint256.sub (EVM.Uint256.add (EVM.Uint256.sub N x) mf) f))
  generalize (EVM.Uint256.add x (EVM.Uint256.sub (EVM.Uint256.add (EVM.Uint256.sub N x) mf) f)).val = r at *
  generalize (EVM.Uint256.sub (EVM.Uint256.add (EVM.Uint256.sub N x) mf) f).val = x3 at *
  generalize (EVM.Uint256.add (EVM.Uint256.sub N x) mf).val = x2 at *
  generalize (EVM.Uint256.sub N x).val = x1 at *
  omega

theorem sub_mf_zero (mf f : Uint256) (hf : f.val = 0) : (EVM.Uint256.sub mf f).val = mf.val := by
  obtain ⟨k, _, e⟩ := w_sub mf f
  have := w_lt mf; have := w_lt (EVM.Uint256.sub mf f)
  omega

theorem fee_zero (mf a : Uint256) :
    (EVM.Uint256.div (EVM.Uint256.mul mf (EVM.Uint256.sub a a)) a).val = 0 := by
  have h0 : (EVM.Uint256.sub a a).val = 0 := by
    obtain ⟨k, _, e⟩ := w_sub a a
    have := w_lt (EVM.Uint256.sub a a)
    omega
  show (Core.Uint256.div (Core.Uint256.mul mf (EVM.Uint256.sub a a)) a).val = 0
  unfold Core.Uint256.div Core.Uint256.mul
  split <;> simp [h0]

theorem fee_full (mf a : Uint256) (ha : a.val ≠ 0) (hm : mf.val * a.val ≤ _root_.Verity.Core.MAX_UINT256) :
    (EVM.Uint256.div (EVM.Uint256.mul mf a) a).val = mf.val := by
  show (Core.Uint256.div (Core.Uint256.mul mf a) a).val = mf.val
  unfold Core.Uint256.div Core.Uint256.mul
  rw [if_neg ha]
  simp only [Core.Uint256.val_ofNat]
  have hlt : mf.val * a.val < Core.Uint256.modulus := by rw [mod_eq]; rw [max_eq] at hm; omega
  rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ha)]
  exact Nat.mod_eq_of_lt mf.isLt

/-- Branch of `virtualPriceValue`: early (no gain, empty NAV), saved (no gain, NAV
unchanged), or main. -/
theorem vpv_cases (st : ContractState) (tr : Address) (N L ltn mf : Uint256)
    (hz : (supplyAt st tr == 0) = true → ltn.val = 0) :
    ((virtualPriceValue st tr N L ltn mf).2 = toInt256 0 ∧ ltn.val = 0) ∨
    ((virtualPriceValue st tr N L ltn mf).2 = toInt256 0 ∧
      ((Core.Int256.sub (toInt256 N) (toInt256 L) == toInt256 0 && mf == 0) &&
        st.readSlot IdleCDOCreditVault.skipDefaultCheck.slot == 0) = true) ∨
    (¬ (supplyAt st tr == 0) = true ∧ ¬ (ltn == 0) = true ∧
      ¬ ((Core.Int256.sub (toInt256 N) (toInt256 L) == toInt256 0 && mf == 0) &&
        st.readSlot IdleCDOCreditVault.skipDefaultCheck.slot == 0) = true ∧
      (virtualPriceValue st tr N L ltn mf).2 =
        trancheGainOf st tr L ltn mf (accountingNetGain st N L mf)) := by
  by_cases hN : (supplyAt st tr == 0) = true
  · exact Or.inl ⟨by rw [vpv_zeroSupply hN], hz hN⟩
  by_cases h0 : (ltn == 0) = true
  · refine Or.inl ⟨by rw [vpv_zeroNav hN h0], ?_⟩
    rw [beq_u h0]; rfl
  by_cases hc : ((Core.Int256.sub (toInt256 N) (toInt256 L) == toInt256 0 && mf == 0) &&
      st.readSlot IdleCDOCreditVault.skipDefaultCheck.slot == 0) = true
  · exact Or.inr (Or.inl ⟨by rw [vpv_saved hN h0 hc], hc⟩)
  · exact Or.inr (Or.inr ⟨hN, h0, hc, by rw [vpv_main hN h0 hc]; rfl⟩)

theorem cond_nav {N L mf : Uint256} {sk : Uint256}
    (hc : ((Core.Int256.sub (toInt256 N) (toInt256 L) == toInt256 0 && mf == 0) &&
        sk == 0) = true) : N.val = L.val := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hw := congrArg Core.Int256.word hc.1.1
  change EVM.Uint256.sub N L = 0 at hw
  obtain ⟨k, _, e⟩ := w_sub N L
  rw [hw, Core.Uint256.val_zero] at e
  have := w_lt N; have := w_lt L
  omega

theorem tgA_eq (st : ContractState) (A : Address) (L lA mf : Uint256) (G : Int256)
    (hA : (A == st.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true) (he : (L == lA) = true) :
    (trancheGainOf st A L lA mf G).word =
      EVM.Uint256.sub G.word (EVM.Uint256.sub mf (EVM.Uint256.div (EVM.Uint256.mul mf (EVM.Uint256.sub L lA)) L)) := by
  simp only [trancheGainOf, hA, he, if_true]
  rfl

theorem tgB_eq (st : ContractState) (B : Address) (L lB mf : Uint256) (G : Int256)
    (hB : ¬ (B == st.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true) (he : (L == lB) = true) :
    (trancheGainOf st B L lB mf G).word =
      EVM.Uint256.sub G.word (EVM.Uint256.div (EVM.Uint256.mul mf lB) L) := by
  simp only [trancheGainOf, hB, he, if_true, if_false, Bool.false_eq_true]
  rfl

theorem tg_split (st : ContractState) (A B : Address) (L lA lB mf : Uint256) (G : Int256)
    (hA : (A == st.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true)
    (hB : ¬ (B == st.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true)
    (heA : ¬ (L == lA) = true) (heB : ¬ (L == lB) = true) (hnav : EVM.Uint256.sub L lA = lB) :
    ∃ P : Uint256,
      (trancheGainOf st A L lA mf G).word = EVM.Uint256.sub (EVM.Uint256.sub G.word P)
        (EVM.Uint256.sub mf (EVM.Uint256.div (EVM.Uint256.mul mf lB) L)) ∧
      (trancheGainOf st B L lB mf G).word =
        EVM.Uint256.sub P (EVM.Uint256.div (EVM.Uint256.mul mf lB) L) := by
  simp only [trancheGainOf, hA, hB, heA, heB, if_true, if_false, Bool.false_eq_true, hnav]
  by_cases hg : G > toInt256 0
  · simp only [if_pos hg]
    exact ⟨_, rfl, rfl⟩
  · simp only [if_neg hg]
    split
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩

/-- Saved-NAV sum bound, on abstract tranche addresses and NAV words. -/
theorem sum_le (st : ContractState) (A B : Address) (N lA lB mf : Uint256)
    (hA : (A == st.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true)
    (hB : ¬ (B == st.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true)
    (hzA : (supplyAt st A == 0) = true → lA.val = 0)
    (hzB : (supplyAt st B == 0) = true → lB.val = 0)
    (hF2 : lA.val + lB.val ≤ _root_.Verity.Core.MAX_UINT256)
    (hfA : VPMainFacts st A N (EVM.Uint256.add lA lB) lA mf
      (virtualPriceValue st A N (EVM.Uint256.add lA lB) lA mf).2)
    (hfB : VPMainFacts st B N (EVM.Uint256.add lA lB) lB mf
      (virtualPriceValue st B N (EVM.Uint256.add lA lB) lB mf).2) :
    (Core.Int256.add (toInt256 lA) (virtualPriceValue st A N (EVM.Uint256.add lA lB) lA mf).2).word.val +
      (Core.Int256.add (toInt256 lB) (virtualPriceValue st B N (EVM.Uint256.add lA lB) lB mf).2).word.val ≤
      N.val := by
  have hL : (EVM.Uint256.add lA lB).val = lA.val + lB.val := by
    obtain ⟨k, _, e⟩ := w_add lA lB
    have := w_lt (EVM.Uint256.add lA lB)
    rw [max_eq] at hF2
    omega
  have hnav : EVM.Uint256.sub (EVM.Uint256.add lA lB) lA = lB := sub_add_cancel_w lA lB
  generalize hvA : virtualPriceValue st A N (EVM.Uint256.add lA lB) lA mf = vA at hfA ⊢
  generalize hvB : virtualPriceValue st B N (EVM.Uint256.add lA lB) lB mf = vB at hfB ⊢
  generalize hLd : EVM.Uint256.add lA lB = L at hfA hfB hvA hvB hL hnav ⊢
  have cA := vpv_cases st A N L lA mf hzA
  have cB := vpv_cases st B N L lB mf hzB
  rw [hvA] at cA
  rw [hvB] at cB
  rcases cA with ⟨gA, zA⟩ | ⟨gA, sA⟩ | ⟨nA, n0A, ncA, gA⟩ <;>
  rcases cB with ⟨gB, zB⟩ | ⟨gB, sB⟩ | ⟨nB, n0B, ncB, gB⟩
  · rw [gA, gB, gain_zero, gain_zero]; omega
  · rw [gA, gB, gain_zero, gain_zero]; have := cond_nav sB; omega
  · -- AA early (lA = 0), BB main: BB sees `lastNAV == lastTrancheNAV`.
    have heB : (L == lB) = true := by simp only [beq_iff_eq]; exact weq (by omega)
    have hLeq : L = lB := beq_u heB
    subst hLeq
    obtain ⟨-, hmul⟩ := hfB nB n0B ncB
    have hbb : bbNavW st B L L = L := by unfold bbNavW; rw [if_neg hB]
    rw [hbb] at hmul
    have hL0 : L.val ≠ 0 := by
      intro h0; apply n0B; simp only [beq_iff_eq]; apply weq; rw [Core.Uint256.val_zero]; exact h0
    rw [gA, gB, gain_zero]
    have hw : (Core.Int256.add (toInt256 L) (trancheGainOf st B L L mf (accountingNetGain st N L mf))).word =
        EVM.Uint256.add L (EVM.Uint256.sub (EVM.Uint256.add (EVM.Uint256.sub N L) mf)
          (EVM.Uint256.div (EVM.Uint256.mul mf L) L)) := by
      show EVM.Uint256.add L (trancheGainOf st B L L mf (accountingNetGain st N L mf)).word = _
      rw [tgB_eq st B L L mf _ hB heB]; rfl
    rw [hw, shape_eq L N mf _ (fee_full mf L hL0 hmul)]
    omega
  · rw [gA, gB, gain_zero, gain_zero]; have := cond_nav sA; omega
  · rw [gA, gB, gain_zero, gain_zero]; have := cond_nav sA; omega
  · exact absurd sA ncB
  · -- AA main, BB early (lB = 0): AA sees `lastNAV == lastTrancheNAV`.
    have heA : (L == lA) = true := by simp only [beq_iff_eq]; exact weq (by omega)
    rw [gA, gB, gain_zero]
    have hw : (Core.Int256.add (toInt256 lA) (trancheGainOf st A L lA mf (accountingNetGain st N L mf))).word =
        EVM.Uint256.add lA (EVM.Uint256.sub (EVM.Uint256.add (EVM.Uint256.sub N lA) mf)
          (EVM.Uint256.sub mf (EVM.Uint256.div (EVM.Uint256.mul mf (EVM.Uint256.sub lA lA)) lA))) := by
      show EVM.Uint256.add lA (trancheGainOf st A L lA mf (accountingNetGain st N L mf)).word = _
      rw [tgA_eq st A L lA mf _ hA heA, beq_u heA]; rfl
    rw [hw, shape_eq lA N mf _ (sub_mf_zero mf _ (fee_zero mf lA))]
    omega
  · exact absurd sB ncA
  · -- both main
    have heA : ¬ (L == lA) = true := by
      intro h; apply n0B; simp only [beq_iff_eq]; have := beq_u h; exact weq (by rw [this] at hL; simp; omega)
    have heB : ¬ (L == lB) = true := by
      intro h; apply n0A; simp only [beq_iff_eq]; have := beq_u h; exact weq (by rw [this] at hL; simp; omega)
    obtain ⟨P, eA, eB⟩ := tg_split st A B L lA lB mf (accountingNetGain st N L mf) hA hB heA heB hnav
    obtain ⟨bA, -⟩ := hfA nA n0A ncA
    obtain ⟨bB, -⟩ := hfB nB n0B ncB
    rw [gA] at bA ⊢
    rw [gB] at bB ⊢
    have wA : (Core.Int256.add (toInt256 lA) (trancheGainOf st A L lA mf (accountingNetGain st N L mf))).word =
        EVM.Uint256.add lA (EVM.Uint256.sub (EVM.Uint256.sub
          (EVM.Uint256.add (EVM.Uint256.sub N L) mf) P)
          (EVM.Uint256.sub mf (EVM.Uint256.div (EVM.Uint256.mul mf lB) L))) := by
      show EVM.Uint256.add lA (trancheGainOf st A L lA mf (accountingNetGain st N L mf)).word = _
      rw [eA]; rfl
    have wB : (Core.Int256.add (toInt256 lB) (trancheGainOf st B L lB mf (accountingNetGain st N L mf))).word =
        EVM.Uint256.add lB (EVM.Uint256.sub P (EVM.Uint256.div (EVM.Uint256.mul mf lB) L)) := by
      show EVM.Uint256.add lB (trancheGainOf st B L lB mf (accountingNetGain st N L mf)).word = _
      rw [eB]
    rw [wA] at bA ⊢
    rw [wB] at bB ⊢
    rw [max_eq] at bA bB
    subst hLd
    have := core_gne lA lB N mf P (EVM.Uint256.div (EVM.Uint256.mul mf lB) (EVM.Uint256.add lA lB)) (by omega) (by omega)
    omega

end ParetoCreditVault.Audit.Verity.Source.BackingAccountingSum
