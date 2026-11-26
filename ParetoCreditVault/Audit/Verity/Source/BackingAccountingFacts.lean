import ParetoCreditVault.Audit.Verity.Source.BackingRead
import ParetoCreditVault.Audit.Verity.Source.Steps.Projections

/-!
Gen-2 Backing, accounting shard: the arithmetic side conditions that the closed
form `Steps.epochUpdateAccounting_success` drops. A successful `_updateAccounting`
also gives:
* `addPanic lastNAVAA lastNAVBB` does not wrap;
* the `getContractValue` read identity `nav + accruedManagementFees = stratBal + tokenBal`;
* in each tranche's main `_virtualPriceAux` branch, the `mulPanic` of the
  new tranche NAV by `ONE_TRANCHE_TOKEN` and the `mulPanic mgmtFees bbNav`
  succeed (no overflow).
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingAccountingFacts
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps

set_option maxRecDepth 8192

/-- `bbNav` as `_virtualPriceAux` computes it. -/
def bbNavW (s : ContractState) (tranche : Address) (lastNAV ltn : Uint256) : Uint256 :=
  if tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot then
    EVM.Uint256.sub lastNAV ltn else ltn

/-- No-overflow facts of the main `_virtualPriceAux` branch. -/
def VPMainFacts (s : ContractState) (tranche : Address) (nav lastNAV ltn mf : Uint256)
    (g : Int256) : Prop :=
  ¬ (supplyAt s tranche == 0) = true → ¬ (ltn == 0) = true →
  ¬ ((Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) == toInt256 0 && mf == 0) &&
      s.readSlot IdleCDOCreditVault.skipDefaultCheck.slot == 0) = true →
  (Core.Int256.add (toInt256 ltn) g).word.val * 10 ^ 18 ≤ _root_.Verity.Core.MAX_UINT256 ∧
  mf.val * (bbNavW s tranche lastNAV ltn).val ≤ _root_.Verity.Core.MAX_UINT256

theorem vp_tail_facts (ltn sup : Uint256) (X : Int256) {s t : ContractState} {v : Uint256 × Int256}
    (h : (do
        let n ← Stdlib.Math.addPanic (toInt256 ltn) X
        let sc ← Stdlib.Math.mulPanic (toUint256 n) IdleCDOCreditVault.ONE_TRANCHE_TOKEN
        let p ← Stdlib.Math.divPanic sc sup
        Pure.pure (p, X) : Contract (Uint256 × Int256)) s = ContractResult.success v t) :
    v.2 = X ∧ (Core.Int256.add (toInt256 ltn) X).word.val * 10 ^ 18 ≤ _root_.Verity.Core.MAX_UINT256 := by
  rw [bindM_success] at h; obtain ⟨n, s1, h1, h⟩ := h
  obtain ⟨ha, rfl⟩ := addI_success.mp h1
  obtain rfl := accounting_addI_value ha
  rw [bindM_success] at h; obtain ⟨sc, s2, h2, h⟩ := h
  obtain ⟨hb, rfl⟩ := mulU_success.mp h2
  have hb2 := (safeMulU_some hb).2
  rw [Price1Proof.one_tranche_val] at hb2
  rw [bindM_success] at h; obtain ⟨p, s3, h3, h⟩ := h
  obtain ⟨hc, rfl⟩ := divU_success.mp h3
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  exact ⟨rfl, hb2⟩

set_option hygiene false in
macro "vf_close" : tactic => `(tactic| (
  obtain ⟨hv, hb⟩ := vp_tail_facts _ _ _ h
  rw [hv]
  exact ⟨hb, hmul'⟩))

set_option hygiene false in
macro "vf_fee_aa" : tactic => `(tactic| (
  repeat peelu
  astepE af haf
  subst haf
  repeat peelu
  astepE afterF hafterF
  subst hafterF
  repeat peelu
  vf_close))

set_option hygiene false in
macro "vf_fee_bb" : tactic => `(tactic| (
  repeat peelu
  astepE afterF hafterF
  subst hafterF
  repeat peelu
  vf_close))

set_option hygiene false in
macro "vf_split_aa " T:term : tactic => `(tactic| (
  by_cases he : (lastNAV == lastTrancheNAV) = true
  · simp only [he, if_true] at h
    vf_fee_aa
  · simp only [he, if_false, Bool.false_eq_true] at h
    by_cases hTp : $T > toInt256 0
    · simp only [hTp, if_true] at h
      gget sr hsr
      rw [withCallsRd_readSlot] at hsr
      subst hsr
      astepE bbs hbbs
      astepE pr hpr
      astepE tbu htbu
      subst hbbs hpr htbu
      vf_fee_aa
    · simp only [hTp, if_false, Bool.false_eq_true] at h
      astepE mx hmx
      by_cases hgt : $T > mx
      · rw [if_pos hgt] at h
        subst hmx
        vf_fee_aa
      · rw [if_neg hgt] at h
        subst hmx
        vf_fee_aa))

set_option hygiene false in
macro "vf_split_bb " T:term : tactic => `(tactic| (
  by_cases he : (lastNAV == lastTrancheNAV) = true
  · simp only [he, if_true] at h
    vf_fee_bb
  · simp only [he, if_false, Bool.false_eq_true] at h
    by_cases hTp : $T > toInt256 0
    · simp only [hTp, if_true] at h
      gget sr hsr
      rw [withCallsRd_readSlot] at hsr
      subst hsr
      astepE bbs hbbs
      astepE pr hpr
      astepE tbu htbu
      subst hbbs hpr htbu
      vf_fee_bb
    · simp only [hTp, if_false, Bool.false_eq_true] at h
      astepE mx hmx
      by_cases hgt : $T > mx
      · rw [if_pos hgt] at h
        subst hmx
        vf_fee_bb
      · rw [if_neg hgt] at h
        subst hmx
        vf_fee_bb))

set_option hygiene false in
macro "vf_mul" : tactic => `(tactic| (
  rw [bindM_success] at h; obtain ⟨bfProd, _, hsm, h⟩ := h
  obtain ⟨hm, rfl⟩ := mulU_success.mp hsm
  have hmul := (safeMulU_some hm).2
  have hbfProd := request_mul_value hm
  clear hsm hm
  subst hbfProd))

set_option hygiene false in
macro "vf_tree " T0:term : tactic => `(tactic| (
  astepE T hT_mgmt
  subst hT_mgmt
  gaddr A hA
  rw [withCallsRd_readAddrSlot] at hA
  subst hA
  by_cases hAt0 : (tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true
  · simp only [hAt0, if_true] at h
    astepE bnav hbnav
    subst hbnav
    repeat peelu
    vf_mul
    have hmul' : mgmtFees.val * (bbNavW s tranche lastNAV lastTrancheNAV).val ≤
        _root_.Verity.Core.MAX_UINT256 := by
      unfold bbNavW; rw [if_pos hAt0]; exact hmul
    clear hmul
    astepE bf hbf
    subst hbf
    vf_split_aa (Core.Int256.add $T0 (toInt256 mgmtFees))
  · simp only [hAt0, if_false, Bool.false_eq_true] at h
    repeat peelu
    vf_mul
    have hmul' : mgmtFees.val * (bbNavW s tranche lastNAV lastTrancheNAV).val ≤
        _root_.Verity.Core.MAX_UINT256 := by
      unfold bbNavW; rw [if_neg hAt0]; exact hmul
    clear hmul
    astepE bf hbf
    subst hbf
    vf_split_bb (Core.Int256.add $T0 (toInt256 mgmtFees))))

set_option maxHeartbeats 3200000 in
theorem vp_facts {tranche : Address} {nav lastNAV lastTrancheNAV mgmtFees : Uint256}
    {s t : ContractState} {v : Uint256 × Int256}
    (h : IdleCDOCreditVault._virtualPriceAux tranche nav lastNAV lastTrancheNAV mgmtFees s =
      .success v t) :
    VPMainFacts s tranche nav lastNAV lastTrancheNAV mgmtFees v.2 := by
  intro hN hz hz2
  unfold IdleCDOCreditVault._virtualPriceAux at h
  peel sup s1 hsupply
  obtain ⟨rfl, c, r, rfl⟩ := trancheSupply_inv hsupply
  clear hsupply
  simp only [hN, if_false, Bool.false_eq_true] at h
  peelu
  rw [if_neg hz] at h
  peelu
  astepE d hd
  gget sk hsk
  rw [withCallsRd_readSlot] at hsk
  subst hd hsk
  rw [if_neg hz2] at h
  peelu
  vf_tree (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV))

end ParetoCreditVault.Audit.Verity.Source.BackingAccountingFacts
