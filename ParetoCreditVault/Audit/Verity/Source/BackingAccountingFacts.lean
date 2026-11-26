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

/-- F1: a successful `getContractValue` neither wraps the gross balance sum nor
underflows on the unclaimed-fee subtraction. -/
theorem contractValue_noWrap {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {v : Uint256}
    (hne : s.thisAddress ≠ strat) (hnt : s.thisAddress ≠ tok) (hst : strat ≠ tok)
    (hs : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat)
    (ht : s.readAddrSlot IdleCDOCreditVault.token.slot = tok)
    (h : IdleCDOCreditVault.getContractValue ctx s = .success v t) :
    (s.storageWords (.scoped strat.toNat (.map 101 s.thisAddress))).val +
        (s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress))).val ≤ _root_.Verity.Core.MAX_UINT256 ∧
    (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val ≤
      (s.storageWords (.scoped strat.toNat (.map 101 s.thisAddress))).val +
        (s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress))).val ∧
    v.val + (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val =
      (s.storageWords (.scoped strat.toNat (.map 101 s.thisAddress))).val +
        (s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress))).val := by
  unfold IdleCDOCreditVault.getContractValue at h
  peel self s1 hself
  obtain ⟨rfl, rfl⟩ := contractAddress_inv hself
  peel st s2 hst'
  obtain ⟨hst'', rfl⟩ := getStorageAddr_inv hst'
  rw [hs] at hst''
  subst hst''
  peel sb s3 hsb
  obtain ⟨hsb1, c1, r1, rfl⟩ := erc20Balance_strategy_value href hne hst hsb
  peel tk s4 htk
  obtain ⟨htk', rfl⟩ := getStorageAddr_inv htk
  rw [withCallsRd_readAddrSlot, ht] at htk'
  subst htk'
  peel tb s5 htb
  obtain ⟨htb1, c2, r2, rfl⟩ := erc20Balance_token_value href (by simpa using hnt) htb
  gget uf huf
  rw [bindM_success] at h; obtain ⟨gr, _, hs1, h⟩ := h
  obtain ⟨ha, rfl⟩ := addU_success.mp hs1
  rw [bindM_success] at h; obtain ⟨val, _, hs2, h⟩ := h
  obtain ⟨hb, rfl⟩ := subU_success.mp hs2
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  obtain ⟨hgv, hgm⟩ := safeAddU_some ha
  obtain ⟨hle, hvv⟩ := safeSubU_some hb
  subst hsb1 htb1 huf
  simp only [withCallsRd_readSlot, withCallsRd_storageWords] at hle hvv hgv hgm ⊢
  refine ⟨hgm, by omega, by omega⟩

/-- The side conditions of a successful epoch `_updateAccounting` that the closed form
`epochUpdateAccounting_success` drops: (F2) no wrap in the saved-NAV sum, (F1) no
wrap in `getContractValue` on the accrued state, and the main-branch no-overflow
facts of both `_virtualPriceAux` calls. -/
theorem uaBody_facts {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {b : Bool}
    (hne : s.thisAddress ≠ strat) (hnt : s.thisAddress ≠ tok) (hst : strat ≠ tok)
    (hs : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat)
    (ht : s.readAddrSlot IdleCDOCreditVault.token.slot = tok)
    (h : IdleCDOEpochVariant._updateAccounting ctx s = .success b t) :
    (s.readSlot lastNAVAASlot).val + (s.readSlot lastNAVBBSlot).val ≤ _root_.Verity.Core.MAX_UINT256 ∧
    ((managementAccruedState s strat).storageWords (.scoped strat.toNat (.map 101 s.thisAddress))).val +
        ((managementAccruedState s strat).storageWords (.scoped tok.toNat (.map 0 s.thisAddress))).val ≤
        _root_.Verity.Core.MAX_UINT256 ∧
    (accruedManagementFees s strat).val ≤
      ((managementAccruedState s strat).storageWords (.scoped strat.toNat (.map 101 s.thisAddress))).val +
        ((managementAccruedState s strat).storageWords (.scoped tok.toNat (.map 0 s.thisAddress))).val ∧
    (uaNav s strat tok).val + (accruedManagementFees s strat).val =
      ((managementAccruedState s strat).storageWords (.scoped strat.toNat (.map 101 s.thisAddress))).val +
        ((managementAccruedState s strat).storageWords (.scoped tok.toNat (.map 0 s.thisAddress))).val ∧
    VPMainFacts (uaFeeState s strat tok) (s.readAddrSlot aaTrancheSlot) (uaNav s strat tok)
      (uaLastNAV s) (s.readSlot lastNAVAASlot) (accruedPendingManagementFees s strat) (uaAA s strat tok).2 ∧
    VPMainFacts (uaFeeState s strat tok) (s.readAddrSlot bbTrancheSlot) (uaNav s strat tok)
      (uaLastNAV s) (s.readSlot lastNAVBBSlot) (accruedPendingManagementFees s strat) (uaBB s strat tok).2 := by
  rw [uaBody_epoch] at h
  unfold uaBody at h
  peel u s1 hacc
  obtain ⟨c0, r0, rfl⟩ := accrueManagementFee_value href hne hst hs hacc
  clear hacc
  gget lA hlA
  gget lB hlB
  rw [bindM_success] at h; obtain ⟨L, _, hsL, h⟩ := h
  obtain ⟨haL, rfl⟩ := addU_success.mp hsL
  have hF2 := (safeAddU_some haL).2
  have hL := request_add_value haL
  clear hsL haL
  peel nav s2 hnav
  have hF1 := contractValue_noWrap href (by simpa using hne) (by simpa using hnt) hst
    (by simpa using hs) (by simpa using ht) hnav
  obtain ⟨hnav1, c1, r1, rfl⟩ := contractValue_value href (by simpa using hne) (by simpa using hnt) hst
    (by simpa using hs) (by simpa using ht) hnav
  clear hnav
  have hlA' : lA = s.readSlot lastNAVAASlot := hlA.trans (managementAccruedState_readSlot s strat lastNAVAASlot (by decide) (by decide) (by decide))
  have hlB' : lB = s.readSlot lastNAVBBSlot := hlB.trans (managementAccruedState_readSlot s strat lastNAVBBSlot (by decide) (by decide) (by decide))
  have hL' : L = uaLastNAV s := by rw [hL, hlA', hlB']; rfl
  have hnav' : nav = uaNav s strat tok := hnav1
  clear hlA hlB hL hnav1
  subst hlA' hlB' hL' hnav'
  have huf : (withCallsRd (managementAccruedState s strat) c0 r0).readSlot
      IdleCDOCreditVault.unclaimedFees.slot = accruedManagementFees s strat := by
    rw [withCallsRd_readSlot]; exact managementAccrued_unclaimedFees s strat
  rw [huf] at hF1
  simp only [withCallsRd_storageWords, withCallsRd_thisAddress,
    managementAccruedState_thisAddress] at hF1
  obtain ⟨g1, g2, g3⟩ := hF1
  refine ⟨hF2, g1, g2, g3, ?_⟩
  clear g1 g2 g3 hF2
  have hF : (withCallsRd (withCallsRd (managementAccruedState s strat) c0 r0) c1 r1) =
      withCallsRd (uaFeeState s strat tok) c1 r1 := rfl
  rw [hF] at h
  gget pmf hpmf
  have hpmf' : pmf = accruedPendingManagementFees s strat :=
    hpmf.trans (by rw [withCallsRd_readSlot, uaFeeState_pendingManagementFees])
  clear hpmf
  subst hpmf'
  gaddr A hA
  gaddr B hB
  have hA' : A = s.readAddrSlot aaTrancheSlot := hA.trans (by simp)
  have hB' : B = s.readAddrSlot bbTrancheSlot := hB.trans (by simp)
  clear hA hB
  subst hA' hB'
  peel d1 sd1 hd1
  have f1 := vp_facts hd1
  obtain ⟨hv1, c2, r2, rfl⟩ := virtualPrice_value hd1
  peel d2 sd2 hd2
  have f2 := vp_facts hd2
  obtain ⟨hv2, c3, r3, rfl⟩ := virtualPrice_value hd2
  simp only [withCallsRd_withCallsRd, virtualPriceValue_withCallsRd] at hv1 hv2
  have e1 : d1 = uaAA s strat tok := hv1
  have e2 : d2 = uaBB s strat tok := hv2
  subst e1 e2
  exact ⟨f1, f2⟩

end ParetoCreditVault.Audit.Verity.Source.BackingAccountingFacts
