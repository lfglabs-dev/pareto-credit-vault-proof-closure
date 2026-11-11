import ParetoCreditVault.Audit.Verity.Source.InvariantOrdinaryReserve
/-! Checked checkpoint arithmetic for the generated accounting and mint helpers.
This module proves both actual accounting entry bodies preserve both raw
checkpoints. The selected-tranche mint helper has an explicit price-observation
premise. InvariantDepositPrice composes this support through both ordinary
deposit families, including empty-tranche branches. -/
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps ClaimCore
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

theorem price_tail_checkpoint (ltn sup : Uint256) (X : Int256) {s t : ContractState} {v : Uint256 × Int256}
    (h : (do
        Pure.pure PUnit.unit
        let n ← Stdlib.Math.addPanic (toInt256 ltn) X
        let sc ← Stdlib.Math.mulPanic (toUint256 n) IdleCDOCreditVault.ONE_TRANCHE_TOKEN
        let p ← Stdlib.Math.divPanic sc sup
        Pure.pure (p,X) : Contract (Uint256 × Int256)) s = .success v t) :
    v.1.val * sup.val ≤ (toUint256 (Core.Int256.add (toInt256 ltn) v.2)).val * 10^18 := by
  rw [bindM_success] at h
  obtain ⟨_,_,hu,h⟩ := h
  obtain ⟨_,rfl⟩ := pure_success.mp hu
  rw [bindM_success] at h
  obtain ⟨n,s1,h1,h⟩ := h
  obtain ⟨ha,rfl⟩ := addI_success.mp h1
  obtain rfl := accounting_addI_value ha
  rw [bindM_success] at h
  obtain ⟨sc,s2,h2,h⟩ := h
  obtain ⟨hb,rfl⟩ := mulU_success.mp h2
  rw [bindM_success] at h
  obtain ⟨p,s3,h3,h⟩ := h
  obtain ⟨hc,rfl⟩ := divU_success.mp h3
  obtain ⟨rfl,rfl⟩ := pure_success.mp h
  have hsc := (safeMulU_some hb).1
  have hp := safeDivU_some hc
  rw [hp.2,hsc]
  change ((_ * 10^18)/sup.val)*sup.val ≤ _
  exact Nat.div_mul_le_self _ _

set_option hygiene false in
macro "vp_fee_checkpoint_aa" : tactic => `(tactic| (
  repeat peelu
  astepE af haf
  subst haf
  repeat peelu
  astepE afterF hafterF
  subst hafterF
  exact price_tail_checkpoint _ _ _ h))

set_option hygiene false in
macro "vp_fee_checkpoint_bb" : tactic => `(tactic| (
  repeat peelu
  astepE afterF hafterF
  subst hafterF
  exact price_tail_checkpoint _ _ _ h))

set_option hygiene false in
macro "vp_split_checkpoint_aa" T:term : tactic => `(tactic| (
  by_cases he : (lastNAV == lastTrancheNAV) = true
  · rw [if_pos he] at h
    vp_fee_checkpoint_aa
  · rw [if_neg he] at h
    by_cases hTp : $T > toInt256 0
    · rw [if_pos hTp] at h
      gget sr hsr
      rw [withCallsRd_readSlot] at hsr
      subst hsr
      astepE bbs hbbs
      astepE pr hpr
      astepE tbu htbu
      subst hbbs hpr htbu
      vp_fee_checkpoint_aa
    · rw [if_neg hTp] at h
      astepE mx hmx
      by_cases hgt : $T > mx
      · rw [if_pos hgt] at h
        subst hmx
        vp_fee_checkpoint_aa
      · rw [if_neg hgt] at h
        subst hmx
        vp_fee_checkpoint_aa))

set_option hygiene false in
macro "vp_split_checkpoint_bb" T:term : tactic => `(tactic| (
  by_cases he : (lastNAV == lastTrancheNAV) = true
  · rw [if_pos he] at h
    vp_fee_checkpoint_bb
  · rw [if_neg he] at h
    by_cases hTp : $T > toInt256 0
    · rw [if_pos hTp] at h
      gget sr hsr
      rw [withCallsRd_readSlot] at hsr
      subst hsr
      astepE bbs hbbs
      astepE pr hpr
      astepE tbu htbu
      subst hbbs hpr htbu
      vp_fee_checkpoint_bb
    · rw [if_neg hTp] at h
      astepE mx hmx
      by_cases hgt : $T > mx
      · rw [if_pos hgt] at h
        subst hmx
        vp_fee_checkpoint_bb
      · rw [if_neg hgt] at h
        subst hmx
        vp_fee_checkpoint_bb))

set_option hygiene false in
macro "vp_checkpoint_tree" T0:term : tactic => `(tactic| (
  astepE T hT_mgmt
  subst hT_mgmt
  gaddr A hA
  rw [withCallsRd_readAddrSlot] at hA
  subst hA
  by_cases hAt0 : (tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true
  · rw [if_pos hAt0] at h
    astepE bnav hbnav
    subst hbnav
    repeat peelu
    astepE bfProd hbfProd
    astepE bf hbf
    subst hbfProd hbf
    vp_split_checkpoint_aa (Core.Int256.add $T0 (toInt256 mgmtFees))
  · rw [if_neg hAt0] at h
    repeat peelu
    astepE bfProd hbfProd
    astepE bf hbf
    subst hbfProd hbf
    vp_split_checkpoint_bb (Core.Int256.add $T0 (toInt256 mgmtFees))))


theorem virtualPrice_checkpoint {tranche : Address} {nav lastNAV lastTrancheNAV mgmtFees : Uint256}
    {s t : ContractState} {v : Uint256 × Int256}
    (hi : (tranchePriceValue s tranche).val * (supplyAt s tranche).val ≤ lastTrancheNAV.val * 10^18)
    (h : IdleCDOCreditVault._virtualPriceAux tranche nav lastNAV lastTrancheNAV mgmtFees s = .success v t) :
    v.1.val * (supplyAt s tranche).val ≤
      (toUint256 (Core.Int256.add (toInt256 lastTrancheNAV) v.2)).val * 10^18 := by
  unfold IdleCDOCreditVault._virtualPriceAux at h
  peel sup s1 hsupply
  obtain ⟨rfl, c, r, rfl⟩ := trancheSupply_inv hsupply
  clear hsupply
  by_cases hN : (supplyAt s tranche == 0) = true
  · simp only [hN, if_true] at h
    peel o so ho
    obtain ⟨rfl, rfl⟩ := getStorage_inv ho
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    have hz : supplyAt s tranche = 0 := by simpa using hN
    simp [hz]
  · simp only [hN, if_false, Bool.false_eq_true] at h
    peelu
    by_cases hz : (lastTrancheNAV == 0) = true
    · rw [if_pos hz] at h
      obtain ⟨rfl, rfl⟩ := pure_success.mp h
      simp
    · rw [if_neg hz] at h
      peelu
      astepE d hd
      gget sk hsk
      rw [withCallsRd_readSlot] at hsk
      subst hd hsk
      by_cases hz2 : ((Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) == toInt256 0 && mgmtFees == 0) &&
          s.readSlot IdleCDOCreditVault.skipDefaultCheck.slot == 0) = true
      · rw [if_pos hz2] at h
        peel sv ssv hsv
        obtain ⟨hv, c1, r1, rfl⟩ := tranchePrice_value hsv
        obtain ⟨rfl, rfl⟩ := pure_success.mp h
        rw [hv]
        have hn : toUint256 (Core.Int256.add (toInt256 lastTrancheNAV) (toInt256 0)) = lastTrancheNAV := by
          change lastTrancheNAV + 0 = lastTrancheNAV
          exact Core.Uint256.add_zero _
        simpa only [hn,tranchePriceValue_withCallsRd] using hi
      · rw [if_neg hz2] at h
        peelu
        by_cases hpos : Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) > toInt256 0
        · rw [if_pos hpos] at h
          rw [bindM_success] at h
          obtain ⟨pf, spf, hpf, h⟩ := h
          unfold IdleCDOCreditVault._performanceFee at hpf
          rw [bindM_success] at hpf
          obtain ⟨f, _, hf0, hpf⟩ := hpf
          obtain ⟨hf, rfl⟩ := getStorage_inv hf0
          rw [withCallsRd_readSlot] at hf
          subst hf
          clear hf0
          rw [bindM_success] at hpf
          obtain ⟨fp, _, hfp, hpf⟩ := hpf
          obtain ⟨ha1, rfl⟩ := mulU_success.mp hfp
          obtain rfl := request_mul_value ha1
          rw [bindM_success] at hpf
          obtain ⟨fc, _, hfc, hpf⟩ := hpf
          obtain ⟨ha2, rfl⟩ := divU_success.mp hfc
          obtain rfl := request_div_value ha2
          obtain ⟨rfl, rfl⟩ := pure_success.mp hpf
          clear hpf ha1 ha2
          peelu
          astepE T0 hT0
          subst hT0
          vp_checkpoint_tree T0
        · rw [if_neg hpos] at h
          peelu
          vp_checkpoint_tree (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV))

theorem fee_state_frame (s : ContractState) (strat tok : Address) (k : StorageKey)
    (h1 : k ≠ .slot unclaimedFeesSlot) (h2 : k ≠ .slot latestHarvestBlockSlot)
    (h3 : k ≠ .slot pendingManagementFeesSlot := by decide +kernel) :
    (uaFeeState s strat tok).storageWords k = s.storageWords k := by
  unfold uaFeeState managementAccruedState
  dsimp only
  split <;> simp [ContractState.writeSlot,h1,h2,h3]

theorem fee_state_supply (s : ContractState) (strat tok tr : Address) :
    supplyAt (uaFeeState s strat tok) tr = supplyAt s tr := by
  unfold supplyAt
  rw [(keep_feeState s strat tok).this_eq]
  split
  · exact fee_state_frame _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fee_state_frame _ _ _ _ (by simp) (by simp) (by simp)

theorem fee_state_price (s : ContractState) (strat tok tr : Address) :
    tranchePriceValue (uaFeeState s strat tok) tr = tranchePriceValue s tr := by
  have ha : (uaFeeState s strat tok).readAddrSlot IdleCDOCreditVault.AATranche.slot = s.readAddrSlot IdleCDOCreditVault.AATranche.slot :=
    congrArg wordToAddress ((keep_feeState s strat tok).keys (.addr _) trivial)
  unfold tranchePriceValue savedWord
  rw [fee_state_supply,ha]
  split
  · exact fee_state_frame _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · split
    · exact fee_state_frame _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact fee_state_frame _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option hygiene false in
macro "ua_checkpoint_tail" : tactic => `(tactic| (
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
  have hpa := virtualPrice_checkpoint (by simpa only [tranchePriceValue_withCallsRd,supplyAt_withCallsRd,fee_state_price,fee_state_supply] using ha) hd1
  obtain ⟨hv1,c2,r2,rfl⟩ := virtualPrice_value hd1
  peel d2 sd2 hd2
  have hpb := virtualPrice_checkpoint (by simpa only [tranchePriceValue_withCallsRd,supplyAt_withCallsRd,fee_state_price,fee_state_supply] using hb) hd2
  obtain ⟨hv2,c3,r3,rfl⟩ := virtualPrice_value hd2
  simp only [withCallsRd_withCallsRd,virtualPriceValue_withCallsRd] at hv1 hv2
  have e1 : d1 = uaAA s strat tok := hv1
  have e2 : d2 = uaBB s strat tok := hv2
  rw [e1] at hpa
  rw [e2] at hpb
  constructor
  · simpa only [supplyAt_withCallsRd,fee_state_supply,uaNewNavAA] using hpa
  · simpa only [supplyAt_withCallsRd,fee_state_supply,uaNewNavBB] using hpb))

theorem uaBody_price_bounds (E : Bool → Contract Unit)
    {ctx : Contracts.ExecutableCallContext} {cdo strat tok : Address}
    (href : RefinesPareto ctx cdo strat tok) {s t : ContractState} {b : Bool}
    (hne : s.thisAddress ≠ strat) (hnt : s.thisAddress ≠ tok) (hst : strat ≠ tok)
    (hs : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat)
    (ht : s.readAddrSlot IdleCDOCreditVault.token.slot = tok)
    (ha : (tranchePriceValue s (s.readAddrSlot aaTrancheSlot)).val * (supplyAt s (s.readAddrSlot aaTrancheSlot)).val ≤ (s.readSlot lastNAVAASlot).val * 10^18)
    (hb : (tranchePriceValue s (s.readAddrSlot bbTrancheSlot)).val * (supplyAt s (s.readAddrSlot bbTrancheSlot)).val ≤ (s.readSlot lastNAVBBSlot).val * 10^18)
    (h : uaBody E ctx s = .success b t) :
    (uaAA s strat tok).1.val * (supplyAt s (s.readAddrSlot aaTrancheSlot)).val ≤ (uaNewNavAA s strat tok).val * 10^18 ∧
    (uaBB s strat tok).1.val * (supplyAt s (s.readAddrSlot bbTrancheSlot)).val ≤ (uaNewNavBB s strat tok).val * 10^18 := by
  unfold uaBody at h
  peel u s1 hacc
  obtain ⟨c0, r0, rfl⟩ := accrueManagementFee_value href hne hst hs hacc
  clear hacc
  gget lA hlA
  gget lB hlB
  astepE L hL
  peel nav s2 hnav
  obtain ⟨hnav1, c1, r1, rfl⟩ := contractValue_value href (by simpa using hne) (by simpa using hnt) hst
    (by simpa using hs) (by simpa using ht) hnav
  clear hnav
  have hlA' : lA = s.readSlot lastNAVAASlot := hlA.trans (managementAccruedState_readSlot s strat lastNAVAASlot (by decide) (by decide))
  have hlB' : lB = s.readSlot lastNAVBBSlot := hlB.trans (managementAccruedState_readSlot s strat lastNAVBBSlot (by decide) (by decide))
  have hL' : L = uaLastNAV s := by rw [hL, hlA', hlB']; rfl
  have hnav' : nav = uaNav s strat tok := hnav1
  clear hlA hlB hL hnav1
  subst hlA' hlB' hL' hnav'
  dsimp only at h
  by_cases hgt : uaNav s strat tok > uaLastNAV s
  · rw [if_pos hgt] at h
    astepE gain hgain
    rw [bindM_success] at h
    obtain ⟨fa, sfa, hfa0, h⟩ := h
    unfold IdleCDOCreditVault._performanceFee at hfa0
    rw [bindM_success] at hfa0
    obtain ⟨fee, _, hfee0, hfa0⟩ := hfa0
    obtain ⟨hfee, rfl⟩ := getStorage_inv hfee0
    rw [withCallsRd_readSlot, withCallsRd_readSlot] at hfee
    clear hfee0
    rw [bindM_success] at hfa0
    obtain ⟨fp, _, hfp0, hfa0⟩ := hfa0
    obtain ⟨ha1, rfl⟩ := mulU_success.mp hfp0
    have hfp := request_mul_value ha1
    rw [bindM_success] at hfa0
    obtain ⟨fc, _, hfc0, hfa0⟩ := hfa0
    obtain ⟨ha2, rfl⟩ := divU_success.mp hfc0
    have hfa := request_div_value ha2
    obtain ⟨rfl, rfl⟩ := pure_success.mp hfa0
    clear hfa0 hfp0 hfc0 ha1 ha2
    gget uf huf
    astepE nx hnx
    peel y sy hy
    obtain rfl := setStorage_inv hy
    clear hy
    obtain ⟨cF, rF, hF⟩ : ∃ c r, (((withCallsRd (withCallsRd (managementAccruedState s strat) c0 r0) c1 r1).writeSlot
        IdleCDOCreditVault.unclaimedFees.slot nx)) = withCallsRd (uaFeeState s strat tok) c r := by
      refine ⟨c1, r1, ?_⟩
      unfold uaFeeState
      dsimp only
      rw [if_pos hgt]
      subst hnx hfa hfp hgain huf hfee
      rfl
    rw [hF] at h
    ua_checkpoint_tail
  · rw [if_neg hgt] at h
    peelu
    have hF : (withCallsRd (withCallsRd (managementAccruedState s strat) c0 r0) c1 r1) =
        withCallsRd (uaFeeState s strat tok) c1 r1 := by
      unfold uaFeeState; dsimp only; rw [if_neg hgt]; rfl
    rw [hF] at h
    ua_checkpoint_tail

theorem trancheSupplyAfterMint_bound (sup sh : Uint256) :
    (trancheSupplyAfterMint sup sh).val ≤ sup.val + sh.val := by
  unfold trancheSupplyAfterMint
  by_cases h : (sup == 0) = true
  · have hz : sup = 0 := by simpa using h
    subst sup
    rw [if_pos (by decide +kernel)]
    have he : EVM.Uint256.add (EVM.Uint256.add 0 Tokens.IdleCDOTranche.MIN_LIQUIDITY)
      (EVM.Uint256.sub sh Tokens.IdleCDOTranche.MIN_LIQUIDITY) = sh := by
      change (0 + Tokens.IdleCDOTranche.MIN_LIQUIDITY) + (sh - Tokens.IdleCDOTranche.MIN_LIQUIDITY) = sh
      rw [Core.Uint256.zero_add, Core.Uint256.add_comm,Core.Uint256.sub_add_cancel_left]
    rw [he]
    simp
  · rw [if_neg h]
    exact Nat.mod_le _ _

def selectedNav (s : ContractState) (tr : Address) : Uint256 :=
  if tr == s.readAddrSlot aaTrancheSlot then s.readSlot lastNAVAASlot else s.readSlot lastNAVBBSlot

def selectedPrice (s : ContractState) (tr : Address) : Uint256 :=
  if tr == s.readAddrSlot aaTrancheSlot then s.readSlot priceAASlot else s.readSlot priceBBSlot

theorem mintShares_checked_nav {ctx : Contracts.ExecutableCallContext}
    {tr dst : Address} {shares und : Uint256} {s t : ContractState} {x : Unit}
    (hne : s.thisAddress ≠ tr)
    (h : IdleCDOCreditVault._mintShares ctx tr dst shares und s = .success x t) :
    (selectedNav t tr).val = (selectedNav s tr).val + und.val := by
  unfold IdleCDOCreditVault._mintShares at h
  peel _y s1 hm
  unfold IdleCDOCreditVault._trancheMint at hm
  have hJ := hopCall_effect hne (fun u t w hb => tranche_mint_success hb) hm
  obtain ⟨e1,c1,r1,rfl⟩ := hJ.exists'
  peel aa s2 haa
  obtain ⟨haa',hs2⟩ := getStorageAddr_inv haa
  obtain rfl := hs2.symm
  have hOW := trancheMintState_ownWorld (s.enterHop s.thisAddress tr) dst shares
  have hn := natne hne
  have hra := hopEffect_readAddrSlot (f := fun w => trancheMintState w dst shares) hn hOW aaTrancheSlot
  have hA := hopEffect_readSlot (f := fun w => trancheMintState w dst shares) hn hOW lastNAVAASlot
  have hB := hopEffect_readSlot (f := fun w => trancheMintState w dst shares) hn hOW lastNAVBBSlot
  simp only [withJ_readAddrSlot] at haa'
  rw [hra] at haa'
  subst haa'
  by_cases he : (tr == s.readAddrSlot aaTrancheSlot) = true
  · rw [if_pos he] at h
    gget nv hnv
    peel nx sx hnx
    obtain ⟨hc,rfl⟩ := addU_success.mp hnx
    obtain rfl := setStorage_inv h
    have hx := (safeAddU_some hc).1
    unfold selectedNav
    simp only [readAddrSlot_writeSlot,withJ_readAddrSlot,hra,he,if_true,ContractState.readSlot_writeSlot_same]
    rw [hx,hnv,withJ_readSlot,hA]
  · rw [if_neg he] at h
    gget nv hnv
    peel nx sx hnx
    obtain ⟨hc,rfl⟩ := addU_success.mp hnx
    obtain rfl := setStorage_inv h
    have hx := (safeAddU_some hc).1
    unfold selectedNav
    simp only [readAddrSlot_writeSlot,withJ_readAddrSlot,hra,he,Bool.false_eq_true,if_false,ContractState.readSlot_writeSlot_same]
    rw [hx,hnv,withJ_readSlot,hB]


theorem mintAtPrice_checkpoint {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {tr dst : Address} {amount v : Uint256} (hne : s.thisAddress ≠ tr)
    (hprice : (selectedPrice s tr).val ≤ (tranchePriceValue s tr).val)
    (hi : (selectedPrice s tr).val * (supplyAt s tr).val ≤ (selectedNav s tr).val * 10^18)
    (h : IdleCDOCreditVault._mintSharesAtCurrPrice ctx amount dst tr s = .success v t) :
    (selectedPrice t tr).val * (supplyAt t tr).val ≤ (selectedNav t tr).val * 10^18 := by
  have hj := (mintSharesAtCurrPrice_success hne h).2
  have hk := (keep_mintAtPrice s amount dst tr (natne hne)).of_jrnl hj
  have htt : t.thisAddress ≠ tr := by rw [hk.this_eq]; exact hne
  have haa : t.readAddrSlot aaTrancheSlot = s.readAddrSlot aaTrancheSlot := congrArg wordToAddress (hk.keys (.addr _) trivial)
  have hprices : selectedPrice t tr = selectedPrice s tr := by
    have hpA : t.readSlot priceAASlot = s.readSlot priceAASlot := by
      rw [readSlot_eq_sw,hj.sw]
      unfold mintAtPriceState
      exact mintShares_frame _ _ _ _ _ _ (by simp [OwnAlias]) (by trivial) (by simp; decide +kernel)
    have hpB : t.readSlot priceBBSlot = s.readSlot priceBBSlot := by
      rw [readSlot_eq_sw,hj.sw]
      unfold mintAtPriceState
      exact mintShares_frame _ _ _ _ _ _ (by simp [OwnAlias]) (by trivial) (by simp; decide +kernel)
    simp only [selectedPrice,haa,hpA,hpB]
  have hsup : (supplyAt t tr).val ≤ (supplyAt s tr).val + (mintedValue s amount tr).val := by
    simp only [supplyAt,if_neg htt,if_neg hne]
    rw [hj.sw]
    unfold mintAtPriceState
    rw [mintShares_supply]
    exact trancheSupplyAfterMint_bound _ _
  unfold IdleCDOCreditVault._mintSharesAtCurrPrice at h
  peel sup s1 hsup
  obtain ⟨rfl, c1, r1, rfl⟩ := trancheSupply_inv hsup
  clear hsup
  by_cases hz : (supplyAt s tr == 0) = true
  · rw [if_pos hz] at h
    gget ot hot
    rw [withCallsRd_readSlot] at hot
    subst hot
    peel sc s2 hsc
    obtain ⟨hm, rfl⟩ := mulU_success.mp hsc
    peel mn s3 hmn
    obtain ⟨hd, rfl⟩ := divU_success.mp hmn
    repeat peelu
    peel _y s4 hms
    obtain ⟨_, rfl⟩ := pure_success.mp h
    have hnav := mintShares_checked_nav (by simpa only [withCallsRd_thisAddress] using hne) hms
    have hmn' : mn = mintedValue s amount tr := by
      rw [request_div_value hd, request_mul_value hm]
      unfold mintedValue
      rw [if_pos hz]
    have hmval := (safeMulU_some hm).1
    have hdval := (safeDivU_some hd).2
    have hsupz : supplyAt s tr = 0 := by simpa using hz
    have htpv : tranchePriceValue s tr = s.readSlot IdleCDOCreditVault.oneToken.slot := by
      unfold tranchePriceValue; rw [if_pos hsupz]
    have hsh : (selectedPrice s tr).val * (mintedValue s amount tr).val ≤ amount.val * 10^18 := by
      calc
        _ ≤ (tranchePriceValue s tr).val * (mintedValue s amount tr).val := Nat.mul_le_mul_right _ hprice
        _ ≤ amount.val * 10^18 := by
          rw [← hmn', htpv, hdval, hmval]
          change (s.readSlot IdleCDOCreditVault.oneToken.slot).val *
            ((amount.val * 10^18) / (s.readSlot IdleCDOCreditVault.oneToken.slot).val) ≤ amount.val * 10^18
          rw [Nat.mul_comm]
          exact Nat.div_mul_le_self _ _
    have hnav0 : (selectedNav s4 tr).val = (selectedNav s tr).val + amount.val := by
      simpa only [selectedNav, withCallsRd_readAddrSlot, withCallsRd_readSlot] using hnav
    rw [hprices, hnav0]
    calc
      _ ≤ (selectedPrice s tr).val * ((supplyAt s tr).val + (mintedValue s amount tr).val) := Nat.mul_le_mul_left _ hsup
      _ = (selectedPrice s tr).val * (supplyAt s tr).val + (selectedPrice s tr).val * (mintedValue s amount tr).val := Nat.mul_add _ _ _
      _ ≤ (selectedNav s tr).val * 10^18 + amount.val * 10^18 := Nat.add_le_add hi hsh
      _ = ((selectedNav s tr).val + amount.val) * 10^18 := (Nat.add_mul _ _ _).symm
  · rw [if_neg hz] at h
    peel nav snav hnav
    obtain ⟨hnavv, rfl⟩ := lastSavedNAV_value hnav
    rw [lastSavedNAVValue_withCallsRd] at hnavv
    subst hnavv
    peel pr s2 hpr
    obtain ⟨hm, rfl⟩ := mulU_success.mp hpr
    peel mn s3 hmn
    obtain ⟨hd, rfl⟩ := divU_success.mp hmn
    repeat peelu
    peel _y s4 hms
    obtain ⟨_, rfl⟩ := pure_success.mp h
    have hnav := mintShares_checked_nav (by simpa only [withCallsRd_thisAddress] using hne) hms
    have hmn' : mn = mintedValue s amount tr := by
      rw [request_div_value hd, request_mul_value hm]
      unfold mintedValue
      rw [if_neg hz]
      rfl
    have hmval := (safeMulU_some hm).1
    have hdval := (safeDivU_some hd).2
    have hnavpos : (lastSavedNAVValue s tr).val ≠ 0 := safeDivU_ne_zero hd
    have hlnav : lastSavedNAVValue s tr = selectedNav s tr := by
      simp only [lastSavedNAVValue, selectedNav]
      split <;> simp_all [aaTrancheSlot, lastNAVAASlot, lastNAVBBSlot,
        IdleCDOEpochVariant.AATranche, IdleCDOCreditVault.AATranche,
        IdleCDOEpochVariant.lastNAVAA, IdleCDOCreditVault.lastNAVAA,
        IdleCDOEpochVariant.lastNAVBB, IdleCDOCreditVault.lastNAVBB]
    have hnavp : 0 < (selectedNav s tr).val := by
      rw [hlnav] at hnavpos
      exact Nat.pos_of_ne_zero hnavpos
    have hmn_val : (mintedValue s amount tr).val =
        amount.val * (supplyAt s tr).val / (selectedNav s tr).val := by
      rw [← hmn', hdval, hmval, hlnav]
    have hround : (mintedValue s amount tr).val * (selectedNav s tr).val ≤
        amount.val * (supplyAt s tr).val := by
      rw [hmn_val]
      exact Nat.div_mul_le_self _ _
    have hsh : (selectedPrice s tr).val * (mintedValue s amount tr).val ≤ amount.val * 10^18 := by
      have hmul : ((selectedPrice s tr).val * (mintedValue s amount tr).val) * (selectedNav s tr).val ≤
          (amount.val * 10^18) * (selectedNav s tr).val := by
        calc
          ((selectedPrice s tr).val * (mintedValue s amount tr).val) * (selectedNav s tr).val
            = (selectedPrice s tr).val * ((mintedValue s amount tr).val * (selectedNav s tr).val) := by ring
          _ ≤ (selectedPrice s tr).val * (amount.val * (supplyAt s tr).val) :=
              Nat.mul_le_mul_left _ hround
          _ = amount.val * ((selectedPrice s tr).val * (supplyAt s tr).val) := by ring
          _ ≤ amount.val * ((selectedNav s tr).val * 10^18) := Nat.mul_le_mul_left _ hi
          _ = (amount.val * 10^18) * (selectedNav s tr).val := by ring
      exact Nat.le_of_mul_le_mul_right hmul hnavp
    have hnav0 : (selectedNav s4 tr).val = (selectedNav s tr).val + amount.val := by
      simpa only [selectedNav, withCallsRd_readAddrSlot, withCallsRd_readSlot] using hnav
    rw [hprices, hnav0]
    calc
      _ ≤ (selectedPrice s tr).val * ((supplyAt s tr).val + (mintedValue s amount tr).val) := Nat.mul_le_mul_left _ hsup
      _ = (selectedPrice s tr).val * (supplyAt s tr).val + (selectedPrice s tr).val * (mintedValue s amount tr).val := Nat.mul_add _ _ _
      _ ≤ (selectedNav s tr).val * 10^18 + amount.val * 10^18 := Nat.add_le_add hi hsh
      _ = ((selectedNav s tr).val + amount.val) * 10^18 := (Nat.add_mul _ _ _).symm

def CheckpointPair (s : ContractState) : Prop :=
    (s.readSlot priceAASlot).val * (supplyAt s (aaOf s)).val ≤ (s.readSlot lastNAVAASlot).val * 10^18 ∧
    (s.readSlot priceBBSlot).val * (supplyAt s (bbOf s)).val ≤ (s.readSlot lastNAVBBSlot).val * 10^18

theorem checkpointPair_of_InvD {s : ContractState} (hi : InvD s) : CheckpointPair s := by
  constructor
  · rcases hi.2.aa with hz | h
    · change _ * (Price1Proof.supplyOf s (aaOf s)).val ≤ _
      rw [hz]; simp
    · exact h.2
  · rcases hi.2.bb with hz | h
    · change _ * (Price1Proof.supplyOf s (bbOf s)).val ≤ _
      rw [hz]; simp
    · exact h.2

theorem checkpointPair_observations {s : ContractState} (hi : CheckpointPair s)
    (ht : aaOf s ≠ bbOf s) :
    (tranchePriceValue s (aaOf s)).val * (supplyAt s (aaOf s)).val ≤ (s.readSlot lastNAVAASlot).val * 10^18 ∧
    (tranchePriceValue s (bbOf s)).val * (supplyAt s (bbOf s)).val ≤ (s.readSlot lastNAVBBSlot).val * 10^18 := by
  constructor
  · by_cases hz : supplyAt s (aaOf s) = 0
    · simp [hz]
    · unfold tranchePriceValue savedWord
      rw [if_neg hz,if_pos (show aaOf s = s.readAddrSlot IdleCDOCreditVault.AATranche.slot from rfl)]
      exact hi.1
  · by_cases hz : supplyAt s (bbOf s) = 0
    · simp [hz]
    · unfold tranchePriceValue savedWord
      rw [if_neg hz,if_neg (show bbOf s ≠ s.readAddrSlot IdleCDOCreditVault.AATranche.slot from Ne.symm ht)]
      exact hi.2

theorem checkpointPair_empty {s : ContractState} (hi : CheckpointPair s) :
    EmptyOrCheckpoint s (aaOf s) priceAASlot lastNAVAASlot ∧
    EmptyOrCheckpoint s (bbOf s) priceBBSlot lastNAVBBSlot := by
  constructor
  · by_cases hz : Price1Proof.supplyOf s (aaOf s) = 0
    · exact Or.inl hz
    · exact Or.inr ⟨by have hn : (Price1Proof.supplyOf s (aaOf s)).val ≠ 0 := fun h => hz (Core.Uint256.ext h); omega,hi.1⟩
  · by_cases hz : Price1Proof.supplyOf s (bbOf s) = 0
    · exact Or.inl hz
    · exact Or.inr ⟨by have hn : (Price1Proof.supplyOf s (bbOf s)).val ≠ 0 := fun h => hz (Core.Uint256.ext h); omega,hi.2⟩

 theorem credit_accounting_preserves_checkpoints {s t : ContractState} {ctx : Contracts.ExecutableCallContext} {v : Bool}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hw : CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s)
    (ht : aaOf s ≠ bbOf s) (hi : CheckpointPair s)
    (h : IdleCDOCreditVault._updateAccounting ctx s = .success v t) : CheckpointPair t := by
  obtain ⟨ha,hb⟩ := checkpointPair_observations hi ht
  have hbody : uaBody IdleCDOCreditVault._emergencyShutdown ctx s = .success v t := by rw [← uaBody_parent]; exact h
  obtain ⟨hpa,hpb⟩ := uaBody_price_bounds _ href hw.ne_strat hw.ne_tok hw.strat_ne_tok hw.stratTok_eq hw.tok_eq ha hb hbody
  have hj := (updateAccounting_success href hw.ne_strat hw.ne_tok hw.strat_ne_tok hw.stratTok_eq hw.tok_eq h).2.2
  have hk := (keep_updateAccounting sdParent keep_sdParent s (strategyOf s) (tokenOf s)).of_jrnl hj
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hk.keys (.addr aaTrancheSlot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hk.keys (.addr bbTrancheSlot) trivial)
  have hs (tr : Address) (hn : s.thisAddress ≠ tr) : supplyAt t tr = supplyAt s tr := by
    have hnt : t.thisAddress ≠ tr := by rw [hk.this_eq]; exact hn
    simp only [supplyAt,if_neg hnt,if_neg hn]
    rw [hj.sw]
    exact updateAccounting_sw sdParent (fun _ _ _ => rfl) s (strategyOf s) (tokenOf s) _ (by simp [AccW])
  unfold CheckpointPair
  rw [haa,hbb,hs _ hw.ne_aa,hs _ hw.ne_bb]
  constructor
  · change (t.readSlot priceAASlot).val * _ ≤ (t.readSlot lastNAVAASlot).val * _
    rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw,updateAccounting_priceAA]
    have hn : t.readSlot lastNAVAASlot = uaNewNavAA s (strategyOf s) (tokenOf s) := by
      rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw]
      exact updateAccounting_lastNAVAA sdParent (fun _ => rfl) s (strategyOf s) (tokenOf s)
    rw [hn]
    split
    · simp
    · exact hpa
  · change (t.readSlot priceBBSlot).val * _ ≤ (t.readSlot lastNAVBBSlot).val * _
    rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw,updateAccounting_priceBB]
    have hn : t.readSlot lastNAVBBSlot = uaNewNavBB s (strategyOf s) (tokenOf s) := by
      rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw]
      exact updateAccounting_lastNAVBB sdParent (fun _ => rfl) s (strategyOf s) (tokenOf s)
    rw [hn]; exact hpb

 theorem epoch_accounting_preserves_checkpoints {s t : ContractState} {ctx : Contracts.ExecutableCallContext} {v : Bool}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hw : CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s)
    (ht : aaOf s ≠ bbOf s) (hi : CheckpointPair s)
    (h : IdleCDOEpochVariant._updateAccounting ctx s = .success v t) : CheckpointPair t := by
  obtain ⟨ha,hb⟩ := checkpointPair_observations hi ht
  have hbody : uaBody IdleCDOEpochVariant._emergencyShutdown ctx s = .success v t := by rw [← uaBody_epoch]; exact h
  obtain ⟨hpa,hpb⟩ := uaBody_price_bounds _ href hw.ne_strat hw.ne_tok hw.strat_ne_tok hw.stratTok_eq hw.tok_eq ha hb hbody
  have hj := (epochUpdateAccounting_success href hw.ne_strat hw.ne_tok hw.strat_ne_tok hw.stratTok_eq hw.tok_eq h).2.2
  have hk := (keep_updateAccounting sdEpoch keep_sdEpoch s (strategyOf s) (tokenOf s)).of_jrnl hj
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hk.keys (.addr aaTrancheSlot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hk.keys (.addr bbTrancheSlot) trivial)
  have hs (tr : Address) (hn : s.thisAddress ≠ tr) : supplyAt t tr = supplyAt s tr := by
    have hnt : t.thisAddress ≠ tr := by rw [hk.this_eq]; exact hn
    simp only [supplyAt,if_neg hnt,if_neg hn]
    rw [hj.sw]
    exact updateAccounting_sw sdEpoch (fun _ _ hk => sdEpoch_sw _ _ hk) s (strategyOf s) (tokenOf s) _ (by simp [AccW])
  unfold CheckpointPair
  rw [haa,hbb,hs _ hw.ne_aa,hs _ hw.ne_bb]
  constructor
  · change (t.readSlot priceAASlot).val * _ ≤ (t.readSlot lastNAVAASlot).val * _
    rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw,updateAccounting_priceAA]
    have hn : t.readSlot lastNAVAASlot = uaNewNavAA s (strategyOf s) (tokenOf s) := by
      rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw]
      exact updateAccounting_lastNAVAA sdEpoch (fun u => sdEpoch_nav_aa u) s (strategyOf s) (tokenOf s)
    rw [hn]
    split
    · simp
    · exact hpa
  · change (t.readSlot priceBBSlot).val * _ ≤ (t.readSlot lastNAVBBSlot).val * _
    rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw,updateAccounting_priceBB]
    have hn : t.readSlot lastNAVBBSlot = uaNewNavBB s (strategyOf s) (tokenOf s) := by
      rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw]
      exact updateAccounting_lastNAVBB sdEpoch (fun u => sdEpoch_nav_bb u) s (strategyOf s) (tokenOf s)
    rw [hn]; exact hpb


open Steps.Witness in
theorem credit_accounting_checkpoints_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    aaOf s ≠ bbOf s ∧ CheckpointPair s ∧
    IdleCDOCreditVault._updateAccounting ctx s = .success v t ∧ CheckpointPair t ∧
    EmptyOrCheckpoint t (aaOf t) priceAASlot lastNAVAASlot ∧
    EmptyOrCheckpoint t (bbOf t) priceBBSlot lastNAVBBSlot := by
  let s := DepositNonvacuity.before
  have hi := DepositNonvacuity.before_InvD
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hp := checkpointPair_of_InvD hi
  have hok : okB ((IdleCDOCreditVault._updateAccounting ctx).run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr : IdleCDOCreditVault._updateAccounting ctx s = .success v t := run_success_iff.mp h
  have hp' := credit_accounting_preserves_checkpoints href hi.1.deployment.cdo hi.2.tranches_distinct hp hr
  exact ⟨s,t,v,hi,href,hi.1.deployment.cdo,hi.2.tranches_distinct,hp,hr,hp',checkpointPair_empty hp'⟩

open Steps.Witness in
theorem epoch_accounting_checkpoints_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    aaOf s ≠ bbOf s ∧ CheckpointPair s ∧
    IdleCDOEpochVariant._updateAccounting ctx s = .success v t ∧ CheckpointPair t ∧
    EmptyOrCheckpoint t (aaOf t) priceAASlot lastNAVAASlot ∧
    EmptyOrCheckpoint t (bbOf t) priceBBSlot lastNAVBBSlot := by
  let s := DepositNonvacuity.before
  have hi := DepositNonvacuity.before_InvD
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hp := checkpointPair_of_InvD hi
  have hok : okB ((IdleCDOEpochVariant._updateAccounting ctx).run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr : IdleCDOEpochVariant._updateAccounting ctx s = .success v t := run_success_iff.mp h
  have hp' := epoch_accounting_preserves_checkpoints href hi.1.deployment.cdo hi.2.tranches_distinct hp hr
  exact ⟨s,t,v,hi,href,hi.1.deployment.cdo,hi.2.tranches_distinct,hp,hr,hp',checkpointPair_empty hp'⟩

open Steps.Witness in
theorem ordinary_price_support_nonvacuous : ∃ s tv tm ts p m,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧ aaOf s ≠ bbOf s ∧
    CheckpointPair s ∧
    (tranchePriceValue s (aaOf s)).val * (supplyAt s (aaOf s)).val ≤ (s.readSlot lastNAVAASlot).val * 10^18 ∧
    (tranchePriceValue s (bbOf s)).val * (supplyAt s (bbOf s)).val ≤ (s.readSlot lastNAVBBSlot).val * 10^18 ∧
    s.thisAddress ≠ aa ∧ selectedPrice s aa = tranchePriceValue s aa ∧
    (selectedPrice s aa).val * (supplyAt s aa).val ≤ (selectedNav s aa).val * 10^18 ∧
    (.slot priceAASlot : StorageKey) ≠ .slot unclaimedFeesSlot ∧
    (.slot priceAASlot : StorageKey) ≠ .slot latestHarvestBlockSlot ∧
    IdleCDOCreditVault._virtualPriceAux aa 0 0 (s.readSlot lastNAVAASlot) 0 s = .success p tv ∧
    IdleCDOCreditVault._mintSharesAtCurrPrice ctx 1000000 user aa s = .success m tm ∧
    IdleCDOCreditVault._mintShares ctx aa user 1 1 s = .success () ts ∧
    (selectedPrice tm aa).val * (supplyAt tm aa).val ≤ (selectedNav tm aa).val * 10^18 ∧
    (selectedNav ts aa).val = (selectedNav s aa).val + 1 := by
  let s := DepositNonvacuity.before
  have hi := DepositNonvacuity.before_InvD
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hp := checkpointPair_of_InvD hi
  obtain ⟨ha,hb⟩ := checkpointPair_observations hp hi.2.tranches_distinct
  have hne : s.thisAddress ≠ aa := by decide +kernel
  have hprice : selectedPrice s aa = tranchePriceValue s aa := by decide +kernel
  have hbound : (selectedPrice s aa).val * (supplyAt s aa).val ≤ (selectedNav s aa).val * 10^18 := by decide +kernel
  have hv : okB ((IdleCDOCreditVault._virtualPriceAux aa 0 0 (s.readSlot lastNAVAASlot) 0).run s) = true := by decide +kernel
  have hm : okB ((IdleCDOCreditVault._mintSharesAtCurrPrice ctx 1000000 user aa).run s) = true := by decide +kernel
  have hs : okB ((IdleCDOCreditVault._mintShares ctx aa user 1 1).run s) = true := by decide +kernel
  obtain ⟨p,tv,hv⟩ := ok_of_okB hv
  obtain ⟨m,tm,hm⟩ := ok_of_okB hm
  obtain ⟨u,ts,hs⟩ := ok_of_okB hs
  have hv' := run_success_iff.mp hv
  have hm' := run_success_iff.mp hm
  have hs' := run_success_iff.mp hs
  cases u
  exact ⟨s,tv,tm,ts,p,m,hi,href,hi.1.deployment.cdo,hi.2.tranches_distinct,hp,ha,hb,hne,hprice,hbound,
    by decide +kernel,by decide +kernel,hv',hm',hs',
    mintAtPrice_checkpoint hne (by rw [hprice]) hbound hm',mintShares_checked_nav hne hs'⟩

open Steps.Witness in
theorem uaBody_price_bounds_nonvacuous : ∃ s t b,
    RefinesPareto ctx cdo strat tok ∧ s.thisAddress ≠ strat ∧ s.thisAddress ≠ tok ∧ strat ≠ tok ∧
    s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat ∧
    s.readAddrSlot IdleCDOCreditVault.token.slot = tok ∧
    (tranchePriceValue s (s.readAddrSlot aaTrancheSlot)).val * (supplyAt s (s.readAddrSlot aaTrancheSlot)).val ≤ (s.readSlot lastNAVAASlot).val * 10^18 ∧
    (tranchePriceValue s (s.readAddrSlot bbTrancheSlot)).val * (supplyAt s (s.readAddrSlot bbTrancheSlot)).val ≤ (s.readSlot lastNAVBBSlot).val * 10^18 ∧
    uaBody IdleCDOCreditVault._emergencyShutdown ctx s = .success b t := by
  let s := DepositNonvacuity.before
  have hi := DepositNonvacuity.before_InvD
  have hp := checkpointPair_of_InvD hi
  obtain ⟨ha,hb⟩ := checkpointPair_observations hp hi.2.tranches_distinct
  have hok : okB ((IdleCDOCreditVault._updateAccounting ctx).run s) = true := by decide +kernel
  obtain ⟨b,t,h⟩ := ok_of_okB hok
  have hr : uaBody IdleCDOCreditVault._emergencyShutdown ctx s = .success b t := by
    rw [← uaBody_parent]; exact run_success_iff.mp h
  exact ⟨s,t,b,pareto_refines cdo strat tok,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,ha,hb,hr⟩

-- The checked arithmetic suffix is literally the suffix inverted in virtualPrice_checkpoint.
open Steps.Witness in
theorem price_tail_checkpoint_nonvacuous : ∃ s t v,
    (do
      Pure.pure PUnit.unit
      let n ← Stdlib.Math.addPanic (toInt256 (1000000 : Uint256)) (toInt256 0)
      let sc ← Stdlib.Math.mulPanic (toUint256 n) IdleCDOCreditVault.ONE_TRANCHE_TOKEN
      let p ← Stdlib.Math.divPanic sc (1000000 : Uint256)
      Pure.pure (p,toInt256 0) : Contract (Uint256 × Int256)) s = .success v t ∧
    v.1.val * (1000000 : Uint256).val ≤
      (toUint256 (Core.Int256.add (toInt256 (1000000 : Uint256)) v.2)).val * 10^18 := by
  let f : Contract (Uint256 × Int256) := do
    Pure.pure PUnit.unit
    let n ← Stdlib.Math.addPanic (toInt256 (1000000 : Uint256)) (toInt256 0)
    let sc ← Stdlib.Math.mulPanic (toUint256 n) IdleCDOCreditVault.ONE_TRANCHE_TOKEN
    let p ← Stdlib.Math.divPanic sc (1000000 : Uint256)
    Pure.pure (p,toInt256 0)
  have hok : okB (f.run DepositNonvacuity.before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,hr,price_tail_checkpoint _ _ _ hr⟩


/-- An empty tranche's saved accounting price cannot exceed the mint observation. -/
def EmptyMintPriceBound (s : ContractState) : Prop :=
    (supplyAt s (aaOf s) = 0 → (s.readSlot priceAASlot).val ≤ (s.readSlot IdleCDOCreditVault.oneToken.slot).val) ∧
    (supplyAt s (bbOf s) = 0 → (s.readSlot priceBBSlot).val ≤ (s.readSlot IdleCDOCreditVault.oneToken.slot).val)

theorem uaAA_empty_price {s : ContractState} {strat tok : Address}
    (hz : supplyAt s (s.readAddrSlot aaTrancheSlot) = 0) :
    (uaAA s strat tok).1 = s.readSlot IdleCDOCreditVault.oneToken.slot := by
  unfold uaAA
  have hf : (supplyAt (uaFeeState s strat tok) (s.readAddrSlot aaTrancheSlot) == 0) = true := by
    rw [fee_state_supply,hz]; decide +kernel
  rw [vpv_zeroSupply hf]
  exact fee_state_frame _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uaBB_empty_price {s : ContractState} {strat tok : Address}
    (hz : supplyAt s (s.readAddrSlot bbTrancheSlot) = 0) :
    (uaBB s strat tok).1 = s.readSlot IdleCDOCreditVault.oneToken.slot := by
  unfold uaBB
  have hf : (supplyAt (uaFeeState s strat tok) (s.readAddrSlot bbTrancheSlot) == 0) = true := by
    rw [fee_state_supply,hz]; decide +kernel
  rw [vpv_zeroSupply hf]
  exact fee_state_frame _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem credit_accounting_empty_mint_prices {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Bool}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hw : CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s)
    (h : IdleCDOCreditVault._updateAccounting ctx s = .success v t) : EmptyMintPriceBound t := by
  have hj := (updateAccounting_success href hw.ne_strat hw.ne_tok hw.strat_ne_tok hw.stratTok_eq hw.tok_eq h).2.2
  have hk := (keep_updateAccounting sdParent keep_sdParent s (strategyOf s) (tokenOf s)).of_jrnl hj
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hk.keys (.addr aaTrancheSlot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hk.keys (.addr bbTrancheSlot) trivial)
  have hs (tr : Address) (hn : s.thisAddress ≠ tr) : supplyAt t tr = supplyAt s tr := by
    have hnt : t.thisAddress ≠ tr := by rw [hk.this_eq]; exact hn
    simp only [supplyAt,if_neg hnt,if_neg hn]
    rw [hj.sw]
    exact updateAccounting_sw sdParent (fun _ _ _ => rfl) s (strategyOf s) (tokenOf s) _ (by simp [AccW])
  have hone : t.readSlot IdleCDOCreditVault.oneToken.slot = s.readSlot IdleCDOCreditVault.oneToken.slot := by
    rw [readSlot_eq_sw,hj.sw,readSlot_eq_sw]
    exact updateAccounting_sw sdParent (fun _ _ _ => rfl) s (strategyOf s) (tokenOf s) _ (by simp [AccW]; decide +kernel)
  unfold EmptyMintPriceBound
  rw [haa,hbb,hs _ hw.ne_aa,hs _ hw.ne_bb,hone]
  constructor
  · intro hz
    have hp := uaAA_empty_price (strat := strategyOf s) (tok := tokenOf s) hz
    rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw,updateAccounting_priceAA]
    split
    · exact Nat.zero_le _
    · rw [hp] <;> exact le_refl _
  · intro hz
    have hp := uaBB_empty_price (strat := strategyOf s) (tok := tokenOf s) hz
    rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw,updateAccounting_priceBB,hp] <;> exact le_refl _

theorem epoch_accounting_empty_mint_prices {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Bool}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hw : CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s)
    (h : IdleCDOEpochVariant._updateAccounting ctx s = .success v t) : EmptyMintPriceBound t := by
  have hj := (epochUpdateAccounting_success href hw.ne_strat hw.ne_tok hw.strat_ne_tok hw.stratTok_eq hw.tok_eq h).2.2
  have hk := (keep_updateAccounting sdEpoch keep_sdEpoch s (strategyOf s) (tokenOf s)).of_jrnl hj
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hk.keys (.addr aaTrancheSlot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hk.keys (.addr bbTrancheSlot) trivial)
  have hs (tr : Address) (hn : s.thisAddress ≠ tr) : supplyAt t tr = supplyAt s tr := by
    have hnt : t.thisAddress ≠ tr := by rw [hk.this_eq]; exact hn
    simp only [supplyAt,if_neg hnt,if_neg hn]
    rw [hj.sw]
    exact updateAccounting_sw sdEpoch (fun _ _ hk => sdEpoch_sw _ _ hk) s (strategyOf s) (tokenOf s) _ (by simp [AccW])
  have hone : t.readSlot IdleCDOCreditVault.oneToken.slot = s.readSlot IdleCDOCreditVault.oneToken.slot := by
    rw [readSlot_eq_sw,hj.sw,readSlot_eq_sw]
    exact updateAccounting_sw sdEpoch (fun _ _ hk => sdEpoch_sw _ _ hk) s (strategyOf s) (tokenOf s) _ (by simp [AccW]; decide +kernel)
  unfold EmptyMintPriceBound
  rw [haa,hbb,hs _ hw.ne_aa,hs _ hw.ne_bb,hone]
  constructor
  · intro hz
    have hp := uaAA_empty_price (strat := strategyOf s) (tok := tokenOf s) hz
    rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw,updateAccounting_priceAA]
    split
    · exact Nat.zero_le _
    · rw [hp] <;> exact le_refl _
  · intro hz
    have hp := uaBB_empty_price (strat := strategyOf s) (tok := tokenOf s) hz
    rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw,updateAccounting_priceBB,hp] <;> exact le_refl _

theorem mint_observation_bound {s : ContractState} {tr : Address}
    (hi : EmptyMintPriceBound s) (ht : tr = aaOf s ∨ tr = bbOf s) :
    (selectedPrice s tr).val ≤ (tranchePriceValue s tr).val := by
  have haa : aaOf s = s.readAddrSlot aaTrancheSlot := rfl
  have hbb : bbOf s = s.readAddrSlot bbTrancheSlot := rfl
  by_cases hz : supplyAt s tr = 0
  · unfold selectedPrice tranchePriceValue
    rw [if_pos hz]
    by_cases ha : (tr == s.readAddrSlot aaTrancheSlot) = true
    · have he : tr = aaOf s := by simpa only [haa,beq_iff_eq] using ha
      rw [if_pos ha]
      exact hi.1 (by rw [← he]; exact hz)
    · rw [if_neg ha]
      have he : tr = bbOf s := by
        rcases ht with ht | ht
        · have hea : (tr == s.readAddrSlot aaTrancheSlot) = true := by
            simp only [← haa,← ht,BEq.rfl]
          exact False.elim (ha hea)
        · exact ht
      exact hi.2 (by rw [← he]; exact hz)
  · unfold selectedPrice tranchePriceValue savedWord
    rw [if_neg hz]
    by_cases ha : tr = s.readAddrSlot aaTrancheSlot
    all_goals simp [beq_iff_eq,ha,aaOf,aaTrancheSlot,priceAASlot,priceBBSlot,
      IdleCDOCreditVault.AATranche,IdleCDOEpochVariant.AATranche,
      IdleCDOCreditVault.priceAA,IdleCDOCreditVault.priceBB,
      IdleCDOEpochVariant.priceAA,IdleCDOEpochVariant.priceBB]

open Steps.Witness in
theorem ua_empty_price_support_nonvacuous : ∃ s,
    supplyAt s (s.readAddrSlot aaTrancheSlot) = 0 ∧ supplyAt s (s.readAddrSlot bbTrancheSlot) = 0 ∧
    (uaAA s strat tok).1 = s.readSlot IdleCDOCreditVault.oneToken.slot ∧
    (uaBB s strat tok).1 = s.readSlot IdleCDOCreditVault.oneToken.slot := by
  let s := Verity.defaultState
  have ha : supplyAt s (s.readAddrSlot aaTrancheSlot) = 0 := by decide +kernel
  have hb : supplyAt s (s.readAddrSlot bbTrancheSlot) = 0 := by decide +kernel
  exact ⟨s,ha,hb,uaAA_empty_price ha,uaBB_empty_price hb⟩

open Steps.Witness in
theorem credit_accounting_mint_prices_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    IdleCDOCreditVault._updateAccounting ctx s = .success v t ∧ EmptyMintPriceBound t ∧
    ((selectedPrice t (aaOf t)).val ≤ (tranchePriceValue t (aaOf t)).val) ∧
    ((selectedPrice t (bbOf t)).val ≤ (tranchePriceValue t (bbOf t)).val) := by
  obtain ⟨s,t,v,hi,href,hw,ht,hp,h,_⟩ := credit_accounting_checkpoints_nonvacuous
  have he := credit_accounting_empty_mint_prices href hw h
  exact ⟨s,t,v,hi,href,hw,h,he,mint_observation_bound he (Or.inl rfl),mint_observation_bound he (Or.inr rfl)⟩

open Steps.Witness in
theorem epoch_accounting_mint_prices_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    IdleCDOEpochVariant._updateAccounting ctx s = .success v t ∧ EmptyMintPriceBound t ∧
    ((selectedPrice t (aaOf t)).val ≤ (tranchePriceValue t (aaOf t)).val) ∧
    ((selectedPrice t (bbOf t)).val ≤ (tranchePriceValue t (bbOf t)).val) := by
  obtain ⟨s,t,v,hi,href,hw,ht,hp,h,_⟩ := epoch_accounting_checkpoints_nonvacuous
  have he := epoch_accounting_empty_mint_prices href hw h
  exact ⟨s,t,v,hi,href,hw,h,he,mint_observation_bound he (Or.inl rfl),mint_observation_bound he (Or.inr rfl)⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
