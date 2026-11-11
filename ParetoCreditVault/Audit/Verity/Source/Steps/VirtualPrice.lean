import ParetoCreditVault.Audit.Verity.Source.Steps.AccountingReads
import ParetoCreditVault.Audit.Verity.Source.Steps.AccountingArithmetic

set_option maxRecDepth 8192

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- Gain after the performance fee and management-fee add-back, retaining the generated signed arithmetic. -/
def accountingNetGain (s : ContractState) (nav lastNAV mgmtFees : Uint256) : Int256 :=
  let gain := Core.Int256.sub (toInt256 nav) (toInt256 lastNAV)
  let afterPerf :=
    if gain > toInt256 0 then
      Core.Int256.ofUint256
        (EVM.Uint256.sub (Core.Int256.toUint256 gain)
          (Core.Int256.toUint256 (toInt256 (EVM.Uint256.div
            (EVM.Uint256.mul (toUint256 gain) (s.readSlot IdleCDOCreditVault.fee.slot))
            IdleCDOCreditVault.FULL_ALLOC))))
    else gain
  Core.Int256.add afterPerf (toInt256 mgmtFees)

/-- Pro-rata management fee share attributed to BB inside `_virtualPriceAux`. -/
def bbFeeOf (s : ContractState) (tranche : Address) (lastNAV lastTrancheNAV mgmtFees : Uint256) : Uint256 :=
  let bbNav := if tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot then
      EVM.Uint256.sub lastNAV lastTrancheNAV
    else lastTrancheNAV
  EVM.Uint256.div (EVM.Uint256.mul mgmtFees bbNav) lastNAV

/-- Tranche allocation of `gain` (net of perf fee, before management-fee deduction), followed by
pro-rata management-fee deduction (`trancheFee = isAA ? mgmtFees - bbFee : bbFee`). -/
def trancheGainOf (s : ContractState) (tranche : Address)
    (lastNAV lastTrancheNAV mgmtFees : Uint256) (gain : Int256) : Int256 :=
  let isAA := tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot
  let bbNav := if isAA then EVM.Uint256.sub lastNAV lastTrancheNAV else lastTrancheNAV
  let bbFee := EVM.Uint256.div (EVM.Uint256.mul mgmtFees bbNav) lastNAV
  let preFeeGain :=
    if lastNAV == lastTrancheNAV then gain
    else if gain > toInt256 0 then
      let bbShare := EVM.Uint256.sub IdleCDOCreditVault.FULL_ALLOC
        (s.readSlot IdleCDOCreditVault.trancheAPRSplitRatio.slot)
      let bbGain := toInt256 (EVM.Uint256.div (EVM.Uint256.mul (toUint256 gain) bbShare)
        IdleCDOCreditVault.FULL_ALLOC)
      if isAA then
        Core.Int256.ofUint256 (EVM.Uint256.sub (Core.Int256.toUint256 gain) (Core.Int256.toUint256 bbGain))
      else bbGain
    else
      let maxBBLoss := Core.Int256.sub (toInt256 bbFee) (toInt256 bbNav)
      let bbLoss := if gain > maxBBLoss then gain else maxBBLoss
      if isAA then
        Core.Int256.ofUint256 (EVM.Uint256.sub (Core.Int256.toUint256 gain) (Core.Int256.toUint256 bbLoss))
      else bbLoss
  let trancheFee := if isAA then EVM.Uint256.sub mgmtFees bbFee else bbFee
  Core.Int256.sub preFeeGain (toInt256 trancheFee)

/-- The signed gain allocated to `tranche`. -/
def accountingTrancheGain (s : ContractState) (tranche : Address)
    (nav lastNAV lastTrancheNAV mgmtFees : Uint256) : Int256 :=
  trancheGainOf s tranche lastNAV lastTrancheNAV mgmtFees (accountingNetGain s nav lastNAV mgmtFees)

/-- Price from the tranche NAV after the signed gain. -/
def priceFinish (lastTrancheNAV : Uint256) (gain : Int256) (supply : Uint256) : Uint256 × Int256 :=
  (EVM.Uint256.div (EVM.Uint256.mul (toUint256 (Core.Int256.add (toInt256 lastTrancheNAV) gain))
    IdleCDOCreditVault.ONE_TRANCHE_TOKEN) supply, gain)

/-- Explicit price and signed gain computed solely from the pre-state and arguments. -/
def virtualPriceValue (s : ContractState) (tranche : Address)
    (nav lastNAV lastTrancheNAV mgmtFees : Uint256) : Uint256 × Int256 :=
  if supplyAt s tranche == 0 then (s.readSlot IdleCDOCreditVault.oneToken.slot, toInt256 0)
  else if lastTrancheNAV == 0 then (0, toInt256 0)
  else if Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) == toInt256 0 &&
      mgmtFees == 0 &&
      s.readSlot IdleCDOCreditVault.skipDefaultCheck.slot == 0 then
    (tranchePriceValue s tranche, toInt256 0)
  else priceFinish lastTrancheNAV
    (accountingTrancheGain s tranche nav lastNAV lastTrancheNAV mgmtFees) (supplyAt s tranche)

/-- The common tail of every non-early branch of `_virtualPriceAux`. -/
theorem vp_tail (ltn sup : Uint256) (X : Int256) {s t : ContractState} {v : Uint256 × Int256}
    (h : (do
        let n ← Stdlib.Math.addPanic (toInt256 ltn) X
        let sc ← Stdlib.Math.mulPanic (toUint256 n) IdleCDOCreditVault.ONE_TRANCHE_TOKEN
        let p ← Stdlib.Math.divPanic sc sup
        Pure.pure (p, X) : Contract (Uint256 × Int256)) s = ContractResult.success v t) :
    v = priceFinish ltn X sup ∧ t = s := by
  rw [bindM_success] at h; obtain ⟨n, s1, h1, h⟩ := h
  obtain ⟨ha, rfl⟩ := addI_success.mp h1
  obtain rfl := accounting_addI_value ha
  rw [bindM_success] at h; obtain ⟨sc, s2, h2, h⟩ := h
  obtain ⟨hb, rfl⟩ := mulU_success.mp h2
  obtain rfl := request_mul_value hb
  rw [bindM_success] at h; obtain ⟨p, s3, h3, h⟩ := h
  obtain ⟨hc, rfl⟩ := divU_success.mp h3
  obtain rfl := request_div_value hc
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  exact ⟨rfl, rfl⟩


@[simp] theorem tranchePriceValue_withCallsRd (s : ContractState) (c r) (t : Address) :
    tranchePriceValue (withCallsRd s c r) t = tranchePriceValue s t := rfl

theorem netGain_pos {s : ContractState} {nav lastNAV mgmtFees : Uint256}
    (h : Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) > toInt256 0) :
    accountingNetGain s nav lastNAV mgmtFees =
      Core.Int256.add
        (Core.Int256.ofUint256
          (EVM.Uint256.sub (Core.Int256.toUint256 (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV)))
            (Core.Int256.toUint256 (toInt256 (EVM.Uint256.div
              (EVM.Uint256.mul (toUint256 (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV)))
                (s.readSlot IdleCDOCreditVault.fee.slot))
              IdleCDOCreditVault.FULL_ALLOC)))))
        (toInt256 mgmtFees) := by
  unfold accountingNetGain
  dsimp only
  rw [if_pos h]

theorem netGain_nonpos {s : ContractState} {nav lastNAV mgmtFees : Uint256}
    (h : ¬ Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) > toInt256 0) :
    accountingNetGain s nav lastNAV mgmtFees =
      Core.Int256.add (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV)) (toInt256 mgmtFees) := by
  unfold accountingNetGain
  dsimp only
  rw [if_neg h]

theorem vpv_zeroSupply {s : ContractState} {tr : Address} {nav lastNAV ltn mf : Uint256}
    (hN : (supplyAt s tr == 0) = true) :
    virtualPriceValue s tr nav lastNAV ltn mf = (s.readSlot IdleCDOCreditVault.oneToken.slot, toInt256 0) := by
  unfold virtualPriceValue; rw [if_pos hN]

theorem vpv_zeroNav {s : ContractState} {tr : Address} {nav lastNAV ltn mf : Uint256}
    (hN : ¬ (supplyAt s tr == 0) = true) (hz : (ltn == 0) = true) :
    virtualPriceValue s tr nav lastNAV ltn mf = (0, toInt256 0) := by
  unfold virtualPriceValue; rw [if_neg hN, if_pos hz]

theorem vpv_saved {s : ContractState} {tr : Address} {nav lastNAV ltn mf : Uint256}
    (hN : ¬ (supplyAt s tr == 0) = true) (hz : ¬ (ltn == 0) = true)
    (hz2 : ((Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) == toInt256 0 && mf == 0) &&
      s.readSlot IdleCDOCreditVault.skipDefaultCheck.slot == 0) = true) :
    virtualPriceValue s tr nav lastNAV ltn mf = (tranchePriceValue s tr, toInt256 0) := by
  unfold virtualPriceValue; rw [if_neg hN, if_neg hz, if_pos hz2]

theorem vpv_main {s : ContractState} {tr : Address} {nav lastNAV ltn mf : Uint256}
    (hN : ¬ (supplyAt s tr == 0) = true) (hz : ¬ (ltn == 0) = true)
    (hz2 : ¬ ((Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) == toInt256 0 && mf == 0) &&
      s.readSlot IdleCDOCreditVault.skipDefaultCheck.slot == 0) = true) :
    virtualPriceValue s tr nav lastNAV ltn mf =
      priceFinish ltn (trancheGainOf s tr lastNAV ltn mf (accountingNetGain s nav lastNAV mf))
        (supplyAt s tr) := by
  unfold virtualPriceValue; rw [if_neg hN, if_neg hz, if_neg hz2]; rfl

set_option hygiene false in
macro "vp_fee_aa" : tactic => `(tactic| (
  repeat peelu
  astepE af haf
  subst haf
  repeat peelu
  astepE afterF hafterF
  subst hafterF
  repeat peelu
  obtain ⟨hv, rfl⟩ := vp_tail _ _ _ h
  refine ⟨?_, c, r, rfl⟩
  rw [hv]))

set_option hygiene false in
macro "vp_fee_bb" : tactic => `(tactic| (
  repeat peelu
  astepE afterF hafterF
  subst hafterF
  repeat peelu
  obtain ⟨hv, rfl⟩ := vp_tail _ _ _ h
  refine ⟨?_, c, r, rfl⟩
  rw [hv]))

set_option hygiene false in
macro "vp_split_aa " T:term : tactic => `(tactic| (
  by_cases he : (lastNAV == lastTrancheNAV) = true
  · simp only [he, if_true] at h ⊢
    vp_fee_aa
  · simp only [he, if_false, Bool.false_eq_true] at h ⊢
    by_cases hTp : $T > toInt256 0
    · simp only [hTp, if_true] at h ⊢
      gget sr hsr
      rw [withCallsRd_readSlot] at hsr
      subst hsr
      astepE bbs hbbs
      astepE pr hpr
      astepE tbu htbu
      subst hbbs hpr htbu
      vp_fee_aa
    · simp only [hTp, if_false, Bool.false_eq_true] at h ⊢
      astepE mx hmx
      by_cases hgt : $T > mx
      · rw [if_pos hgt] at h
        subst hmx
        simp only [hgt, if_true]
        vp_fee_aa
      · rw [if_neg hgt] at h
        subst hmx
        simp only [hgt, if_false, Bool.false_eq_true]
        vp_fee_aa))

set_option hygiene false in
macro "vp_split_bb " T:term : tactic => `(tactic| (
  by_cases he : (lastNAV == lastTrancheNAV) = true
  · simp only [he, if_true] at h ⊢
    vp_fee_bb
  · simp only [he, if_false, Bool.false_eq_true] at h ⊢
    by_cases hTp : $T > toInt256 0
    · simp only [hTp, if_true] at h ⊢
      gget sr hsr
      rw [withCallsRd_readSlot] at hsr
      subst hsr
      astepE bbs hbbs
      astepE pr hpr
      astepE tbu htbu
      subst hbbs hpr htbu
      vp_fee_bb
    · simp only [hTp, if_false, Bool.false_eq_true] at h ⊢
      astepE mx hmx
      by_cases hgt : $T > mx
      · rw [if_pos hgt] at h
        subst hmx
        simp only [hgt, if_true]
        vp_fee_bb
      · rw [if_neg hgt] at h
        subst hmx
        simp only [hgt, if_false, Bool.false_eq_true]
        vp_fee_bb))

set_option hygiene false in
macro "vp_tree " T0:term : tactic => `(tactic| (
  astepE T hT_mgmt
  subst hT_mgmt
  gaddr A hA
  rw [withCallsRd_readAddrSlot] at hA
  subst hA
  unfold trancheGainOf
  dsimp only
  by_cases hAt0 : (tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true
  · simp only [hAt0, if_true] at h ⊢
    astepE bnav hbnav
    subst hbnav
    repeat peelu
    astepE bfProd hbfProd
    astepE bf hbf
    subst hbfProd hbf
    vp_split_aa (Core.Int256.add $T0 (toInt256 mgmtFees))
  · simp only [hAt0, if_false, Bool.false_eq_true] at h ⊢
    repeat peelu
    astepE bfProd hbfProd
    astepE bf hbf
    subst hbfProd hbf
    vp_split_bb (Core.Int256.add $T0 (toInt256 mgmtFees))))

set_option maxHeartbeats 3200000 in
theorem virtualPrice_value {tranche : Address} {nav lastNAV lastTrancheNAV mgmtFees : Uint256}
    {s t : ContractState} {v : Uint256 × Int256}
    (h : IdleCDOCreditVault._virtualPriceAux tranche nav lastNAV lastTrancheNAV mgmtFees s =
      .success v t) :
    v = virtualPriceValue s tranche nav lastNAV lastTrancheNAV mgmtFees ∧ Frame s t := by
  unfold IdleCDOCreditVault._virtualPriceAux at h
  peel sup s1 hsupply
  obtain ⟨rfl, c, r, rfl⟩ := trancheSupply_inv hsupply
  clear hsupply
  by_cases hN : (supplyAt s tranche == 0) = true
  · simp only [hN, if_true] at h
    peel o so ho
    obtain ⟨rfl, rfl⟩ := getStorage_inv ho
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    exact ⟨(vpv_zeroSupply hN).symm, c, r, rfl⟩
  · simp only [hN, if_false, Bool.false_eq_true] at h
    peelu
    by_cases hz : (lastTrancheNAV == 0) = true
    · rw [if_pos hz] at h
      obtain ⟨rfl, rfl⟩ := pure_success.mp h
      exact ⟨(vpv_zeroNav hN hz).symm, c, r, rfl⟩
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
        exact ⟨by rw [vpv_saved hN hz hz2, hv]; rfl, _, _, rfl⟩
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
          rw [vpv_main hN hz hz2, netGain_pos hpos]
          vp_tree (Core.Int256.ofUint256
            (EVM.Uint256.sub (Core.Int256.toUint256 (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV)))
              (Core.Int256.toUint256 (toInt256 (EVM.Uint256.div
                (EVM.Uint256.mul (toUint256 (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV)))
                  (s.readSlot IdleCDOCreditVault.fee.slot))
                IdleCDOCreditVault.FULL_ALLOC)))))
        · rw [if_neg hpos] at h
          peelu
          rw [vpv_main hN hz hz2, netGain_nonpos hpos]
          vp_tree (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV))

end ParetoCreditVault.Audit.Verity.Source.Steps
