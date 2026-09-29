import ParetoCreditVault.Audit.Verity.Source.Steps.AccountingReads
import ParetoCreditVault.Audit.Verity.Source.Steps.AccountingArithmetic

set_option maxRecDepth 8192

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- Gain after the performance fee, retaining the generated signed arithmetic. -/
def accountingNetGain (s : ContractState) (nav lastNAV : Uint256) : Int256 :=
  let gain := Core.Int256.sub (toInt256 nav) (toInt256 lastNAV)
  if gain > toInt256 0 then
    Core.Int256.sub gain
      (Core.Int256.mul gain (toInt256 (s.readSlot IdleCDOCreditVault.fee.slot)) /
        toInt256 IdleCDOCreditVault.FULL_ALLOC)
  else gain

/-- Tranche allocation of a net gain; losses exhaust BB before reaching AA. -/
def trancheGainOf (s : ContractState) (tranche : Address)
    (lastNAV lastTrancheNAV splitRatio : Uint256) (gain : Int256) : Int256 :=
  if lastTrancheNAV == 0 then toInt256 0
  else if lastNAV == lastTrancheNAV then gain
  else if gain > toInt256 0 then
    let bbGain := Core.Int256.mul gain (toInt256 (EVM.Uint256.sub IdleCDOCreditVault.FULL_ALLOC splitRatio)) /
      toInt256 IdleCDOCreditVault.FULL_ALLOC
    if tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot then
      Core.Int256.sub gain bbGain else bbGain
  else
    let maxBBLoss := Core.Int256.neg (toInt256 (s.readSlot IdleCDOCreditVault.lastNAVBB.slot))
    let bbLoss := if gain > maxBBLoss then gain else maxBBLoss
    if tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot then
      Core.Int256.sub gain bbLoss else bbLoss

/-- The signed gain allocated to `tranche`. -/
def accountingTrancheGain (s : ContractState) (tranche : Address)
    (nav lastNAV lastTrancheNAV splitRatio : Uint256) : Int256 :=
  trancheGainOf s tranche lastNAV lastTrancheNAV splitRatio (accountingNetGain s nav lastNAV)

/-- Price from the tranche NAV after the signed gain. -/
def priceFinish (lastTrancheNAV : Uint256) (gain : Int256) (supply : Uint256) : Uint256 × Int256 :=
  (EVM.Uint256.div (EVM.Uint256.mul (toUint256 (Core.Int256.add (toInt256 lastTrancheNAV) gain))
    IdleCDOCreditVault.ONE_TRANCHE_TOKEN) supply, gain)

/-- Explicit price and signed gain computed solely from the pre-state and arguments. -/
def virtualPriceValue (s : ContractState) (tranche : Address)
    (nav lastNAV lastTrancheNAV splitRatio : Uint256) : Uint256 × Int256 :=
  if supplyAt s tranche == 0 then (s.readSlot IdleCDOCreditVault.oneToken.slot, toInt256 0)
  else if lastNAV == 0 && nav == 0 then (0, toInt256 0)
  else if Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) == toInt256 0 &&
      s.readSlot IdleCDOCreditVault.skipDefaultCheck.slot == 0 then
    (tranchePriceValue s tranche, toInt256 0)
  else priceFinish lastTrancheNAV
    (accountingTrancheGain s tranche nav lastNAV lastTrancheNAV splitRatio) (supplyAt s tranche)

/-- The common tail of every non-early branch of `_virtualPriceAux`. -/
theorem vp_tail (ltn sup : Uint256) (X : Int256) {s t : ContractState} {v : Uint256 × Int256}
    (h : (do
        Pure.pure PUnit.unit
        let n ← Stdlib.Math.addPanic (toInt256 ltn) X
        let sc ← Stdlib.Math.mulPanic (toUint256 n) IdleCDOCreditVault.ONE_TRANCHE_TOKEN
        let p ← Stdlib.Math.divPanic sc sup
        Pure.pure (p, X) : Contract (Uint256 × Int256)) s = ContractResult.success v t) :
    v = priceFinish ltn X sup ∧ t = s := by
  rw [bindM_success] at h; obtain ⟨_, _, hu, h⟩ := h
  obtain ⟨-, rfl⟩ := pure_success.mp hu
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

theorem netGain_pos {s : ContractState} {nav lastNAV : Uint256}
    (h : Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) > toInt256 0) :
    accountingNetGain s nav lastNAV =
      Core.Int256.sub (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV))
        (Core.Int256.mul (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV))
          (toInt256 (s.readSlot IdleCDOCreditVault.fee.slot)) / toInt256 IdleCDOCreditVault.FULL_ALLOC) := by
  unfold accountingNetGain
  dsimp only
  rw [if_pos h]

theorem netGain_nonpos {s : ContractState} {nav lastNAV : Uint256}
    (h : ¬ Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) > toInt256 0) :
    accountingNetGain s nav lastNAV = Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) := by
  unfold accountingNetGain
  dsimp only
  rw [if_neg h]

theorem vpv_zeroSupply {s : ContractState} {tr : Address} {nav lastNAV ltn sr : Uint256}
    (hN : (supplyAt s tr == 0) = true) :
    virtualPriceValue s tr nav lastNAV ltn sr = (s.readSlot IdleCDOCreditVault.oneToken.slot, toInt256 0) := by
  unfold virtualPriceValue; rw [if_pos hN]

theorem vpv_zeroNav {s : ContractState} {tr : Address} {nav lastNAV ltn sr : Uint256}
    (hN : ¬ (supplyAt s tr == 0) = true) (hz : (lastNAV == 0 && nav == 0) = true) :
    virtualPriceValue s tr nav lastNAV ltn sr = (0, toInt256 0) := by
  unfold virtualPriceValue; rw [if_neg hN, if_pos hz]

theorem vpv_saved {s : ContractState} {tr : Address} {nav lastNAV ltn sr : Uint256}
    (hN : ¬ (supplyAt s tr == 0) = true) (hz : ¬ (lastNAV == 0 && nav == 0) = true)
    (hz2 : (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) == toInt256 0 &&
      s.readSlot IdleCDOCreditVault.skipDefaultCheck.slot == 0) = true) :
    virtualPriceValue s tr nav lastNAV ltn sr = (tranchePriceValue s tr, toInt256 0) := by
  unfold virtualPriceValue; rw [if_neg hN, if_neg hz, if_pos hz2]

theorem vpv_main {s : ContractState} {tr : Address} {nav lastNAV ltn sr : Uint256}
    (hN : ¬ (supplyAt s tr == 0) = true) (hz : ¬ (lastNAV == 0 && nav == 0) = true)
    (hz2 : ¬ (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) == toInt256 0 &&
      s.readSlot IdleCDOCreditVault.skipDefaultCheck.slot == 0) = true) :
    virtualPriceValue s tr nav lastNAV ltn sr =
      priceFinish ltn (trancheGainOf s tr lastNAV ltn sr (accountingNetGain s nav lastNAV))
        (supplyAt s tr) := by
  unfold virtualPriceValue; rw [if_neg hN, if_neg hz, if_neg hz2]; rfl

set_option hygiene false in
macro "vp_tree" T:term : tactic => `(tactic| (
  gaddr A hA
  rw [withCallsRd_readAddrSlot] at hA
  subst hA
  by_cases hl0 : (lastTrancheNAV == 0) = true
  · rw [if_pos hl0] at h
    obtain ⟨hv, rfl⟩ := vp_tail _ _ _ h
    refine ⟨?_, c, r, rfl⟩
    rw [hv]
    simp only [trancheGainOf, hl0, if_true, if_false, Bool.false_eq_true, ↓reduceIte]
  · rw [if_neg hl0] at h
    by_cases he : (lastNAV == lastTrancheNAV) = true
    · rw [if_pos he] at h
      obtain ⟨hv, rfl⟩ := vp_tail _ _ _ h
      refine ⟨?_, c, r, rfl⟩
      rw [hv]
      simp only [trancheGainOf, hl0, he, if_true, if_false, Bool.false_eq_true]
    · rw [if_neg he] at h
      by_cases hTp : $T > toInt256 0
      · rw [if_pos hTp] at h
        astepE bb hbb
        astepE pr hpr
        astepE tb htb
        subst hbb hpr htb
        by_cases hAt : (tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true
        · rw [if_pos hAt] at h
          astepE g hg
          subst hg
          obtain ⟨hv, rfl⟩ := vp_tail _ _ _ h
          refine ⟨?_, c, r, rfl⟩
          rw [hv]
          simp only [trancheGainOf, hl0, he, hTp, hAt, if_true, if_false, Bool.false_eq_true]
        · rw [if_neg hAt] at h
          obtain ⟨hv, rfl⟩ := vp_tail _ _ _ h
          refine ⟨?_, c, r, rfl⟩
          rw [hv]
          simp only [trancheGainOf, hl0, he, hTp, hAt, if_true, if_false, Bool.false_eq_true]
      · rw [if_neg hTp] at h
        gget lb hlb
        rw [withCallsRd_readSlot] at hlb
        subst hlb
        astepE mx hmx
        subst hmx
        by_cases hgt : $T > Core.Int256.neg (toInt256 (s.readSlot IdleCDOCreditVault.lastNAVBB.slot))
        · rw [if_pos hgt] at h
          peelu
          by_cases hAt : (tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true
          · rw [if_pos hAt] at h
            astepE g hg
            subst hg
            obtain ⟨hv, rfl⟩ := vp_tail _ _ _ h
            refine ⟨?_, c, r, rfl⟩
            rw [hv]
            simp only [trancheGainOf, hl0, he, hTp, hgt, hAt, if_true, if_false, Bool.false_eq_true]
          · rw [if_neg hAt] at h
            obtain ⟨hv, rfl⟩ := vp_tail _ _ _ h
            refine ⟨?_, c, r, rfl⟩
            rw [hv]
            simp only [trancheGainOf, hl0, he, hTp, hgt, hAt, if_true, if_false, Bool.false_eq_true]
        · rw [if_neg hgt] at h
          peelu
          by_cases hAt : (tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true
          · rw [if_pos hAt] at h
            astepE g hg
            subst hg
            obtain ⟨hv, rfl⟩ := vp_tail _ _ _ h
            refine ⟨?_, c, r, rfl⟩
            rw [hv]
            simp only [trancheGainOf, hl0, he, hTp, hgt, hAt, if_true, if_false, Bool.false_eq_true]
          · rw [if_neg hAt] at h
            obtain ⟨hv, rfl⟩ := vp_tail _ _ _ h
            refine ⟨?_, c, r, rfl⟩
            rw [hv]
            simp only [trancheGainOf, hl0, he, hTp, hgt, hAt, if_true, if_false, Bool.false_eq_true]))

set_option maxHeartbeats 1600000 in
theorem virtualPrice_value {tranche : Address} {nav lastNAV lastTrancheNAV splitRatio : Uint256}
    {s t : ContractState} {v : Uint256 × Int256}
    (h : IdleCDOCreditVault._virtualPriceAux tranche nav lastNAV lastTrancheNAV splitRatio s =
      .success v t) :
    v = virtualPriceValue s tranche nav lastNAV lastTrancheNAV splitRatio ∧ Frame s t := by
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
    by_cases hz : (lastNAV == 0 && nav == 0) = true
    · rw [if_pos hz] at h
      obtain ⟨rfl, rfl⟩ := pure_success.mp h
      exact ⟨(vpv_zeroNav hN hz).symm, c, r, rfl⟩
    · rw [if_neg hz] at h
      peelu
      astepE d hd
      gget sk hsk
      rw [withCallsRd_readSlot] at hsk
      subst hd hsk
      by_cases hz2 : (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) == toInt256 0 &&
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
          gget f hf
          rw [withCallsRd_readSlot] at hf
          subst hf
          astepE fp hfp
          astepE fc hfc
          astepE T hT
          peelu
          rw [vpv_main hN hz hz2, netGain_pos hpos, ← hfp, ← hfc, ← hT]
          vp_tree T
        · rw [if_neg hpos] at h
          peelu
          rw [vpv_main hN hz hz2, netGain_nonpos hpos]
          vp_tree (Core.Int256.sub (toInt256 nav) (toInt256 lastNAV))

end ParetoCreditVault.Audit.Verity.Source.Steps
