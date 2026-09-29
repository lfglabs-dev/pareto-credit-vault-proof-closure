import ParetoCreditVault.Audit.Verity.Source.Steps.AccountingReads
import ParetoCreditVault.Audit.Verity.Source.Steps.AccountingArithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- Gain after the performance fee, retaining the generated signed arithmetic. -/
def accountingNetGain (s : ContractState) (nav lastNAV : Uint256) : Int256 :=
  let gain := Core.Int256.sub (toInt256 nav) (toInt256 lastNAV)
  if gain > toInt256 0 then
    Core.Int256.sub gain
      (Core.Int256.div (Core.Int256.mul gain (toInt256 (s.readSlot IdleCDOCreditVault.fee.slot)))
        (toInt256 IdleCDOCreditVault.FULL_ALLOC))
  else gain

/-- Tranche allocation of the net gain; losses exhaust BB before reaching AA. -/
def accountingTrancheGain (s : ContractState) (tranche : Address)
    (nav lastNAV lastTrancheNAV splitRatio : Uint256) : Int256 :=
  let gain := accountingNetGain s nav lastNAV
  if lastTrancheNAV == 0 then toInt256 0
  else if lastNAV == lastTrancheNAV then gain
  else if gain > toInt256 0 then
    let bbGain := Core.Int256.div
      (Core.Int256.mul gain (toInt256 (EVM.Uint256.sub IdleCDOCreditVault.FULL_ALLOC splitRatio)))
      (toInt256 IdleCDOCreditVault.FULL_ALLOC)
    if tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot then
      Core.Int256.sub gain bbGain else bbGain
  else
    let maxBBLoss := Core.Int256.neg (toInt256 (s.readSlot IdleCDOCreditVault.lastNAVBB.slot))
    let bbLoss := if gain > maxBBLoss then gain else maxBBLoss
    if tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot then
      Core.Int256.sub gain bbLoss else bbLoss

/-- Explicit price and signed gain computed solely from the pre-state and arguments. -/
def virtualPriceValue (s : ContractState) (tranche : Address)
    (nav lastNAV lastTrancheNAV splitRatio : Uint256) : Uint256 × Int256 :=
  if supplyAt s tranche == 0 then (s.readSlot IdleCDOCreditVault.oneToken.slot, toInt256 0)
  else if lastNAV == 0 && nav == 0 then (0, toInt256 0)
  else if Core.Int256.sub (toInt256 nav) (toInt256 lastNAV) == toInt256 0 &&
      s.readSlot IdleCDOCreditVault.skipDefaultCheck.slot == 0 then
    (tranchePriceValue s tranche, toInt256 0)
  else
    let gain := accountingTrancheGain s tranche nav lastNAV lastTrancheNAV splitRatio
    (EVM.Uint256.div
      (EVM.Uint256.mul (toUint256 (Core.Int256.add (toInt256 lastTrancheNAV) gain))
        IdleCDOCreditVault.ONE_TRANCHE_TOKEN) (supplyAt s tranche), gain)

/-- The generated virtual-price body equals the explicit pre-state formula;
no successful-helper hypothesis or range restriction is assumed. -/
theorem virtualPrice_value {tranche : Address} {nav lastNAV lastTrancheNAV splitRatio : Uint256}
    {s t : ContractState} {v : Uint256 × Int256}
    (h : IdleCDOCreditVault._virtualPriceAux tranche nav lastNAV lastTrancheNAV splitRatio s =
      .success v t) :
    v = virtualPriceValue s tranche nav lastNAV lastTrancheNAV splitRatio ∧ Frame s t := by
  unfold IdleCDOCreditVault._virtualPriceAux at h
  peel sup s1 hsupply
  obtain ⟨rfl, c, r, rfl⟩ := trancheSupply_inv hsupply
  clear hsupply
  repeat' (first
    | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h;
       first
       | (obtain ⟨rfl, c1, r1, rfl⟩ := tranchePrice_value hs; clear hs)
       | accounting_prim hs)
    | (split at h)
    | accounting_prim h
    | (progress dsimp only at h))
  all_goals constructor
  all_goals first
    | exact ⟨_, _, rfl⟩
    | simp_all [tranchePriceValue, savedWord, withCallsRd_readSlot, withCallsRd_readAddrSlot, supplyAt_withCallsRd,
        Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true, bne_iff_ne,
        ite_true, ite_false, virtualPriceValue, accountingTrancheGain, accountingNetGain,
        IdleCDOCreditVault.oneToken, IdleCDOCreditVault.skipDefaultCheck,
        IdleCDOCreditVault.fee, IdleCDOCreditVault.AATranche, IdleCDOCreditVault.lastNAVBB]

end ParetoCreditVault.Audit.Verity.Source.Steps
