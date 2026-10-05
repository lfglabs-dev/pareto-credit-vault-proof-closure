import ParetoCreditVault.Audit.Verity.Source.InvRequestTranches
import ParetoCreditVault.Audit.Verity.Source.InvariantOrdinaryPrice

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Successful generated conversion uses a checked product, so its quotient is
an ordinary natural-number floor, without an EVM multiplication wrap. -/
theorem request_trancheToUnderlyings_checked_floor {s t : ContractState}
    {amount v : Uint256} {tr : Address}
    (h : IdleCDOEpochVariant._trancheToUnderlyings amount tr s = .success v t) :
    v.val = amount.val * (tranchePriceValue s tr).val / 10^18 := by
  unfold IdleCDOEpochVariant._trancheToUnderlyings at h
  peel p s1 hp
  obtain ⟨hpv,c1,r1,rfl⟩ := tranchePrice_value hp
  rw [bindM_success] at h
  obtain ⟨pr,s2,hpr,h⟩ := h
  obtain ⟨hm,rfl⟩ := mulU_success.mp hpr
  rw [bindM_success] at h
  obtain ⟨q,s3,hq,h⟩ := h
  obtain ⟨hd,rfl⟩ := divU_success.mp hq
  obtain ⟨rfl,rfl⟩ := pure_success.mp h
  rw [(safeDivU_some hd).2,(safeMulU_some hm).1,hpv]
  rfl

/-- Burning a bounded share amount and removing its rounded-down underlying
value preserves the raw checkpoint. Both subtractions are natural subtractions;
the first conclusion supplies the NAV non-underflow bound. -/
theorem request_burn_checkpoint_arithmetic {price supply nav amount und : Nat}
    (hbudget : amount ≤ supply)
    (hcheckpoint : price * supply ≤ nav * 10^18)
    (hfloor : und = amount * price / 10^18) :
    und ≤ nav ∧ price * (supply - amount) ≤ (nav - und) * 10^18 := by
  have hround : und * 10^18 ≤ amount * price := by
    rw [hfloor]
    exact Nat.div_mul_le_self _ _
  have hamount : amount * price ≤ nav * 10^18 := by
    calc
      _ ≤ supply * price := Nat.mul_le_mul_right _ hbudget
      _ = price * supply := Nat.mul_comm _ _
      _ ≤ _ := hcheckpoint
  have hund : und ≤ nav := by nlinarith
  constructor
  · exact hund
  · have hs : supply - amount + amount = supply := Nat.sub_add_cancel hbudget
    have hn : nav - und + und = nav := Nat.sub_add_cancel hund
    nlinarith

/-- The generated conversion discharges the floor premise of the burn lemma. -/
theorem request_conversion_checkpoint_bounds {s t : ContractState}
    {amount v : Uint256} {tr : Address} {nav : Nat}
    (hbudget : amount.val ≤ (supplyAt s tr).val)
    (hcheckpoint : (tranchePriceValue s tr).val * (supplyAt s tr).val ≤ nav * 10^18)
    (h : IdleCDOEpochVariant._trancheToUnderlyings amount tr s = .success v t) :
    v.val ≤ nav ∧
    (tranchePriceValue s tr).val * ((supplyAt s tr).val - amount.val) ≤ (nav - v.val) * 10^18 :=
  request_burn_checkpoint_arithmetic hbudget hcheckpoint
    (request_trancheToUnderlyings_checked_floor h)

namespace InvRequestPriceWitness
open Steps.Witness

/-- A full-closure state executes a nonzero checked conversion satisfying every
budget and checkpoint premise, with a nonzero underlying result. -/
theorem conversion_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ (1000000000000000000 : Uint256) ≠ 0 ∧
    (1000000000000000000 : Uint256).val ≤ (supplyAt s aa).val ∧
    (tranchePriceValue s aa).val * (supplyAt s aa).val ≤
      (s.readSlot lastNAVAASlot).val * 10^18 ∧
    IdleCDOEpochVariant._trancheToUnderlyings 1000000000000000000 aa s = .success v t ∧
    v ≠ 0 ∧ v.val ≤ (s.readSlot lastNAVAASlot).val ∧
    (tranchePriceValue s aa).val * ((supplyAt s aa).val - 1000000000000000000) ≤
      ((s.readSlot lastNAVAASlot).val - v.val) * 10^18 := by
  let s := InvRequestWitness.before
  have hok : okB ((IdleCDOEpochVariant._trancheToUnderlyings 1000000000000000000 aa).run s) = true := by
    decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  have hb : (1000000000000000000 : Uint256).val ≤ (supplyAt s aa).val := by decide +kernel
  have hc : (tranchePriceValue s aa).val * (supplyAt s aa).val ≤
      (s.readSlot lastNAVAASlot).val * 10^18 := by decide +kernel
  have hv := request_trancheToUnderlyings_checked_floor hr
  have hn : v ≠ 0 := by
    intro hz
    rw [hz] at hv
    have hx : 0 < (1000000000000000000 : Uint256).val * (tranchePriceValue s aa).val / 10^18 := by
      decide +kernel
    have hzv : (0 : Uint256).val = 0 := rfl
    rw [hzv] at hv
    omega
  have hbounds := request_conversion_checkpoint_bounds hb hc hr
  exact ⟨s,t,v,InvRequestWitness.before_ClosureInvD,by decide +kernel,hb,hc,hr,hn,hbounds⟩

/-- Nonzero execution witness for the checked floor theorem, with full incoming
closure included as additional support. -/
theorem checked_floor_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ (1000000000000000000 : Uint256) ≠ 0 ∧ v ≠ 0 ∧
    IdleCDOEpochVariant._trancheToUnderlyings 1000000000000000000 aa s = .success v t ∧
    v.val = (1000000000000000000 : Uint256).val * (tranchePriceValue s aa).val / 10^18 := by
  obtain ⟨s,t,v,hi,hn,hb,hc,h,hv,hu,hpost⟩ := conversion_nonvacuous
  exact ⟨s,t,v,hi,hn,hv,h,request_trancheToUnderlyings_checked_floor h⟩

/-- Strictly positive burn and underlying amounts, including genuine rounding
and a nonempty post-burn supply, satisfy all arithmetic theorem premises. -/
theorem arithmetic_nonvacuous : ∃ price supply nav amount und : Nat,
    0 < amount ∧ 0 < und ∧ amount < supply ∧ amount ≤ supply ∧
    price * supply ≤ nav * 10^18 ∧ und = amount * price / 10^18 ∧
    amount * price % 10^18 ≠ 0 ∧
    und ≤ nav ∧ price * (supply - amount) ≤ (nav - und) * 10^18 := by
  refine ⟨10^18 + 1,2,3,1,1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

end InvRequestPriceWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
