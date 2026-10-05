import ParetoCreditVault.Audit.Verity.Source.InvRequestPrice
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The generated burn guard and incoming tranche conservation provide the
share-to-supply bound needed by the checkpoint argument. -/
theorem withdrawOps_checked_amount_bound {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {tr : Address} {amount und : Uint256} {v : Unit}
    (hne : s.thisAddress ≠ tr) (hi : TokenConsistency s tr 0 2)
    (h : IdleCDOEpochVariant._withdrawOps ctx amount und tr s = .success v t) :
    amount.val ≤ (supplyAt s tr).val := by
  unfold IdleCDOEpochVariant._withdrawOps at h
  peel sender s0 hs
  obtain ⟨rfl,hs0⟩ := msgSender_inv hs
  obtain rfl := hs0.symm
  peel _b s1 hb
  unfold IdleCDOEpochVariant._trancheBurn at hb
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hne).mp hb
  have hb := tranche_burn_balance_guard hq
  have hs := hb.trans (active_balance_le_supply (tokenConsistency_enterHop hi) s.sender)
  unfold supplyAt
  rw [if_neg hne]
  simpa only [ContractState.readSlot,ContractState.storage,ClaimCore.enterHop_slot] using hs

/-- Selected saved NAV after the summary burn/split tail. -/
theorem withdrawOps_selectedNav (s : ContractState) (tr : Address) (amount und : Uint256)
    (hne : s.thisAddress ≠ tr) :
    selectedNav (withdrawOpsState s tr amount und) tr = EVM.Uint256.sub (selectedNav s tr) und := by
  have ha : (withdrawOpsState s tr amount und).readAddrSlot aaTrancheSlot = s.readAddrSlot aaTrancheSlot :=
    congrArg wordToAddress (withdrawOps_frame s tr amount und (.addr aaTrancheSlot)
      (by simp [OwnAlias]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp))
  unfold selectedNav
  rw [ha,withdrawOps_lastNAVAA s tr amount und hne,withdrawOps_lastNAVBB s tr amount und hne]
  split <;> simp_all

/-- A successful checked conversion and the actual withdrawal burn preserve
its selected checkpoint. The empty-supply case follows from the burn guard,
so no extra saved-price equality hypothesis is imposed. -/
theorem withdrawOps_preserves_selectedCheckpoint_of_floor {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {tr : Address} {amount und : Uint256} {v : Unit}
    (hne : s.thisAddress ≠ tr) (hi : TokenConsistency s tr 0 2)
    (hcp : (selectedPrice s tr).val * (supplyAt s tr).val ≤ (selectedNav s tr).val * 10^18)
    (hf : und.val = amount.val * (tranchePriceValue s tr).val / 10^18)
    (h : IdleCDOEpochVariant._withdrawOps ctx amount und tr s = .success v t) :
    (selectedPrice t tr).val * (supplyAt t tr).val ≤ (selectedNav t tr).val * 10^18 := by
  have hb := withdrawOps_checked_amount_bound hne hi h
  have hprod : amount.val * (tranchePriceValue s tr).val = amount.val * (selectedPrice s tr).val := by
    by_cases hz : supplyAt s tr = 0
    · have ha : amount.val = 0 := by rw [hz] at hb; change amount.val ≤ 0 at hb; omega
      simp [ha]
    · simp only [tranchePriceValue,savedWord,if_neg hz,selectedPrice]
      split <;> simp_all [aaTrancheSlot,priceAASlot,priceBBSlot,IdleCDOCreditVault.AATranche,IdleCDOCreditVault.priceAA,IdleCDOCreditVault.priceBB]
  rw [hprod] at hf
  have hbounds := request_burn_checkpoint_arithmetic hb hcp hf
  have hj := withdrawOps_success hne h
  obtain ⟨e,c,r,rfl⟩ := hj.exists'
  have haa : (withdrawOpsState s tr amount und).readAddrSlot aaTrancheSlot = s.readAddrSlot aaTrancheSlot :=
    congrArg wordToAddress (withdrawOps_frame s tr amount und (.addr aaTrancheSlot)
      (by simp [OwnAlias]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp))
  have hpA : (withdrawOpsState s tr amount und).readSlot priceAASlot = s.readSlot priceAASlot :=
    withdrawOps_frame s tr amount und (.slot priceAASlot) (by simp [OwnAlias]) (by simp [WfKey]) (by simp; decide)
  have hpB : (withdrawOpsState s tr amount und).readSlot priceBBSlot = s.readSlot priceBBSlot :=
    withdrawOps_frame s tr amount und (.slot priceBBSlot) (by simp [OwnAlias]) (by simp [WfKey]) (by simp; decide)
  have hprice : selectedPrice (withJ (withdrawOpsState s tr amount und) e c r) tr = selectedPrice s tr := by
    simp only [selectedPrice,withJ_readAddrSlot,withJ_readSlot,haa,hpA,hpB]
  have hthis : (withdrawOpsState s tr amount und).thisAddress = s.thisAddress := by
    unfold withdrawOpsState updateSplitState
    dsimp only
    split <;> simp [burnSharesState,apply_ite]
  have hsupply : (supplyAt (withJ (withdrawOpsState s tr amount und) e c r) tr).val =
      (supplyAt s tr).val - amount.val := by
    simp only [supplyAt,withJ_thisAddress,hthis,if_neg hne,withJ_storageWords]
    rw [withdrawOps_supply]
    exact Core.Uint256.subNoWrap (by simpa only [supplyAt,if_neg hne] using hb)
  have hnav : (selectedNav (withJ (withdrawOpsState s tr amount und) e c r) tr).val =
      (selectedNav s tr).val - und.val := by
    simp only [selectedNav,withJ_readAddrSlot,withJ_readSlot]
    change (selectedNav (withdrawOpsState s tr amount und) tr).val = _
    rw [withdrawOps_selectedNav s tr amount und hne]
    exact Core.Uint256.subNoWrap hbounds.1
  rw [hprice,hsupply,hnav]
  exact hbounds.2
theorem withdrawOps_preserves_selectedCheckpoint {s t u : ContractState}
    {ctx : Contracts.ExecutableCallContext} {tr : Address} {amount und : Uint256} {v : Unit}
    (hne : s.thisAddress ≠ tr) (hi : TokenConsistency s tr 0 2)
    (hcp : (selectedPrice s tr).val * (supplyAt s tr).val ≤ (selectedNav s tr).val * 10^18)
    (hc : IdleCDOEpochVariant._trancheToUnderlyings amount tr s = .success und u)
    (h : IdleCDOEpochVariant._withdrawOps ctx amount und tr s = .success v t) :
    (selectedPrice t tr).val * (supplyAt t tr).val ≤ (selectedNav t tr).val * 10^18 :=
  withdrawOps_preserves_selectedCheckpoint_of_floor hne hi hcp
    (request_trancheToUnderlyings_checked_floor hc) h

namespace InvRequestPriceTailWitness
open Steps.Witness

/-- Successful generated conversion and burn from the same full-closure state,
with every selected-checkpoint hypothesis and nonzero shares/underlyings. -/
theorem selected_checkpoint_nonvacuous : ∃ s t u v,
    ClosureInvD s ∧ s.thisAddress ≠ aa ∧ TokenConsistency s aa 0 2 ∧
    (selectedPrice s aa).val * (supplyAt s aa).val ≤ (selectedNav s aa).val * 10^18 ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ (1000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._trancheToUnderlyings 1000000000000000000 aa s = .success 1000000 u ∧
    IdleCDOEpochVariant._withdrawOps ctx 1000000000000000000 1000000 aa s = .success v t ∧
    (selectedPrice t aa).val * (supplyAt t aa).val ≤ (selectedNav t aa).val * 10^18 := by
  let s := InvRequestWitness.before
  have hi := InvRequestWitness.before_ClosureInvD
  have ha : aaOf s = aa := by decide +kernel
  have ht : TokenConsistency s aa 0 2 := by
    rw [← ha]; exact hi.1.1.2.aa
  have hne : s.thisAddress ≠ aa := by decide +kernel
  have hp : (selectedPrice s aa).val * (supplyAt s aa).val ≤ (selectedNav s aa).val * 10^18 := by
    decide +kernel
  have hok : okB ((IdleCDOEpochVariant._trancheToUnderlyings 1000000000000000000 aa).run s) = true := by
    decide +kernel
  obtain ⟨q,u,hq⟩ := ok_of_okB hok
  have hc := run_success_iff.mp hq
  have hqv := request_trancheToUnderlyings_checked_floor hc
  have hx : (1000000000000000000 : Uint256).val * (tranchePriceValue s aa).val / 10^18 = 1000000 := by
    decide +kernel
  have he : q = 1000000 := by apply Core.Uint256.ext; exact hqv.trans hx
  subst q
  have hokb : okB ((IdleCDOEpochVariant._withdrawOps ctx 1000000000000000000 1000000 aa).run s) = true := by
    decide +kernel
  obtain ⟨v,t,hb⟩ := ok_of_okB hokb
  have h := run_success_iff.mp hb
  exact ⟨s,t,u,v,hi,hne,ht,hp,by decide +kernel,by decide +kernel,hc,h,
    withdrawOps_preserves_selectedCheckpoint hne ht hp hc h⟩

/-- The same generated burn witnesses the amount-bound theorem. -/
theorem amount_bound_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ s.thisAddress ≠ aa ∧ TokenConsistency s aa 0 2 ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ (1000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._withdrawOps ctx 1000000000000000000 1000000 aa s = .success v t ∧
    (1000000000000000000 : Uint256).val ≤ (supplyAt s aa).val := by
  obtain ⟨s,t,u,v,hi,hne,ht,hp,hn,hu,hc,h,hpost⟩ := selected_checkpoint_nonvacuous
  exact ⟨s,t,v,hi,hne,ht,hn,hu,h,withdrawOps_checked_amount_bound hne ht h⟩

/-- The summary NAV projection is exercised by the same nonzero actual tail. -/
theorem selected_nav_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ s.thisAddress ≠ aa ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ (1000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._withdrawOps ctx 1000000000000000000 1000000 aa s = .success v t ∧
    selectedNav (withdrawOpsState s aa 1000000000000000000 1000000) aa =
      EVM.Uint256.sub (selectedNav s aa) 1000000 := by
  obtain ⟨s,t,u,v,hi,hne,ht,hp,hn,hu,hc,h,hpost⟩ := selected_checkpoint_nonvacuous
  exact ⟨s,t,v,hi,hne,hn,hu,h,withdrawOps_selectedNav s aa 1000000000000000000 1000000 hne⟩

theorem floor_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ s.thisAddress ≠ aa ∧ TokenConsistency s aa 0 2 ∧
    (selectedPrice s aa).val * (supplyAt s aa).val ≤ (selectedNav s aa).val * 10^18 ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ (1000000 : Uint256) ≠ 0 ∧
    (1000000 : Uint256).val = (1000000000000000000 : Uint256).val * (tranchePriceValue s aa).val / 10^18 ∧
    IdleCDOEpochVariant._withdrawOps ctx 1000000000000000000 1000000 aa s = .success v t ∧
    (selectedPrice t aa).val * (supplyAt t aa).val ≤ (selectedNav t aa).val * 10^18 := by
  obtain ⟨s,t,u,v,hi,hne,ht,hp,hn,hu,hc,h,hpost⟩ := selected_checkpoint_nonvacuous
  have hf := request_trancheToUnderlyings_checked_floor hc
  exact ⟨s,t,v,hi,hne,ht,hp,hn,hu,hf,h,
    withdrawOps_preserves_selectedCheckpoint_of_floor hne ht hp hf h⟩
end InvRequestPriceTailWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
