import ParetoCreditVault.Audit.Verity.Source.InvRequestPriceTail
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The actual checked conversion and withdrawal tail preserve both raw
checkpoints, whether AA or BB is selected. -/
theorem withdrawOps_preserves_checkpointPair_of_floor {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {tr : Address} {amount und : Uint256} {v : Unit}
    (hna : s.thisAddress ≠ aaOf s) (hnb : s.thisAddress ≠ bbOf s)
    (ht : aaOf s ≠ bbOf s) (htr : tr = aaOf s ∨ tr = bbOf s)
    (hi : TrancheConsistency s) (hcp : CheckpointPair s)
    (hf : und.val = amount.val * (lastSavedNAVValue s tr).val / (supplyAt s tr).val)
    (h : IdleCDOEpochVariant._withdrawOps ctx amount und tr s = .success v t) :
    CheckpointPair t := by
  have hne : s.thisAddress ≠ tr := by rcases htr with rfl | rfl <;> assumption
  have hj := withdrawOps_success hne h
  have ha : aaOf t = aaOf s := by
    apply congrArg wordToAddress
    change t.storageWords (.addr aaTrancheSlot) = s.storageWords (.addr aaTrancheSlot)
    rw [hj.sw]
    exact withdrawOps_frame s tr amount und (.addr aaTrancheSlot)
      (by simp [OwnAlias]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp)
  have hb : bbOf t = bbOf s := by
    apply congrArg wordToAddress
    change t.storageWords (.addr bbTrancheSlot) = s.storageWords (.addr bbTrancheSlot)
    rw [hj.sw]
    exact withdrawOps_frame s tr amount und (.addr bbTrancheSlot)
      (by simp [OwnAlias]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp)
  have hp (n : Nat) (hn : n = priceAASlot ∨ n = priceBBSlot) : t.readSlot n = s.readSlot n := by
    rw [readSlot_eq_sw,hj.sw]
    apply withdrawOps_frame s tr amount und (.slot n) (by simp [OwnAlias]) (by simp [WfKey])
    rcases hn with rfl | rfl <;> simp <;> decide
  have hthis : t.thisAddress = s.thisAddress := by
    obtain ⟨e,c,r,rfl⟩ := hj.exists'
    simp only [withJ_thisAddress]
    unfold withdrawOpsState updateSplitState
    dsimp only
    split <;> simp [burnSharesState,apply_ite]
  have hs (other : Address) (hno : s.thisAddress ≠ other) (hnt : other ≠ tr) :
      supplyAt t other = supplyAt s other := by
    simp only [supplyAt,if_neg hno,show t.thisAddress ≠ other from hthis ▸ hno]
    rw [hj.sw]
    exact withdrawOps_frame s tr amount und (.contractSlot other.toNat 2)
      (by simp [OwnAlias,natne hno.symm]) (by simp [WfKey]) (by simp [natne hnt])
  have hnavA : t.readSlot lastNAVAASlot =
      if tr == aaOf s then EVM.Uint256.sub (s.readSlot lastNAVAASlot) und else s.readSlot lastNAVAASlot := by
    rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw]
    exact withdrawOps_lastNAVAA s tr amount und hne
  have hnavB : t.readSlot lastNAVBBSlot =
      if tr == aaOf s then s.readSlot lastNAVBBSlot else EVM.Uint256.sub (s.readSlot lastNAVBBSlot) und := by
    rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw]
    exact withdrawOps_lastNAVBB s tr amount und hne
  rcases htr with rfl | rfl
  · have hselpre : (selectedPrice s (aaOf s)).val * (supplyAt s (aaOf s)).val ≤
        (selectedNav s (aaOf s)).val * 10^18 := by
      simpa [selectedPrice,selectedNav,aaOf,aaTrancheSlot,IdleCDOEpochVariant.AATranche,IdleCDOCreditVault.AATranche] using hcp.1
    have hsel := withdrawOps_preserves_selectedCheckpoint_of_floor hna hi.aa hselpre hf h
    have hselpost : (t.readSlot priceAASlot).val * (supplyAt t (aaOf s)).val ≤
        (t.readSlot lastNAVAASlot).val * 10^18 := by
      have he : (aaOf s == t.readAddrSlot aaTrancheSlot) = true := by
        apply beq_iff_eq.mpr
        change aaOf s = aaOf t
        exact ha.symm
      simpa only [selectedPrice,selectedNav,he,if_true] using hsel
    unfold CheckpointPair
    rw [ha,hb]
    constructor
    · exact hselpost
    · rw [hp priceBBSlot (Or.inr rfl),hs (bbOf s) hnb ht.symm,hnavB]
      simpa using hcp.2
  · have hn : bbOf s ≠ aaOf s := ht.symm
    have hselpre : (selectedPrice s (bbOf s)).val * (supplyAt s (bbOf s)).val ≤
        (selectedNav s (bbOf s)).val * 10^18 := by
      simpa [selectedPrice,selectedNav,show s.readAddrSlot aaTrancheSlot = aaOf s from rfl,hn] using hcp.2
    have hsel := withdrawOps_preserves_selectedCheckpoint_of_floor hnb hi.bb hselpre hf h
    have hselpost : (t.readSlot priceBBSlot).val * (supplyAt t (bbOf s)).val ≤
        (t.readSlot lastNAVBBSlot).val * 10^18 := by
      have hnt : bbOf s ≠ t.readAddrSlot aaTrancheSlot := by change bbOf s ≠ aaOf t; rw [ha]; exact hn
      simpa [selectedPrice,selectedNav,hnt] using hsel
    unfold CheckpointPair
    rw [ha,hb]
    constructor
    · rw [hp priceAASlot (Or.inl rfl),hs (aaOf s) hna ht,hnavA]
      simpa [hn] using hcp.1
    · exact hselpost
theorem withdrawOps_preserves_checkpointPair {s t u : ContractState}
    {ctx : Contracts.ExecutableCallContext} {tr : Address} {amount und : Uint256} {v : Unit}
    (hna : s.thisAddress ≠ aaOf s) (hnb : s.thisAddress ≠ bbOf s)
    (ht : aaOf s ≠ bbOf s) (htr : tr = aaOf s ∨ tr = bbOf s)
    (hi : TrancheConsistency s) (hcp : CheckpointPair s)
    (hc : IdleCDOEpochVariant._trancheToUnderlyings amount tr s = .success und u)
    (h : IdleCDOEpochVariant._withdrawOps ctx amount und tr s = .success v t) :
    CheckpointPair t :=
  withdrawOps_preserves_checkpointPair_of_floor hna hnb ht htr hi hcp
    (request_trancheToUnderlyings_checked_floor hc) h

namespace InvRequestPricePairWitness
open Steps.Witness

theorem nonvacuous : ∃ s t u v,
    ClosureInvD s ∧ s.thisAddress ≠ aaOf s ∧ s.thisAddress ≠ bbOf s ∧
    aaOf s ≠ bbOf s ∧ (aa = aaOf s ∨ aa = bbOf s) ∧
    TrancheConsistency s ∧ CheckpointPair s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ (1000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._trancheToUnderlyings 1000000000000000000 aa s = .success 1000000 u ∧
    IdleCDOEpochVariant._withdrawOps ctx 1000000000000000000 1000000 aa s = .success v t ∧
    CheckpointPair t := by
  let s := InvRequestWitness.before
  have hi := InvRequestWitness.before_ClosureInvD
  have ha : aa = aaOf s := by decide +kernel
  have hna := hi.1.1.1.1.deployment.cdo.ne_aa
  have hnb := hi.1.1.1.1.deployment.cdo.ne_bb
  have ht := hi.1.1.1.2.tranches_distinct
  have hcp := checkpointPair_of_InvD hi.1.1.1
  have hok : okB ((IdleCDOEpochVariant._trancheToUnderlyings 1000000000000000000 aa).run s) = true := by
    decide +kernel
  obtain ⟨q,u,hq⟩ := ok_of_okB hok
  have hc := run_success_iff.mp hq
  have hqv := request_trancheToUnderlyings_checked_floor hc
  have hx : (1000000000000000000 : Uint256).val * (lastSavedNAVValue s aa).val / (supplyAt s aa).val = 1000000 := by
    decide +kernel
  have he : q = 1000000 := by apply Core.Uint256.ext; exact hqv.trans hx
  subst q
  have hokb : okB ((IdleCDOEpochVariant._withdrawOps ctx 1000000000000000000 1000000 aa).run s) = true := by
    decide +kernel
  obtain ⟨v,t,hb⟩ := ok_of_okB hokb
  have h := run_success_iff.mp hb
  exact ⟨s,t,u,v,hi,hna,hnb,ht,Or.inl ha,hi.1.1.2,hcp,by decide +kernel,by decide +kernel,hc,h,
    withdrawOps_preserves_checkpointPair hna hnb ht (Or.inl ha) hi.1.1.2 hcp hc h⟩
theorem floor_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ s.thisAddress ≠ aaOf s ∧ s.thisAddress ≠ bbOf s ∧
    aaOf s ≠ bbOf s ∧ (aa = aaOf s ∨ aa = bbOf s) ∧
    TrancheConsistency s ∧ CheckpointPair s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ (1000000 : Uint256) ≠ 0 ∧
    (1000000 : Uint256).val = (1000000000000000000 : Uint256).val * (lastSavedNAVValue s aa).val / (supplyAt s aa).val ∧
    IdleCDOEpochVariant._withdrawOps ctx 1000000000000000000 1000000 aa s = .success v t ∧
    CheckpointPair t := by
  obtain ⟨s,t,u,v,hi,hna,hnb,ht,htr,hb,hcp,hn,hu,hc,h,hpost⟩ := nonvacuous
  have hf := request_trancheToUnderlyings_checked_floor hc
  exact ⟨s,t,v,hi,hna,hnb,ht,htr,hb,hcp,hn,hu,hf,h,
    withdrawOps_preserves_checkpointPair_of_floor hna hnb ht htr hb hcp hf h⟩
end InvRequestPricePairWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
