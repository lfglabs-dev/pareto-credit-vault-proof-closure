import ParetoCreditVault.Audit.Verity.Source.InvRequestPricePrefix
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Financial observations linking checked conversion, accounting and burn.
The coordinates are fixed across dispatch; supplies use parked tranche worlds. -/
def RequestPriceKey (aa bb : Address) (k : StorageKey) : Prop :=
  k = .slot priceAASlot ∨ k = .slot priceBBSlot ∨
  k = .slot lastNAVAASlot ∨ k = .slot lastNAVBBSlot ∨
  k = .addr aaTrancheSlot ∨ k = .addr bbTrancheSlot ∨
  k = .slot IdleCDOCreditVault.oneToken.slot ∨
  k = .contractSlot aa.toNat 2 ∨ k = .contractSlot bb.toNat 2

def RequestPriceFrame (aa bb : Address) (s t : ContractState) : Prop :=
  ∀ k, RequestPriceKey aa bb k → t.storageWords k = s.storageWords k

theorem requestPriceFrame_trans {aa bb : Address} {s t u : ContractState}
    (h : RequestPriceFrame aa bb s t) (g : RequestPriceFrame aa bb t u) :
    RequestPriceFrame aa bb s u := fun k hk => (g k hk).trans (h k hk)

theorem requestPriceFrame_withJ (s : ContractState) (aa bb : Address) e c r :
    RequestPriceFrame aa bb s (withJ s e c r) := by intro k hk; rfl

/-- Both actual strategy dispatches frame the observations needed to carry
an earlier checked conversion into the generated burn. -/
theorem strategyRequestWithdraw_priceFrame
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {v : Unit} {amount principal : Uint256} {user : Address}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant._strategyRequestWithdraw ctx strat amount user principal s = .success v t) :
    RequestPriceFrame aa bb s t := by
  have hj := strategyRequestWithdraw_hop href hw h
  intro k hk
  rw [hj.sw]
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply strategyWithdrawHop_frame
  all_goals first
    | simp [OwnAlias,natne hw.ne_aa.symm,natne hw.ne_bb.symm]
    | simp [WfKey,StorageKey.isPlainNonSlot]
    | simp [StratReqW]

theorem strategyRequestInstantWithdraw_priceFrame
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {v : Unit} {amount : Uint256} {user : Address}
    (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx strat amount user s = .success v t) :
    RequestPriceFrame aa bb s t := by
  have hj := strategyRequestInstantWithdraw_hop hw h
  intro k hk
  rw [hj.sw]
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply strategyInstantHop_frame
  all_goals first
    | simp [OwnAlias,natne hw.ne_aa.symm,natne hw.ne_bb.symm]
    | simp [WfKey,StorageKey.isPlainNonSlot]
    | simp [StratReqW]

/-- Journal and non-financial scalar writes preserve all dispatch observations. -/
theorem requestPriceFrame_writeSlot {aa bb : Address} {s : ContractState} {n : Nat} (v : Uint256)
    (hn : n ≠ priceAASlot ∧ n ≠ priceBBSlot ∧ n ≠ lastNAVAASlot ∧ n ≠ lastNAVBBSlot ∧ n ≠ IdleCDOCreditVault.oneToken.slot) :
    RequestPriceFrame aa bb s (s.writeSlot n v) := by
  intro k hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [ContractState.storageWords_writeSlot,Ne.symm hn.1,Ne.symm hn.2.1,
    Ne.symm hn.2.2.1,Ne.symm hn.2.2.2.1,Ne.symm hn.2.2.2.2]

/-- The observed conversion price is identical after dispatch, including the
empty-tranche fallback. -/
theorem requestPriceFrame_conversionPrice {s t : ContractState} {aa bb tr : Address}
    (h : RequestPriceFrame aa bb s t) (hthis : t.thisAddress = s.thisAddress)
    (hne : s.thisAddress ≠ tr) (htr : tr = aa ∨ tr = bb) :
    tranchePriceValue t tr = tranchePriceValue s tr := by
  have hs : supplyAt t tr = supplyAt s tr := by
    simp only [supplyAt,hthis,if_neg hne]
    rcases htr with rfl | rfl
    · exact h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    · exact h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  have ha : t.readAddrSlot aaTrancheSlot = s.readAddrSlot aaTrancheSlot :=
    congrArg wordToAddress (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hpa : t.readSlot priceAASlot = s.readSlot priceAASlot := h _ (Or.inl rfl)
  have hpb : t.readSlot priceBBSlot = s.readSlot priceBBSlot := h _ (Or.inr (Or.inl rfl))
  have ho : t.readSlot IdleCDOCreditVault.oneToken.slot = s.readSlot IdleCDOCreditVault.oneToken.slot :=
    h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  unfold tranchePriceValue savedWord
  rw [hs,ho,hpa,hpb]
  have ha' : t.readAddrSlot IdleCDOCreditVault.AATranche.slot = s.readAddrSlot IdleCDOCreditVault.AATranche.slot := ha
  rw [ha']

theorem requestPriceFrame_supplyAt {s t : ContractState} {aa bb tr : Address}
    (h : RequestPriceFrame aa bb s t) (hthis : t.thisAddress = s.thisAddress)
    (hne : s.thisAddress ≠ tr) (htr : tr = aa ∨ tr = bb) :
    supplyAt t tr = supplyAt s tr := by
  simp only [supplyAt, hthis, if_neg hne]
  rcases htr with rfl | rfl
  · exact h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))

theorem requestPriceFrame_lastSavedNAV {s t : ContractState} {aa bb tr : Address}
    (h : RequestPriceFrame aa bb s t) :
    lastSavedNAVValue t tr = lastSavedNAVValue s tr := by
  have ha : t.readAddrSlot aaTrancheSlot = s.readAddrSlot aaTrancheSlot :=
    congrArg wordToAddress (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hnA : t.readSlot lastNAVAASlot = s.readSlot lastNAVAASlot := h _ (Or.inr (Or.inr (Or.inl rfl)))
  have hnB : t.readSlot lastNAVBBSlot = s.readSlot lastNAVBBSlot := h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  unfold lastSavedNAVValue
  have ha' : t.readAddrSlot IdleCDOEpochVariant.AATranche.slot = s.readAddrSlot IdleCDOEpochVariant.AATranche.slot := ha
  have hnA' : t.readSlot IdleCDOEpochVariant.lastNAVAA.slot = s.readSlot IdleCDOEpochVariant.lastNAVAA.slot := hnA
  have hnB' : t.readSlot IdleCDOEpochVariant.lastNAVBB.slot = s.readSlot IdleCDOEpochVariant.lastNAVBB.slot := hnB
  rw [ha', hnA', hnB']

/-- A checked conversion performed before dispatch supplies the floor premise
for the later burn, using exactly the framed source observations. -/
theorem requestPriceFrame_checkedFloor {s t u : ContractState} {aa bb tr : Address}
    {amount und : Uint256}
    (h : RequestPriceFrame aa bb s t) (hthis : t.thisAddress = s.thisAddress)
    (hne : s.thisAddress ≠ tr) (htr : tr = aa ∨ tr = bb)
    (hc : IdleCDOEpochVariant._trancheToUnderlyings amount tr s = .success und u) :
    und.val = amount.val * (lastSavedNAVValue t tr).val / (supplyAt t tr).val := by
  rw [requestPriceFrame_lastSavedNAV h, requestPriceFrame_supplyAt h hthis hne htr]
  exact request_trancheToUnderlyings_checked_floor hc

theorem requestPriceFrame_preserves_checkpointPair {s t : ContractState}
    (h : RequestPriceFrame (aaOf s) (bbOf s) s t) (hthis : t.thisAddress = s.thisAddress)
    (hna : s.thisAddress ≠ aaOf s) (hnb : s.thisAddress ≠ bbOf s)
    (hi : CheckpointPair s) : CheckpointPair t := by
  have ha : aaOf t = aaOf s :=
    congrArg wordToAddress (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hb : bbOf t = bbOf s :=
    congrArg wordToAddress (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have hsa : supplyAt t (aaOf s) = supplyAt s (aaOf s) := by
    simp only [supplyAt,hthis,if_neg hna]
    exact h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have hsb : supplyAt t (bbOf s) = supplyAt s (bbOf s) := by
    simp only [supplyAt,hthis,if_neg hnb]
    exact h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  have hpA : t.readSlot priceAASlot = s.readSlot priceAASlot := h _ (Or.inl rfl)
  have hpB : t.readSlot priceBBSlot = s.readSlot priceBBSlot := h _ (Or.inr (Or.inl rfl))
  have hnA : t.readSlot lastNAVAASlot = s.readSlot lastNAVAASlot := h _ (Or.inr (Or.inr (Or.inl rfl)))
  have hnB : t.readSlot lastNAVBBSlot = s.readSlot lastNAVBBSlot := h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  unfold CheckpointPair
  rw [ha,hb,hsa,hsb,hpA,hpB,hnA,hnB]
  exact hi

namespace InvRequestPriceHopWitness
open Steps.Witness

theorem normal_nonvacuous : ∃ s t,
    ClosureInvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    (1 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._strategyRequestWithdraw ctx (strategyOf s) 1 user 1 s = .success () t ∧
    RequestPriceFrame (aaOf s) (bbOf s) s t := by
  obtain ⟨s,t,hi,href,hw,hd,hn,h,hpost⟩ := InvRequestInstantAccountingWitness.normal_hop_nonvacuous
  exact ⟨s,t,hi,href,hw,hn,h,strategyRequestWithdraw_priceFrame href hw h⟩

theorem instant_nonvacuous : ∃ s t,
    ClosureInvD s ∧ CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    (1 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx (strategyOf s) 1 user s = .success () t ∧
    RequestPriceFrame (aaOf s) (bbOf s) s t := by
  obtain ⟨s,t,hi,hw,hd,hn,h,hpost⟩ := InvRequestInstantAccountingWitness.instant_hop_nonvacuous
  exact ⟨s,t,hi,hw,hn,h,strategyRequestInstantWithdraw_priceFrame hw h⟩
/-- The observation-transport helpers are jointly inhabited by a nonzero
checked conversion and the journal/fee-write prefix they must cross. -/
theorem transport_nonvacuous : ∃ s u,
    ClosureInvD s ∧ s.thisAddress ≠ aa ∧ s.thisAddress ≠ aaOf s ∧ s.thisAddress ≠ bbOf s ∧
    (aa = aaOf s ∨ aa = bbOf s) ∧ CheckpointPair s ∧
    IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ priceAASlot ∧
    IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ priceBBSlot ∧
    IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ lastNAVAASlot ∧
    IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ lastNAVBBSlot ∧
    IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ IdleCDOCreditVault.oneToken.slot ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ (1000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._trancheToUnderlyings 1000000000000000000 aa s = .success 1000000 u ∧
    RequestPriceFrame (aaOf s) (bbOf s) s (withJ s [] [] []) ∧
    RequestPriceFrame (aaOf s) (bbOf s) (withJ s [] [] [])
      ((withJ s [] [] []).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot 1) ∧
    RequestPriceFrame (aaOf s) (bbOf s) s
      ((withJ s [] [] []).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot 1) ∧
    tranchePriceValue ((withJ s [] [] []).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot 1) aa =
      tranchePriceValue s aa ∧
    (1000000 : Uint256).val = (1000000000000000000 : Uint256).val *
      (lastSavedNAVValue ((withJ s [] [] []).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot 1) aa).val /
      (supplyAt ((withJ s [] [] []).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot 1) aa).val ∧
    CheckpointPair ((withJ s [] [] []).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot 1) := by
  let s := InvRequestWitness.before
  have hi := InvRequestWitness.before_ClosureInvD
  have hna := hi.1.1.1.1.deployment.cdo.ne_aa
  have hnb := hi.1.1.1.1.deployment.cdo.ne_bb
  have hne : s.thisAddress ≠ aa := by decide +kernel
  have ha : aa = aaOf s := by decide +kernel
  have hp := checkpointPair_of_InvD hi.1.1.1
  have hn : IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ priceAASlot ∧
      IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ priceBBSlot ∧
      IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ lastNAVAASlot ∧
      IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ lastNAVBBSlot ∧
      IdleCDOEpochVariant.pendingWithdrawFees.slot ≠ IdleCDOCreditVault.oneToken.slot := by decide +kernel
  have h1 := requestPriceFrame_withJ s (aaOf s) (bbOf s) [] [] []
  have h2 := requestPriceFrame_writeSlot (s := withJ s [] [] []) (aa := aaOf s) (bb := bbOf s) 1 hn
  have h3 := requestPriceFrame_trans h1 h2
  have hok : okB ((IdleCDOEpochVariant._trancheToUnderlyings 1000000000000000000 aa).run s) = true := by
    decide +kernel
  obtain ⟨q,u,hq⟩ := ok_of_okB hok
  have hc := run_success_iff.mp hq
  have hqv := request_trancheToUnderlyings_checked_floor hc
  have hx : (1000000000000000000 : Uint256).val * (lastSavedNAVValue s aa).val / (supplyAt s aa).val = 1000000 := by
    decide +kernel
  have he : q = 1000000 := by apply Core.Uint256.ext; exact hqv.trans hx
  subst q
  exact ⟨s,u,hi,hne,hna,hnb,Or.inl ha,hp,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2,
    by decide +kernel,by decide +kernel,hc,h1,h2,h3,
    requestPriceFrame_conversionPrice h3 rfl hne (Or.inl ha),
    requestPriceFrame_checkedFloor h3 rfl hne (Or.inl ha) hc,
    requestPriceFrame_preserves_checkpointPair h3 rfl hna hnb hp⟩
end InvRequestPriceHopWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
