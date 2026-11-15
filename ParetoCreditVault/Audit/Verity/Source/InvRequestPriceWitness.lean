import ParetoCreditVault.Audit.Verity.Source.InvRequestPriceDispatch
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Full public price clauses for both tranches and both generated dispatches. -/
theorem cdo_requestWithdraw_preserves_prices {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s) (hkey : s.readAddrSlot keyringSlot = 0)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    EmptyOrCheckpoint t (aaOf t) priceAASlot lastNAVAASlot ∧
    EmptyOrCheckpoint t (bbOf t) priceBBSlot lastNAVBBSlot :=
  checkpointPair_empty (cdo_requestWithdraw_preserves_checkpointPair href hi hkey h)

namespace InvRequestPriceDispatchWitness
open Steps.Witness

def normalBody (ctx : Contracts.ExecutableCallContext) (s : ContractState) : Contract Uint256 := do
      let __discr ← IdleCDOEpochVariant._calcInterestWithdrawRequest ctx 1000000 (aaOf s)
      let totalFees ← IdleCDOEpochVariant._totalWithdrawFees (1000000 : Uint256) __discr.1
      let gross ← Stdlib.Math.addPanic (1000000 : Uint256) __discr.1
      let net ← Stdlib.Math.subPanic gross totalFees
      let _pendingWithdrawFees ← getStorage IdleCDOEpochVariant.pendingWithdrawFees
      let feesNext ← Stdlib.Math.addPanic _pendingWithdrawFees totalFees
      setStorage IdleCDOEpochVariant.pendingWithdrawFees feesNext
      let adjustment ← getStorage IdleCDOEpochVariant.interestForOverUnderPerformance
      let adjustmentNext ← Stdlib.Math.addPanic (toInt256 adjustment) __discr.2
      setStorage IdleCDOEpochVariant.interestForOverUnderPerformance (toUint256 adjustmentNext)
      IdleCDOEpochVariant._strategyRequestWithdraw ctx (strategyOf s) net s.sender (1000000 : Uint256)
      IdleCDOEpochVariant._withdrawOps ctx 1000000000000000000 (1000000 : Uint256) (aaOf s)
      Pure.pure net

def instantBody (ctx : Contracts.ExecutableCallContext) (s : ContractState) : Contract Uint256 := do
  IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx (strategyOf s) 1000000 s.sender
  IdleCDOEpochVariant._withdrawOps ctx 1000000000000000000 1000000 (aaOf s)
  Pure.pure 1000000

theorem normal_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    RequestTrancheDomain (aaOf s) (bbOf s) s ∧ s.thisAddress ≠ aaOf s ∧
    s.sender = s.sender ∧ aaOf s ≠ bbOf s ∧ (aaOf s = aaOf s ∨ aaOf s = bbOf s) ∧
    CheckpointPair s ∧
    (1000000 : Uint256).val = (1000000000000000000 : Uint256).val * (tranchePriceValue s (aaOf s)).val / 10^18 ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ (1000000 : Uint256) ≠ 0 ∧
    normalBody ctx s s = .success v t ∧ CheckpointPair t := by
  let s := InvRequestWitness.before
  have hi := InvRequestWitness.before_ClosureInvD
  have hc : s.thisAddress = cdo := by decide +kernel
  have hs : strategyOf s = strat := by decide +kernel
  have ht : tokenOf s = tok := by decide +kernel
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  have hw := hi.1.1.1.1.deployment.cdo
  have hd : RequestTrancheDomain (aaOf s) (bbOf s) s := ⟨hi.1.1.2.aa,hi.1.1.2.bb⟩
  have hp := checkpointPair_of_InvD hi.1.1.1
  have hab := hi.1.1.1.2.tranches_distinct
  have hf : (1000000 : Uint256).val = (1000000000000000000 : Uint256).val * (tranchePriceValue s (aaOf s)).val / 10^18 := by
    decide +kernel
  have hok : okB ((normalBody ctx s).run s) = true := by decide +kernel
  obtain ⟨v,t,hv⟩ := ok_of_okB hok
  have h := run_success_iff.mp hv
  have hfloor : (1000000 : Uint256).val = (1000000000000000000 : Uint256).val *
      (lastSavedNAVValue s (aaOf s)).val / (supplyAt s (aaOf s)).val := by decide +kernel
  have hpost := reqNormal_preserves_checkpointPair href hw hd hw.ne_aa rfl hab (Or.inl rfl) hp hfloor h
  exact ⟨s,t,v,hi,href,hw,hd,hw.ne_aa,rfl,hab,Or.inl rfl,hp,hf,by decide +kernel,by decide +kernel,h,hpost⟩

theorem instant_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    RequestTrancheDomain (aaOf s) (bbOf s) s ∧ s.thisAddress ≠ aaOf s ∧
    s.sender = s.sender ∧ aaOf s ≠ bbOf s ∧ (aaOf s = aaOf s ∨ aaOf s = bbOf s) ∧
    CheckpointPair s ∧
    (1000000 : Uint256).val = (1000000000000000000 : Uint256).val * (tranchePriceValue s (aaOf s)).val / 10^18 ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ (1000000 : Uint256) ≠ 0 ∧
    instantBody ctx s s = .success v t ∧ CheckpointPair t := by
  let s := InvRequestWitness.before
  have hi := InvRequestWitness.before_ClosureInvD
  have hc : s.thisAddress = cdo := by decide +kernel
  have hs : strategyOf s = strat := by decide +kernel
  have ht : tokenOf s = tok := by decide +kernel
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  have hw := hi.1.1.1.1.deployment.cdo
  have hd : RequestTrancheDomain (aaOf s) (bbOf s) s := ⟨hi.1.1.2.aa,hi.1.1.2.bb⟩
  have hp := checkpointPair_of_InvD hi.1.1.1
  have hab := hi.1.1.1.2.tranches_distinct
  have hf : (1000000 : Uint256).val = (1000000000000000000 : Uint256).val * (tranchePriceValue s (aaOf s)).val / 10^18 := by
    decide +kernel
  have hok : okB ((instantBody ctx s).run s) = true := by decide +kernel
  obtain ⟨v,t,hv⟩ := ok_of_okB hok
  have h := run_success_iff.mp hv
  have hfloor : (1000000 : Uint256).val = (1000000000000000000 : Uint256).val *
      (lastSavedNAVValue s (aaOf s)).val / (supplyAt s (aaOf s)).val := by decide +kernel
  have hpost := reqInstant_preserves_checkpointPair hd hw hw.ne_aa rfl hab (Or.inl rfl) hp hfloor h
  exact ⟨s,t,v,hi,href,hw,hd,hw.ne_aa,rfl,hab,Or.inl rfl,hp,hf,by decide +kernel,by decide +kernel,h,hpost⟩

theorem public_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧ CdoDoesNotRequestItself s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    CheckpointPair t ∧
    EmptyOrCheckpoint t (aaOf t) priceAASlot lastNAVAASlot ∧
    EmptyOrCheckpoint t (bbOf t) priceBBSlot lastNAVBBSlot := by
  obtain ⟨s,t,v,hi,href,hkey,hself,hn,h,_,_,_⟩ := InvRequestWitness.request_phaseLoss_nonvacuous
  have hp := cdo_requestWithdraw_preserves_checkpointPair href hi hkey h
  exact ⟨s,t,v,hi,href,hkey,hself,hn,h,hp,checkpointPair_empty hp⟩

theorem burn_composition_nonvacuous : ∃ s t u v,
    ClosureInvD s ∧ CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    aaOf s ≠ bbOf s ∧ (aa = aaOf s ∨ aa = bbOf s) ∧ CheckpointPair s ∧
    (1000000 : Uint256).val = (1000000000000000000 : Uint256).val * (lastSavedNAVValue s aa).val / (supplyAt s aa).val ∧
    RequestPriceFrame (aaOf s) (bbOf s) s s ∧ s.thisAddress = s.thisAddress ∧
    RequestTrancheDomain (aaOf s) (bbOf s) s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ (1000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant._trancheToUnderlyings 1000000000000000000 aa s = .success 1000000 u ∧
    IdleCDOEpochVariant._withdrawOps ctx 1000000000000000000 1000000 aa s = .success v t ∧
    CheckpointPair t := by
  obtain ⟨s,t,u,v,hi,hna,hnb,ht,htr,hb,hp,hn,hu,hc,h,hpost⟩ := InvRequestPricePairWitness.nonvacuous
  have hw := hi.1.1.1.1.deployment.cdo
  have hf := request_trancheToUnderlyings_checked_floor hc
  have hd : RequestTrancheDomain (aaOf s) (bbOf s) s := ⟨hb.aa,hb.bb⟩
  have hframe : RequestPriceFrame (aaOf s) (bbOf s) s s := fun _ _ => rfl
  exact ⟨s,t,u,v,hi,hw,ht,htr,hp,hf,hframe,rfl,hd,hn,hu,hc,h,
    requestPriceFrame_burn hw ht htr hp hf hframe rfl hd h⟩
end InvRequestPriceDispatchWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
