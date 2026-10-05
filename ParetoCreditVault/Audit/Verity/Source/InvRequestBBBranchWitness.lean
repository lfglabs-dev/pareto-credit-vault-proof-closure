import ParetoCreditVault.Audit.Verity.Source.InvRequestBranchWitness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestBBBranchWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Reassign the two existing fresh tranche worlds to the opposite labels,
with their matching saved prices/NAVs. Token balances and supplies are intact. -/
def beforeBase : ContractState :=
  let s := (InvRequestWitness.before.writeAddrSlot aaTrancheSlot bb).writeAddrSlot bbTrancheSlot aa
  let s := s.writeSlot priceAASlot 0
  let s := s.writeSlot priceBBSlot 1000000
  let s := s.writeSlot lastNAVAASlot 0
  s.writeSlot lastNAVBBSlot 1000000000

theorem beforeBase_contract (c n : Nat) : beforeBase.storageWords (.contractSlot c n) =
    InvRequestWitness.before.storageWords (.contractSlot c n) := by
  simp [beforeBase,ContractState.writeAddrSlot,ContractState.storageWords_writeSlot]

theorem beforeBase_map (c : Nat) (k : StorageKey) : beforeBase.storageWords (.scoped c k) =
    InvRequestWitness.before.storageWords (.scoped c k) := by
  simp [beforeBase,ContractState.writeAddrSlot,ContractState.storageWords_writeSlot]

theorem beforeBase_scalar (n : Nat)
    (hn : n ∉ [priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot]) :
    beforeBase.readSlot n = InvRequestWitness.before.readSlot n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  simp [beforeBase,ContractState.readSlot,ContractState.storage,ContractState.writeAddrSlot,
    ContractState.storageWords_writeSlot,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2]

theorem beforeBase_ClosureInvD : ClosureInvD beforeBase := by
  have hi := InvRequestWitness.before_ClosureInvD
  have hst : strategyOf beforeBase = strategyOf InvRequestWitness.before := by decide +kernel
  have htok : tokenOf beforeBase = tokenOf InvRequestWitness.before := by decide +kernel
  have hthis : beforeBase.thisAddress = InvRequestWitness.before.thisAddress := rfl
  have ha : aaOf beforeBase = bbOf InvRequestWitness.before := by decide +kernel
  have hb : bbOf beforeBase = aaOf InvRequestWitness.before := by decide +kernel
  have htc (tr : Address) (bal sup : Nat) (ht : TokenConsistency InvRequestWitness.before tr bal sup) :
      TokenConsistency beforeBase tr bal sup := by
    constructor
    · simpa only [beforeBase_contract,beforeBase_map] using ht.balances_le_supply
    · exact (beforeBase.storageWords (.contractSlot tr.toNat sup)).isLt
  have hd : DeployState beforeBase := by
    constructor
    · constructor
      · constructor <;> decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · rw [htok]; exact htc _ _ _ hi.1.1.1.1.underlying
    · rw [hst]; exact htc _ _ _ hi.1.1.1.1.strategy
    · unfold RecoveryInitialized; rw [hst,beforeBase_contract]; exact hi.1.1.1.1.initialized
    · constructor
      · simpa only [hst,htok,hthis,beforeBase_map] using hi.1.1.1.1.allowances.underlying_to_strategy
      · simpa only [hst,htok,hthis,beforeBase_map] using hi.1.1.1.1.allowances.shares_to_strategy
      · simpa only [hst,htok,hthis,beforeBase_map] using hi.1.1.1.1.allowances.no_reverse_underlying
  have hp4 : Phase4InvD beforeBase := by
    refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact Or.inl (by decide +kernel)
    · exact Or.inr ⟨by decide +kernel,by decide +kernel⟩
    · unfold FeeBound; rw [beforeBase_scalar _ (by decide +kernel)]; exact hi.1.1.1.2.fee
    · have hf := hi.1.1.1.2.apr0
      unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal at hf ⊢
      simp_rw [hst,beforeBase_map,beforeBase_contract,beforeBase_scalar IdleCDOEpochVariant.defaulted.slot (by decide +kernel)]
      exact hf
    · have hf := hi.1.1.1.2.no_orphans
      unfold NoOrphanReceipts receiptShareBasis at hf ⊢
      simp_rw [hst,beforeBase_map]; exact hf
    · have hf := hi.1.1.1.2.instant_epochs
      unfold instantEpochBucket instantReceipt at hf ⊢
      simp_rw [hst,beforeBase_map]; exact hf
    · have hf := hi.1.1.1.2.reserve
      unfold ReserveBound at hf ⊢
      simp_rw [hst,htok,beforeBase_map,beforeBase_contract]; exact hf
    · have hf := hi.1.1.1.2.cdo_no_receipts
      unfold CdoNoReceipts receiptShareBasis at hf ⊢
      simp_rw [hthis,hst,beforeBase_map]; exact hf
    · have hf := hi.1.1.1.2.stamp_range
      unfold APR0StampRange at hf ⊢
      simp_rw [hst,beforeBase_map,beforeBase_contract]; exact hf
    · have hf := hi.1.1.1.2.closed_pool
      unfold ClosedPoolAPR0 openAPR0Principal at hf ⊢
      simp_rw [hst,beforeBase_map,beforeBase_contract,
        beforeBase_scalar IdleCDOEpochVariant.epochEndDate.slot (by decide +kernel),
        beforeBase_scalar IdleCDOEpochVariant.defaulted.slot (by decide +kernel)]
      exact hf
  have hr : RunningPaused beforeBase := by
    unfold RunningPaused
    rw [beforeBase_scalar _ (by decide +kernel),beforeBase_scalar _ (by decide +kernel)]
    exact hi.1.1.1.2.running_paused
  have ho := InvD.ofPhase4 hp4 hr (by decide +kernel)
  have ht : TrancheConsistency beforeBase :=
    ⟨by rw [ha]; exact htc _ _ _ hi.1.1.2.bb,by rw [hb]; exact htc _ _ _ hi.1.1.2.aa⟩
  have hf : DefaultPhaseFrame InvRequestWitness.before beforeBase :=
    ⟨by simp only [recoveryFinalized,hst,beforeBase_contract],
      by rw [hst]; exact beforeBase_contract _ _,by rw [hst]; exact beforeBase_contract _ _,
      beforeBase_scalar _ (by decide +kernel),beforeBase_scalar _ (by decide +kernel),
      beforeBase_scalar _ (by decide +kernel)⟩
  refine ⟨⟨⟨ho,ht⟩,hi.1.2.transport hf⟩,?_⟩
  apply lossPriceEpochs_transport hi.2
  · intro e; rw [hst]; exact beforeBase_map _ _
  · rw [hst,beforeBase_contract]

def before (instant : Bool) : ContractState :=
  if instant then (beforeBase.writeSlot lastEpochAprSlot 100000000000000000000).writeSlot disableInstantWithdrawSlot 0
  else beforeBase

theorem before_ClosureInvD (instant : Bool) : ClosureInvD (before instant) := by
  cases instant
  · exact beforeBase_ClosureInvD
  · exact closureInvD_requestControl_write 0 (by simp [requestControlSlots])
      (closureInvD_requestControl_write 100000000000000000000 (by simp [requestControlSlots]) beforeBase_ClosureInvD)

theorem bb_public_nonvacuous (instant : Bool) : ∃ s t v,
    ClosureInvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoDoesNotRequestItself s ∧ s.readAddrSlot keyringSlot = 0 ∧
    (instantTaken (epochPrelude s (strategyOf s) (tokenOf s)) (strategyOf s) ↔ instant = true) ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ v ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 (bbOf s) s = .success v t ∧
    ClosureInvD t := by
  let s := before instant
  have hi := before_ClosureInvD instant
  have hc : s.thisAddress = cdo := by cases instant <;> decide +kernel
  have hs : strategyOf s = strat := by cases instant <;> decide +kernel
  have ht : tokenOf s = tok := by cases instant <;> decide +kernel
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  have hself : CdoDoesNotRequestItself s := by unfold CdoDoesNotRequestItself; cases instant <;> decide +kernel
  have hk : s.readAddrSlot keyringSlot = 0 := by cases instant <;> decide +kernel
  have hb : instantTaken (epochPrelude s (strategyOf s) (tokenOf s)) (strategyOf s) ↔ instant = true := by
    cases instant <;> decide +kernel
  have hok : okB ((IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 (bbOf s)).run s) = true := by
    cases instant <;> decide +kernel
  obtain ⟨v,t,hv⟩ := ok_of_okB hok
  have h := run_success_iff.mp hv
  have hret := (cdo_requestWithdraw_success href hi.1.1.1.1.deployment.cdo hk h).2.2.1
  have hn : v ≠ 0 := by rw [hret]; cases instant <;> decide +kernel
  exact ⟨s,t,v,hi,href,hself,hk,hb,by decide +kernel,hn,h,
    cdo_requestWithdraw_preserves_ClosureInvD href hi hself hk h⟩
/-- Nonzero generated BB request support for the constructor's word-frame
helpers, including the scalar non-membership premise. -/
theorem word_frame_nonvacuous : ∃ t v,
    ClosureInvD beforeBase ∧
    IdleCDOEpochVariant.fee.slot ∉ [priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot] ∧
    beforeBase.storageWords (.contractSlot tok.toNat 2) =
      InvRequestWitness.before.storageWords (.contractSlot tok.toNat 2) ∧
    beforeBase.storageWords (.scoped tok.toNat (.map 0 strat)) =
      InvRequestWitness.before.storageWords (.scoped tok.toNat (.map 0 strat)) ∧
    beforeBase.readSlot IdleCDOEpochVariant.fee.slot = InvRequestWitness.before.readSlot IdleCDOEpochVariant.fee.slot ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 (bbOf beforeBase) beforeBase = .success v t ∧
    ClosureInvD t := by
  have hc : beforeBase.thisAddress = cdo := by decide +kernel
  have hs : strategyOf beforeBase = strat := by decide +kernel
  have ht : tokenOf beforeBase = tok := by decide +kernel
  have href : RefinesPareto ctx beforeBase.thisAddress (strategyOf beforeBase) (tokenOf beforeBase) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  have hk : beforeBase.readAddrSlot keyringSlot = 0 := by decide +kernel
  have hself : CdoDoesNotRequestItself beforeBase := by unfold CdoDoesNotRequestItself; decide +kernel
  have hn : IdleCDOEpochVariant.fee.slot ∉ [priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot] := by
    decide +kernel
  have hok : okB ((IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 (bbOf beforeBase)).run beforeBase) = true := by
    decide +kernel
  obtain ⟨v,t,hv⟩ := ok_of_okB hok
  have h := run_success_iff.mp hv
  exact ⟨t,v,beforeBase_ClosureInvD,hn,beforeBase_contract _ _,beforeBase_map _ _,beforeBase_scalar _ hn,
    by decide +kernel,h,cdo_requestWithdraw_preserves_ClosureInvD href beforeBase_ClosureInvD hself hk h⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestBBBranchWitness
