import ParetoCreditVault.Audit.Verity.Source.InvariantEpochEnd
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.StopZeroEndCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
open Deployment Initialization.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Admitted-state probe: a running pool with zero end date and no APR0
principal. No generated-start or Solidity reachability is asserted. -/
def support : ContractState := { (TrancheUserWitness.before.writeSlot IdleCDOEpochVariant._paused.slot 1) with
  sender := TrancheUserWitness.before.readAddrSlot IdleCDOEpochVariant._owner.slot }

theorem support_ClosureInvD : ClosureInvD support := by
  have hi := closureInvD_pause_write DefaultPhaseWitness.ordinary_ClosureInvD
  have hp := hi.1.1.1.2
  have hp' : Inv' support :=
    ⟨⟨hp.aa,hp.bb,hp.fee,hp.apr0,hp.no_orphans,hp.instant_epochs,hp.reserve,
      hp.cdo_no_receipts,hp.stamp_range,hp.closed_pool⟩,hp.running_paused,hp.tranches_distinct⟩
  have ht := hi.1.1.2
  have hf := hi.1.2
  exact ⟨⟨⟨⟨deployState_of_sameWords hi.1.1.1.1 rfl rfl,hp'⟩,
    ⟨⟨ht.aa.balances_le_supply,ht.aa.supply_lt_word⟩,
      ⟨ht.bb.balances_le_supply,ht.bb.supply_lt_word⟩⟩⟩,⟨hf.finalized_epoch,hf.finalized_defaulted,hf.defaulted_stopped,hf.unfinalized_open⟩⟩,hi.2⟩

def before := (support.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 1).writeSlot IdleCDOEpochVariant.epochEndDate.slot 0

theorem before_Phase4InvD : Phase4InvD before := by
  let s := support
  let t := before
  have hi := support_ClosureInvD.1.1.1.phase4
  have ha : AddrKeep s t := by
    refine ⟨rfl,rfl,?_⟩
    intro k hk
    cases k <;> simp [Steps.IsAddrKey] at hk <;>
      simp [s,t,before,ContractState.writeSlot]
  have hw (c n : Nat) : t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
    simp [t,before,s,ContractState.writeSlot]
  have hm (c : Nat) (k : StorageKey) : t.storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
    simp [t,before,s,ContractState.writeSlot]
  have hslot (n : Nat) (hn : n ≠ IdleCDOEpochVariant.isEpochRunning.slot ∧
      n ≠ IdleCDOEpochVariant.epochEndDate.slot) : t.readSlot n = s.readSlot n := by
    simp [t,before,s,ContractState.readSlot,ContractState.storage,ContractState.writeSlot,hn.1,hn.2]
  have hd := deployState_of_parkedKeep hi.1 ha (hslot _ (by decide +kernel)) hw hm
  have haa : aaOf t = aaOf s := rfl
  have hbb : bbOf t = bbOf s := rfl
  have hst : strategyOf t = strategyOf s := rfl
  have htok : tokenOf t = tokenOf s := rfl
  have hc : t.thisAddress = s.thisAddress := rfl
  have hsup (tr : Address) : Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hc]
    split
    · exact hslot _ (by decide +kernel)
    · exact hw _ _
  have hreceipts : ReceiptWordsZero t := by
    simpa [ReceiptWordsZero,t,before,s,support,TrancheUserWitness.before,
      ContractState.writeSlot,strategyOf,ContractState.readAddrSlot,ContractState.storageAddr] using DepositNonvacuity.before_receipts_zero
  have htotal : t.storageWords (.contractSlot (strategyOf t).toNat 218) = 0 := by decide +kernel
  refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold EmptyOrCheckpoint Checkpoint; rw [haa,hsup,hslot _ (by decide +kernel),hslot _ (by decide +kernel)]; exact hi.2.aa
  · unfold EmptyOrCheckpoint Checkpoint; rw [hbb,hsup,hslot _ (by decide +kernel),hslot _ (by decide +kernel)]; exact hi.2.bb
  · unfold FeeBound; rw [hslot _ (by decide +kernel)]; exact hi.2.fee
  · change PhaseAPR0Accounting t
    have hf := hi.2.apr0
    unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal at hf ⊢
    simp_rw [hst,hm,hw,hslot IdleCDOEpochVariant.defaulted.slot (by decide +kernel)]
    exact hf
  · change NoOrphanReceipts t
    have hf := hi.2.no_orphans
    unfold NoOrphanReceipts receiptShareBasis at hf ⊢
    simp_rw [hst,hm]
    exact hf
  · change ∀ e, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e
    have hf := hi.2.instant_epochs
    unfold instantEpochBucket instantReceipt at hf ⊢
    simp_rw [hst,hm]
    exact hf
  · change ReserveBound t
    have hf := hi.2.reserve
    unfold ReserveBound at hf ⊢
    simp_rw [hst,htok,hm,hw]
    exact hf
  · change CdoNoReceipts t
    have hf := hi.2.cdo_no_receipts
    unfold CdoNoReceipts receiptShareBasis at hf ⊢
    simp_rw [hc,hst,hm]
    exact hf
  · change APR0StampRange t
    have hf := hi.2.stamp_range
    unfold APR0StampRange at hf ⊢
    simp_rw [hst,hm,hw]
    exact hf
  · exact closedPoolAPR0_of_zero hreceipts htotal

theorem before_ClosureInvD : ClosureInvD before := by
  have ho := InvD.ofPhase4 before_Phase4InvD
    (by intro _; decide +kernel) (by decide +kernel)
  have ht : TrancheConsistency before := by
    have hs := support_ClosureInvD.1.1.2
    have htc (tr : Address) (hp : TokenConsistency support tr 0 2) :
        TokenConsistency before tr 0 2 := by
      constructor
      · simpa [before,ContractState.writeSlot] using hp.balances_le_supply
      · exact (before.storageWords (.contractSlot tr.toNat 2)).isLt
    exact ⟨htc _ hs.aa,htc _ hs.bb⟩
  have hd : before.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
  have hf : ¬ recoveryFinalized before := by unfold recoveryFinalized; decide +kernel
  have hp : DefaultPhase before := ⟨fun h => False.elim (hf h),fun h => False.elim (hf h),
    fun h => False.elim (h hd),fun h _ => False.elim (h hd)⟩
  refine ⟨⟨⟨ho,ht⟩,hp⟩,?_⟩
  exact support_ClosureInvD.2

def entry := IdleCDOEpochVariant.stopEpoch Steps.Witness.ctx 10000000000000000000 10
def after := resultState entry before

theorem actual_success : entry before = .success () after := by
  have hok : Steps.Witness.okB (entry.run before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  have he : after = t := by simp [after,resultState,hr]
  cases v
  simpa only [he] using hr

theorem broken_DefaultPhase : ¬ DefaultPhase after := by
  intro hi
  have hd : after.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 := by decide +kernel
  have hf : ¬ recoveryFinalized after := by unfold recoveryFinalized; decide +kernel
  have he : after.readSlot IdleCDOEpochVariant.epochEndDate.slot = 0 := by decide +kernel
  exact hi.unfinalized_open hd hf he

theorem obstruction : ∃ s t, ClosureInvD s ∧
    IdleCDOEpochVariant.stopEpoch Steps.Witness.ctx 10000000000000000000 10 s = .success () t ∧ ¬ ClosureInvD t :=
  ⟨before,after,before_ClosureInvD,actual_success,fun h => broken_DefaultPhase h.1.2⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.StopZeroEndCE


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.StopZeroEndCE
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The salvaged storage-only running/zero-end pre-state is excluded by the
source-derived epoch-boundary clause. No reachable public exploit is claimed. -/
theorem excluded_RunningEndDate : ¬ RunningEndDate before := by
  intro hi
  exact hi (by decide +kernel) (by decide +kernel)

theorem excluded_EpochClosureInvD : ¬ EpochClosureInvD before := fun hi => excluded_RunningEndDate hi.2

/-- A successful generated start from the wiring domain cannot reach the
salvaged pre-state, including the borrower's try/catch default branch. -/
theorem not_after_start {s : ContractState} {ctx : Contracts.ExecutableCallContext}
    (hi : DeploymentWiring s)
    (h : IdleCDOEpochVariant.startEpoch ctx s = .success () before) : False :=
  startEpoch_nonzero_endDate hi h (by decide +kernel)
end ParetoCreditVault.Audit.Verity.Source.Invariant.StopZeroEndCE
