import ParetoCreditVault.Audit.Verity.Source.InvRequestClosure
import ParetoCreditVault.Audit.Verity.Source.InvariantClosureControls
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
/-- Root control words are not accounting, price, or phase observations. -/
def requestControlSlots : List Nat := [lastEpochAprSlot,disableInstantWithdrawSlot,instantWithdrawAprDeltaSlot]

structure RequestControlFrame (s t : ContractState) : Prop where
  addr : AddrKeep s t
  slots : ∀ c n, t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)
  maps : ∀ c k, t.storageWords (.scoped c k) = s.storageWords (.scoped c k)
  scalar : ∀ n, n ∉ requestControlSlots → t.readSlot n = s.readSlot n

def requestControlFrm : Frm where
  R := RequestControlFrame
  I := fun _ => True
  refl := fun s => ⟨AddrKeep.refl s,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h1.addr.trans h2.addr,
    fun c n => (h2.slots c n).trans (h1.slots c n),
    fun c k => (h2.maps c k).trans (h1.maps c k),
    fun n hn => (h2.scalar n hn).trans (h1.scalar n hn)⟩

/-- Full accounting transport allows precisely the four root control writes. -/
theorem phase4InvD_of_requestControlFrame {s t : ContractState} (hi : Phase4InvD s)
    (hf : RequestControlFrame s t) : Phase4InvD t := by
  have hd : DeployState t := deployState_of_parkedKeep hi.1 hf.addr
    (hf.scalar _ (by decide +kernel)) hf.slots hf.maps
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hf.addr.keys (.addr 214) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hf.addr.keys (.addr 215) trivial)
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hf.addr.keys (.addr 212) trivial)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress (hf.addr.keys (.addr 207) trivial)
  have hc : t.thisAddress = s.thisAddress := hf.addr.this_eq
  have hw := hf.slots
  have hm := hf.maps
  have hslot := hf.scalar
  have hsup (tr : Address) : Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hc]
    split
    · exact hslot _ (by decide +kernel)
    · exact hw _ _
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
  · change ClosedPoolAPR0 t
    have hf := hi.2.closed_pool
    unfold ClosedPoolAPR0 openAPR0Principal at hf ⊢
    simp_rw [hst,hm,hw,hslot IdleCDOEpochVariant.epochEndDate.slot (by decide +kernel),hslot IdleCDOEpochVariant.defaulted.slot (by decide +kernel)]
    exact hf


/-- The running/paused condition is supplied by the actual control path. -/
theorem closureInvD_of_requestControlFrame {s t : ContractState} (hi : ClosureInvD s)
    (hf : RequestControlFrame s t) (hr : RunningPaused t) : ClosureInvD t := by
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hf.addr.keys (.addr 214) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hf.addr.keys (.addr 215) trivial)
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hf.addr.keys (.addr 212) trivial)
  have ho := InvD.ofPhase4 (phase4InvD_of_requestControlFrame hi.1.1.1.phase4 hf) hr
    (by simpa only [haa,hbb] using hi.1.1.1.2.tranches_distinct)
  have htc (tr : Address) (hp : TokenConsistency s tr 0 2) : TokenConsistency t tr 0 2 := by
    constructor
    · simpa only [hf.slots,hf.maps] using hp.balances_le_supply
    · exact (t.storageWords (.contractSlot tr.toNat 2)).isLt
  have ht : TrancheConsistency t := by
    constructor
    · rw [haa]; exact htc _ hi.1.1.2.aa
    · rw [hbb]; exact htc _ hi.1.1.2.bb
  have hp : DefaultPhaseFrame s t :=
    ⟨by simp only [recoveryFinalized,hst,hf.slots],by rw [hst]; exact hf.slots _ _,
      by rw [hst]; exact hf.slots _ _,hf.scalar _ (by decide +kernel),
      hf.scalar _ (by decide +kernel),hf.scalar _ (by decide +kernel)⟩
  refine ⟨⟨⟨ho,ht⟩,hi.1.2.transport hp⟩,?_⟩
  apply lossPriceEpochs_transport hi.2
  · intro e; rw [hst]; exact hf.maps _ _
  · rw [hst,hf.slots]


/-- Configuring request dispatch changes none of the unchanged candidate's
financial, phase, token-conservation or running/paused observations. -/
theorem closureInvD_requestControl_write {s : ContractState} {n : Nat} (v : Uint256)
    (hn : n ∈ requestControlSlots) (hi : ClosureInvD s) : ClosureInvD (s.writeSlot n v) := by
  have hneq (m : Nat) (hm : m ∉ requestControlSlots) : m ≠ n := by
    intro he; subst m; exact hm hn
  have hf : RequestControlFrame s (s.writeSlot n v) :=
    ⟨AddrKeep.writeSlot s n v,by intros; simp [ContractState.storageWords_writeSlot],
      by intros; simp [ContractState.storageWords_writeSlot],
      fun m hm => ContractState.readSlot_writeSlot_other _ (hneq m hm) _⟩
  have hr : RunningPaused (s.writeSlot n v) := by
    unfold RunningPaused
    rw [ContractState.readSlot_writeSlot_other _ (hneq _ (by decide +kernel)),
      ContractState.readSlot_writeSlot_other _ (hneq _ (by decide +kernel))]
    exact hi.1.1.1.2.running_paused
  exact closureInvD_of_requestControlFrame hi hf hr

namespace InvRequestBranchWitness
open Steps.Witness

def before (instant : Bool) : ContractState :=
  if instant then
    (InvRequestWitness.before.writeSlot lastEpochAprSlot 100000000000000000000).writeSlot disableInstantWithdrawSlot 0
  else InvRequestWitness.before

theorem before_ClosureInvD (instant : Bool) : ClosureInvD (before instant) := by
  cases instant
  · exact InvRequestWitness.before_ClosureInvD
  · exact closureInvD_requestControl_write 0 (by simp [requestControlSlots])
      (closureInvD_requestControl_write 100000000000000000000 (by simp [requestControlSlots])
        InvRequestWitness.before_ClosureInvD)

/-- Each AA public dispatch is exercised by a nonzero generated request from
full closure. The branch predicate is evaluated after the actual prefix. -/
theorem aa_public_nonvacuous (instant : Bool) : ∃ s t v,
    ClosureInvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoDoesNotRequestItself s ∧ s.readAddrSlot keyringSlot = 0 ∧
    (instantTaken (epochPrelude s (strategyOf s) (tokenOf s)) (strategyOf s) ↔ instant = true) ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ v ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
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
  have hok : okB ((IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa).run s) = true := by
    cases instant <;> decide +kernel
  obtain ⟨v,t,hv⟩ := ok_of_okB hok
  have h := run_success_iff.mp hv
  have hret := (cdo_requestWithdraw_success href hi.1.1.1.1.deployment.cdo hk h).2.2.1
  have hn : v ≠ 0 := by rw [hret]; cases instant <;> decide +kernel
  exact ⟨s,t,v,hi,href,hself,hk,hb,by decide +kernel,hn,h,
    cdo_requestWithdraw_preserves_ClosureInvD href hi hself hk h⟩
/-- All dispatch-control transport premises are jointly inhabited, with a
nonzero generated public request as support for the full incoming state. -/
theorem control_transport_nonvacuous : ∃ s t u v,
    ClosureInvD s ∧ Phase4InvD s ∧ RequestControlFrame s t ∧ RunningPaused t ∧
    lastEpochAprSlot ∈ requestControlSlots ∧
    t = s.writeSlot lastEpochAprSlot 100000000000000000000 ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v u ∧
    Phase4InvD t ∧ ClosureInvD t := by
  let s := InvRequestWitness.before
  let t := s.writeSlot lastEpochAprSlot 100000000000000000000
  have hi := InvRequestWitness.before_ClosureInvD
  have hn : lastEpochAprSlot ∈ requestControlSlots := by simp [requestControlSlots]
  have hneq (m : Nat) (hm : m ∉ requestControlSlots) : m ≠ lastEpochAprSlot := by
    intro he; subst m; exact hm hn
  have hf : RequestControlFrame s t :=
    ⟨AddrKeep.writeSlot s _ _,by intros; simp [t,ContractState.storageWords_writeSlot],
      by intros; simp [t,ContractState.storageWords_writeSlot],
      fun m hm => ContractState.readSlot_writeSlot_other _ (hneq m hm) _⟩
  have ho := closureInvD_requestControl_write 100000000000000000000 hn hi
  have hr : RunningPaused t := ho.1.1.1.2.running_paused
  have hok : okB ((IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa).run s) = true := by
    decide +kernel
  obtain ⟨v,u,hv⟩ := ok_of_okB hok
  exact ⟨s,t,u,v,hi,hi.1.1.1.phase4,hf,hr,hn,rfl,by decide +kernel,run_success_iff.mp hv,
    phase4InvD_of_requestControlFrame hi.1.1.1.phase4 hf,closureInvD_of_requestControlFrame hi hf hr⟩
end InvRequestBranchWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
