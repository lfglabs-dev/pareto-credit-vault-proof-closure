import ParetoCreditVault.Audit.Verity.Source.InvariantClosureControls
import ParetoCreditVault.Audit.Verity.Source.InvariantRunningControls
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Root control words are not accounting, price, or phase observations. -/
def controlSlots : List Nat := [IdleCDOEpochVariant._paused.slot,
  IdleCDOEpochVariant.skipDefaultCheck.slot,IdleCDOEpochVariant.allowAAWithdrawRequest.slot,
  IdleCDOEpochVariant.allowBBWithdrawRequest.slot]

structure ControlFrame (s t : ContractState) : Prop where
  addr : AddrKeep s t
  slots : ∀ c n, t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)
  maps : ∀ c k, t.storageWords (.scoped c k) = s.storageWords (.scoped c k)
  scalar : ∀ n, n ∉ controlSlots → t.readSlot n = s.readSlot n

def controlFrm : Frm where
  R := ControlFrame
  I := fun _ => True
  refl := fun s => ⟨AddrKeep.refl s,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h1.addr.trans h2.addr,
    fun c n => (h2.slots c n).trans (h1.slots c n),
    fun c k => (h2.maps c k).trans (h1.maps c k),
    fun n hn => (h2.scalar n hn).trans (h1.scalar n hn)⟩

/-- Full accounting transport allows precisely the four root control writes. -/
theorem phase4InvD_of_controlFrame {s t : ContractState} (hi : Phase4InvD s)
    (hf : ControlFrame s t) : Phase4InvD t := by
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
theorem closureInvD_of_controlFrame {s t : ContractState} (hi : ClosureInvD s)
    (hf : ControlFrame s t) (hr : RunningPaused t) : ClosureInvD t := by
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hf.addr.keys (.addr 214) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hf.addr.keys (.addr 215) trivial)
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hf.addr.keys (.addr 212) trivial)
  have ho := InvD.ofPhase4 (phase4InvD_of_controlFrame hi.1.1.1.phase4 hf) hr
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

set_option hygiene false in
macro "controlFrame_side" : tactic => `(tactic|
  (all_goals (intros; refine ⟨⟨⟨rfl,rfl,?_⟩,?_,?_,?_⟩,trivial⟩)
   all_goals first
     | (intro k hk; cases k <;> simp [Steps.IsAddrKey] at hk <;>
         simp [ContractState.writeSlot,withEvent]; done)
     | (intros; simp [ContractState.writeSlot,withEvent]; done)
     | (intro n hn; simp [controlSlots] at hn;
         simp_all [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,withEvent,
           controlSlots,IdleCDOEpochVariant._paused,IdleCDOEpochVariant.skipDefaultCheck,
           IdleCDOEpochVariant.allowAAWithdrawRequest,IdleCDOEpochVariant.allowBBWithdrawRequest]; done)))

theorem epoch_unpause_controlFrame : Hoare controlFrm IdleCDOEpochVariant.unpause := by
  simp only [IdleCDOEpochVariant.unpause,IdleCDOEpochVariant._checkOnlyOwnerOrGuardian,
    IdleCDOEpochVariant._checkOnlyOwner,IdleCDOEpochVariant.owner,IdleCDOEpochVariant._checkNotAuthorized,
    IdleCDOEpochVariant._beforeUnpause,IdleCDOEpochVariant._unpause,
    IdleCDOEpochVariant._msgSender,if_true]
  repeat' hoare_step
  controlFrame_side

theorem epoch_unpause_preserves_ClosureInvD {s t : ContractState} {v : Unit}
    (hi : ClosureInvD s) (h : IdleCDOEpochVariant.unpause s = .success v t) : ClosureInvD t :=
  closureInvD_of_controlFrame hi (epoch_unpause_controlFrame s v t trivial h).1
    (epoch_unpause_runningPaused h)

theorem epoch_pause_controlFrame : Hoare controlFrm IdleCDOEpochVariant.pause := by
  simp only [IdleCDOEpochVariant.pause,IdleCDOEpochVariant._checkOnlyOwnerOrGuardian,
    IdleCDOEpochVariant._checkOnlyOwner,IdleCDOEpochVariant.owner,IdleCDOEpochVariant._checkNotAuthorized,
    IdleCDOEpochVariant._pause,IdleCDOEpochVariant._msgSender,if_true]
  repeat' hoare_step
  controlFrame_side

theorem epoch_emergencyShutdown_controlFrame : Hoare controlFrm IdleCDOEpochVariant.emergencyShutdown := by
  simp only [IdleCDOEpochVariant.emergencyShutdown,IdleCDOEpochVariant._checkOnlyOwnerOrGuardian,
    IdleCDOEpochVariant._checkOnlyOwner,IdleCDOEpochVariant.owner,IdleCDOEpochVariant._checkNotAuthorized,
    IdleCDOEpochVariant._emergencyShutdown,IdleCDOEpochVariant.paused,
    IdleCDOEpochVariant._pause,IdleCDOEpochVariant._msgSender,if_true]
  repeat' hoare_step
  controlFrame_side

theorem epoch_emergencyShutdown_preserves_ClosureInvD {s t : ContractState} {v : Unit}
    (hi : ClosureInvD s) (h : IdleCDOEpochVariant.emergencyShutdown s = .success v t) : ClosureInvD t :=
  closureInvD_of_controlFrame hi (epoch_emergencyShutdown_controlFrame s v t trivial h).1
    (epoch_publicEmergencyShutdown_runningPaused h)

theorem epoch_restoreOperations_controlFrame : Hoare controlFrm IdleCDOEpochVariant.restoreOperations := by
  simp only [IdleCDOEpochVariant.restoreOperations,IdleCDOEpochVariant._checkOnlyOwner,
    IdleCDOEpochVariant.owner,IdleCDOEpochVariant._checkNotAuthorized,
    IdleCDOEpochVariant.paused,IdleCDOEpochVariant._unpause,
    IdleCDOEpochVariant._msgSender,if_true]
  repeat' hoare_step
  controlFrame_side

theorem epoch_owner_check_state {s t : ContractState} {v : Unit}
    (h : IdleCDOEpochVariant._checkOnlyOwner s = .success v t) : t = s := by
  simp only [IdleCDOEpochVariant._checkOnlyOwner,IdleCDOEpochVariant.owner,
    IdleCDOEpochVariant._checkNotAuthorized] at h
  vrun
  all_goals simp_all

theorem epoch_restoreOperations_runningPaused {s t : ContractState} {v : Unit}
    (hi : RunningPaused s) (h : IdleCDOEpochVariant.restoreOperations s = .success v t) :
    RunningPaused t := by
  simp only [IdleCDOEpochVariant.restoreOperations] at h
  peel g q hg
  have he := epoch_owner_check_state hg
  subst q
  simp only [IdleCDOEpochVariant.paused,IdleCDOEpochVariant._unpause,
    IdleCDOEpochVariant._msgSender,if_true] at h
  vrun
  all_goals simp_all [RunningPaused,ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
    withEvent,IdleCDOEpochVariant._paused,IdleCDOEpochVariant.skipDefaultCheck,
    IdleCDOEpochVariant.allowAAWithdrawRequest,IdleCDOEpochVariant.allowBBWithdrawRequest,
    IdleCDOEpochVariant.isEpochRunning]
  all_goals
    have hj := stopUnpause_success hs
    simp_all [RunningPaused,ContractState.readSlot,ContractState.storage,hj.sw,
      ContractState.writeSlot,IdleCDOEpochVariant._paused,IdleCDOEpochVariant.skipDefaultCheck,
      IdleCDOEpochVariant.isEpochRunning]

theorem epoch_restoreOperations_preserves_ClosureInvD {s t : ContractState} {v : Unit}
    (hi : ClosureInvD s) (h : IdleCDOEpochVariant.restoreOperations s = .success v t) : ClosureInvD t :=
  closureInvD_of_controlFrame hi (epoch_restoreOperations_controlFrame s v t trivial h).1
    (epoch_restoreOperations_runningPaused hi.1.1.1.2.running_paused h)

namespace ControlWitness
open Deployment Initialization.Witness
abbrev before := Deployment.Witness.after

def paused := resultState IdleCDOEpochVariant.pause before

theorem pause_success : IdleCDOEpochVariant.pause before = .success () paused := by
  have hok : Steps.Witness.okB (IdleCDOEpochVariant.pause.run before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  have he : paused = t := by simp [paused,resultState,hr]
  cases v
  simpa only [he] using hr

theorem paused_ClosureInvD : ClosureInvD paused :=
  epoch_pause_preserves_ClosureInvD Deployment.Witness.after_ClosureInvD pause_success

theorem unpause_closure_nonvacuous : ∃ s t v, ClosureInvD s ∧
    IdleCDOEpochVariant.unpause s = .success v t ∧ ClosureInvD t := by
  have hok : Steps.Witness.okB (IdleCDOEpochVariant.unpause.run paused) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨paused,t,v,paused_ClosureInvD,hr,epoch_unpause_preserves_ClosureInvD paused_ClosureInvD hr⟩

theorem emergency_closure_nonvacuous : ∃ s t v, ClosureInvD s ∧
    IdleCDOEpochVariant.emergencyShutdown s = .success v t ∧ ClosureInvD t := by
  have hok : Steps.Witness.okB (IdleCDOEpochVariant.emergencyShutdown.run before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨before,t,v,Deployment.Witness.after_ClosureInvD,hr,
    epoch_emergencyShutdown_preserves_ClosureInvD Deployment.Witness.after_ClosureInvD hr⟩

/-- A successful control path witnesses every frame-transport premise. -/
theorem controlFrame_nonvacuous : ∃ s t v, ClosureInvD s ∧
    IdleCDOEpochVariant.pause s = .success v t ∧ ControlFrame s t ∧ RunningPaused t ∧
    Phase4InvD t ∧ ClosureInvD t :=
  ⟨before,paused,(),Deployment.Witness.after_ClosureInvD,pause_success,
    (epoch_pause_controlFrame before () paused trivial pause_success).1,
    epoch_publicPause_runningPaused pause_success,paused_ClosureInvD.1.1.1.phase4,paused_ClosureInvD⟩

/-- The generated event suffix witnesses storage-only extensional transport. -/
theorem words_nonvacuous : ∃ s t, ClosureInvD s ∧ AddrKeep s t ∧
    t.storageWords = s.storageWords ∧ ClosureInvD t := by
  have ⟨ha,hw⟩ := epoch_publicPause_effect pause_success
  exact ⟨before.writeSlot IdleCDOEpochVariant._paused.slot 1,paused,
    closureInvD_pause_write Deployment.Witness.after_ClosureInvD,ha,hw,paused_ClosureInvD⟩
theorem restore_closure_nonvacuous : ∃ s t v, ClosureInvD s ∧
    RunningPaused s ∧ IdleCDOEpochVariant.restoreOperations s = .success v t ∧
    ControlFrame s t ∧ RunningPaused t ∧ ClosureInvD t := by
  have hok : Steps.Witness.okB (IdleCDOEpochVariant.restoreOperations.run paused) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨paused,t,v,paused_ClosureInvD,paused_ClosureInvD.1.1.1.2.running_paused,hr,
    (epoch_restoreOperations_controlFrame paused v t trivial hr).1,
    epoch_restoreOperations_runningPaused paused_ClosureInvD.1.1.1.2.running_paused hr,
    epoch_restoreOperations_preserves_ClosureInvD paused_ClosureInvD hr⟩
end ControlWitness

end ParetoCreditVault.Audit.Verity.Source.Invariant
