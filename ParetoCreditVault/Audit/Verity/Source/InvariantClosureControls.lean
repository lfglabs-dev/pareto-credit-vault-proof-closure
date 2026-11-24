import ParetoCreditVault.Audit.Verity.Source.InvariantClosureDeployment

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Extensional transport across event/call-log changes. All observed storage
and execution addresses are supplied by a proved frame, not a post-invariant. -/
theorem closureInvD_of_words {s t : ContractState} (hi : ClosureInvD s)
    (ha : AddrKeep s t) (hw : t.storageWords = s.storageWords) : ClosureInvD t := by
  have hs (n : Nat) : t.readSlot n = s.readSlot n := by
    change t.storageWords (.slot n) = s.storageWords (.slot n); rw [hw]
  have hc (c n : Nat) : t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by rw [hw]
  have hm (c : Nat) (k : StorageKey) : t.storageWords (.scoped c k) = s.storageWords (.scoped c k) := by rw [hw]
  exact closureInvD_of_cdoShareFrame hi
    (deployState_of_parkedKeep hi.1.1.1.1 ha (hs _) hc hm)
    ⟨ha,hs,fun c n _ _ => hc c n,fun c k _ _ _ => hm c k⟩

/-- Setting the root paused word protects every other clause. -/
theorem closureInvD_pause_write {s : ContractState} (hi : ClosureInvD s) :
    ClosureInvD (s.writeSlot IdleCDOEpochVariant._paused.slot 1) := by
  have ho := invD_pause_repair hi.1.1.1.phase4 hi.1.1.1.2.tranches_distinct
  have ht : TrancheConsistency (s.writeSlot IdleCDOEpochVariant._paused.slot 1) := by
    have htc (tr : Address) (hi : TokenConsistency s tr 0 2) :
        TokenConsistency (s.writeSlot IdleCDOEpochVariant._paused.slot 1) tr 0 2 := by
      constructor
      · simpa [ContractState.writeSlot] using hi.balances_le_supply
      · exact ((s.writeSlot IdleCDOEpochVariant._paused.slot 1).storageWords (.contractSlot tr.toNat 2)).isLt
    exact ⟨htc _ hi.1.1.2.aa,htc _ hi.1.1.2.bb⟩
  have hp : DefaultPhaseFrame s (s.writeSlot IdleCDOEpochVariant._paused.slot 1) := by
    refine ⟨Iff.rfl,rfl,rfl,?_,?_,?_⟩ <;>
      apply ContractState.readSlot_writeSlot_other <;> decide +kernel
  refine ⟨⟨⟨ho,ht⟩,hi.1.2.transport hp⟩,?_⟩
  exact hi.2

theorem epoch_ownerGuardian_check_state {s t : ContractState} {v : Unit}
    (h : IdleCDOEpochVariant._checkOnlyOwnerOrGuardian s = .success v t) : t = s := by
  simp only [IdleCDOEpochVariant._checkOnlyOwnerOrGuardian,IdleCDOEpochVariant._checkOnlyOwner,IdleCDOEpochVariant.owner,
    IdleCDOEpochVariant._checkNotAuthorized] at h
  vrun
  all_goals simp_all

theorem epoch_publicPause_effect {s t : ContractState} {v : Unit}
    (h : IdleCDOEpochVariant.pause s = .success v t) :
    AddrKeep (s.writeSlot IdleCDOEpochVariant._paused.slot 1) t ∧
    t.storageWords = (s.writeSlot IdleCDOEpochVariant._paused.slot 1).storageWords := by
  simp only [IdleCDOEpochVariant.pause] at h
  peel g q hg
  have he := epoch_ownerGuardian_check_state hg
  subst q
  simp only [IdleCDOEpochVariant._pause,IdleCDOEpochVariant._msgSender,if_true] at h
  vrun
  all_goals
    refine ⟨⟨rfl,rfl,?_⟩,rfl⟩
    intro k hk
    rfl

theorem epoch_pause_preserves_ClosureInvD {s t : ContractState} {v : Unit}
    (hi : ClosureInvD s) (h : IdleCDOEpochVariant.pause s = .success v t) : ClosureInvD t := by
  obtain ⟨ha,hw⟩ := epoch_publicPause_effect h
  exact closureInvD_of_words (closureInvD_pause_write hi) ha hw

/-- Successful generated public pause, with the entire strengthened pre-state. -/
theorem epoch_pause_closure_nonvacuous : ∃ s t v, ClosureInvD s ∧
    IdleCDOEpochVariant.pause s = .success v t ∧ ClosureInvD t := by
  let s := Deployment.Witness.after
  have hok : Witness.okB (IdleCDOEpochVariant.pause.run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨s,t,v,Deployment.Witness.after_ClosureInvD,hr,
    epoch_pause_preserves_ClosureInvD Deployment.Witness.after_ClosureInvD hr⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant
