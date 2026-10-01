import ParetoCreditVault.Audit.Verity.Source.InvariantRunning
import ParetoCreditVault.Audit.Verity.Source.Interest1Start
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem epoch_beforeUnpause_not_running {s t : ContractState} {v : Unit}
    (h : IdleCDOEpochVariant._beforeUnpause s = .success v t) :
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 ∧ t = s := by
  simp only [IdleCDOEpochVariant._beforeUnpause] at h
  vrun
  all_goals simp_all

theorem epoch_pause_paused {s t : ContractState} {v : Unit}
    (h : IdleCDOEpochVariant._pause s = .success v t) :
    t.readSlot IdleCDOEpochVariant._paused.slot ≠ 0 := by
  have hw := Interest1Start.pause_inv h
  change t.storageWords (.slot IdleCDOEpochVariant._paused.slot) ≠ 0
  rw [hw.1]
  change (s.writeSlot IdleCDOEpochVariant._paused.slot 1).readSlot IdleCDOEpochVariant._paused.slot ≠ 0
  rw [ContractState.readSlot_writeSlot_same]
  decide +kernel

theorem epoch_emergencyShutdown_paused {s t : ContractState} {allow : Bool} {v : Unit}
    (h : IdleCDOEpochVariant._emergencyShutdown allow s = .success v t) :
    t.readSlot IdleCDOEpochVariant._paused.slot ≠ 0 := by
  simp only [IdleCDOEpochVariant._emergencyShutdown,IdleCDOEpochVariant.paused,
    IdleCDOEpochVariant._pause,IdleCDOEpochVariant._msgSender,if_true] at h
  vrun
  all_goals simp_all [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
    IdleCDOEpochVariant._paused,IdleCDOEpochVariant.allowAAWithdrawRequest,
    IdleCDOEpochVariant.allowBBWithdrawRequest,IdleCDOEpochVariant.skipDefaultCheck,withEvent]
  all_goals exact epoch_pause_paused hs

theorem epoch_emergencyShutdown_runningPaused {s t : ContractState} {allow : Bool} {v : Unit}
    (h : IdleCDOEpochVariant._emergencyShutdown allow s = .success v t) : RunningPaused t := by
  intro _
  exact epoch_emergencyShutdown_paused h

theorem epoch_unpause_runningPaused {s t : ContractState} {v : Unit}
    (h : IdleCDOEpochVariant.unpause s = .success v t) : RunningPaused t := by
  unfold IdleCDOEpochVariant.unpause at h
  peel g s1 hg
  peel b s2 hb
  obtain ⟨hr,rfl⟩ := epoch_beforeUnpause_not_running hb
  cases v
  have hj := stopUnpause_success h
  apply RunningPaused.of_not_running
  change t.storageWords (.slot IdleCDOEpochVariant.isEpochRunning.slot) = 0
  rw [hj.sw]
  change (s2.writeSlot IdleCDOEpochVariant._paused.slot 0).readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0
  rw [ContractState.readSlot_writeSlot_other s2 (by decide +kernel) 0]
  exact hr

theorem epoch_publicPause_runningPaused {s t : ContractState} {v : Unit}
    (h : IdleCDOEpochVariant.pause s = .success v t) : RunningPaused t := by
  unfold IdleCDOEpochVariant.pause at h
  peel g s1 hg
  intro _
  exact epoch_pause_paused h

theorem epoch_publicEmergencyShutdown_runningPaused {s t : ContractState} {v : Unit}
    (h : IdleCDOEpochVariant.emergencyShutdown s = .success v t) : RunningPaused t := by
  unfold IdleCDOEpochVariant.emergencyShutdown at h
  peel g s1 hg
  exact epoch_emergencyShutdown_runningPaused h


theorem epoch_beforeUnpause_nonvacuous : ∃ s t v,
    IdleCDOEpochVariant._beforeUnpause s = .success v t ∧
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 ∧ t = s := by
  let s := Verity.defaultState
  have hok : Steps.Witness.okB (IdleCDOEpochVariant._beforeUnpause.run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨s,t,v,hr,epoch_beforeUnpause_not_running hr⟩

theorem epoch_emergencyShutdown_both_nonvacuous (alreadyPaused allow : Bool) : ∃ s t v,
    s.readSlot IdleCDOEpochVariant._paused.slot = (if alreadyPaused then 1 else 0) ∧
    IdleCDOEpochVariant._emergencyShutdown allow s = .success v t ∧
    t.readSlot IdleCDOEpochVariant._paused.slot ≠ 0 ∧ RunningPaused t := by
  let s := Verity.defaultState.writeSlot IdleCDOEpochVariant._paused.slot (if alreadyPaused then 1 else 0)
  have hok : Steps.Witness.okB ((IdleCDOEpochVariant._emergencyShutdown allow).run s) = true := by
    cases alreadyPaused <;> cases allow <;> decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨s,t,v,ContractState.readSlot_writeSlot_same _ _ _,hr,epoch_emergencyShutdown_paused hr,epoch_emergencyShutdown_runningPaused hr⟩

theorem epoch_pause_nonvacuous : ∃ s t v,
    IdleCDOEpochVariant._pause s = .success v t ∧ t.readSlot IdleCDOEpochVariant._paused.slot ≠ 0 := by
  let s := Verity.defaultState
  have hok : Steps.Witness.okB (IdleCDOEpochVariant._pause.run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨s,t,v,hr,epoch_pause_paused hr⟩

theorem epoch_unpause_nonvacuous : ∃ s t v,
    IdleCDOEpochVariant.unpause s = .success v t ∧ RunningPaused t := by
  let s := Verity.defaultState.writeSlot IdleCDOEpochVariant._paused.slot 1
  have hok : Steps.Witness.okB (IdleCDOEpochVariant.unpause.run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨s,t,v,hr,epoch_unpause_runningPaused hr⟩

theorem epoch_publicPause_nonvacuous : ∃ s t v,
    IdleCDOEpochVariant.pause s = .success v t ∧ RunningPaused t := by
  let s := Verity.defaultState
  have hok : Steps.Witness.okB (IdleCDOEpochVariant.pause.run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨s,t,v,hr,epoch_publicPause_runningPaused hr⟩

theorem epoch_publicEmergencyShutdown_nonvacuous : ∃ s t v,
    IdleCDOEpochVariant.emergencyShutdown s = .success v t ∧ RunningPaused t := by
  let s := Verity.defaultState
  have hok : Steps.Witness.okB (IdleCDOEpochVariant.emergencyShutdown.run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨s,t,v,hr,epoch_publicEmergencyShutdown_runningPaused hr⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
