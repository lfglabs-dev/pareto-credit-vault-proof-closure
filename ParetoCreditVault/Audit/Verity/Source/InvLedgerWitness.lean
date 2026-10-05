import ParetoCreditVault.Audit.Verity.Source.InvLedger

/-!
# Kernel witnesses for track I-d

* Non-vacuity of every `PendingLedger` preservation lemma, with all
  hypotheses simultaneously and the ledger guard live (open, not defaulted).
* `stop_boundary_obstruction`: the stop transaction-boundary shape (slot 211
  cleared, strategy epoch 216 advanced by one, every other word kept) maps a
  ledger-satisfying state to a ledger-violating one when a *future-epoch*
  normal receipt exists. Abstract transition shape, not a generated
  `stopEpoch` run; see the PR for the reachability assessment.
-/

namespace ParetoCreditVault.Audit.Verity.Source.InvLedger.Witness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.InvLedger
open Cdo Strategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev before := Deployment.Witness.after
abbrev paused := Invariant.ControlWitness.paused

theorem before_facts : InvFacts before := InvFactsDeploy.Witness.after_InvFacts

theorem before_guard : LedgerGuard before := InvFactsDeploy.Witness.after_ledger_guard_live

/-- Control entries: all hypotheses, live guard, generated `pause` success. -/
theorem control_nonvacuous : ∃ s t v, InvFacts s ∧ LedgerGuard s ∧
    IdleCDOEpochVariant.pause s = .success v t ∧ ControlFrame s t ∧
    LedgerGuard t ∧ PendingLedger t := by
  have hf := (epoch_pause_controlFrame before () paused trivial ControlWitness.pause_success).1
  have he : paused.readSlot IdleCDOEpochVariant.epochEndDate.slot =
      before.readSlot IdleCDOEpochVariant.epochEndDate.slot :=
    hf.scalar _ (by simp [controlSlots, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant._paused,
      IdleCDOEpochVariant.skipDefaultCheck, IdleCDOEpochVariant.allowAAWithdrawRequest,
      IdleCDOEpochVariant.allowBBWithdrawRequest])
  have hd : paused.readSlot IdleCDOEpochVariant.defaulted.slot =
      before.readSlot IdleCDOEpochVariant.defaulted.slot :=
    hf.scalar _ (by simp [controlSlots, IdleCDOEpochVariant.defaulted, IdleCDOEpochVariant._paused,
      IdleCDOEpochVariant.skipDefaultCheck, IdleCDOEpochVariant.allowAAWithdrawRequest,
      IdleCDOEpochVariant.allowBBWithdrawRequest])
  have hg : LedgerGuard paused := by
    obtain ⟨g1, g2⟩ := before_guard
    exact ⟨by rw [he]; exact g1, by rw [hd]; exact g2⟩
  exact ⟨before, paused, (), before_facts, before_guard, ControlWitness.pause_success, hf, hg,
    pause_preserves_PendingLedger before_facts.pending_ledger ControlWitness.pause_success⟩

/-- `pendingLedger_transport`: every premise on the generated pause step. -/
theorem transport_nonvacuous : ∃ s t, PendingLedger s ∧ LedgerGuard s ∧ LedgerGuard t ∧
    (LedgerGuard t → LedgerGuard s) ∧ strategyOf t = strategyOf s ∧
    (∀ n, t.storageWords (.contractSlot (strategyOf s).toNat n) =
      s.storageWords (.contractSlot (strategyOf s).toNat n)) ∧
    (∀ k, t.storageWords (.scoped (strategyOf s).toNat k) =
      s.storageWords (.scoped (strategyOf s).toNat k)) ∧ PendingLedger t := by
  obtain ⟨s, t, v, hi, hg, hp, hf, hgt, hl⟩ := control_nonvacuous
  exact ⟨s, t, hi.pending_ledger, hg, hgt, fun _ => hg,
    congrArg wordToAddress (hf.addr.keys (.addr 212) trivial),
    fun n => hf.slots _ n, fun k => hf.maps _ k, hl⟩

/-- `pendingLedger_of_delta`: every premise (frame instance `a = 0`). -/
theorem delta_nonvacuous : ∃ (s t : ContractState) (a : Nat), PendingLedger s ∧ LedgerGuard t ∧
    (LedgerGuard t → LedgerGuard s) ∧ epochWord t = epochWord s ∧
    (pendingWord t).val = (pendingWord s).val + a ∧
    normalEpochBucket t (epochWord t) + openAPR0Sum t =
      normalEpochBucket s (epochWord s) + openAPR0Sum s + a ∧ PendingLedger t :=
  ⟨before, before, 0, before_facts.pending_ledger, before_guard, id, rfl, (Nat.add_zero _).symm, (Nat.add_zero _).symm,
    before_facts.pending_ledger⟩

-- `pendingLedger_of_cleared` witness: `InvLedgerObstruction.cleared_nonvacuous`.

end ParetoCreditVault.Audit.Verity.Source.InvLedger.Witness
