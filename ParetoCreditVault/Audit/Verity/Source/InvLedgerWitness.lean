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

/-- `pendingLedger_transport`: every premise (targeted `LedgerFrame`) on the
generated pause step, live guard on both sides. -/
theorem transport_nonvacuous : ∃ s t, PendingLedger s ∧ LedgerGuard s ∧ LedgerGuard t ∧
    (LedgerGuard t → LedgerGuard s) ∧ LedgerFrame s t ∧ PendingLedger t := by
  obtain ⟨s, t, v, hi, hg, hp, hf, hgt, hl⟩ := control_nonvacuous
  exact ⟨s, t, hi.pending_ledger, hg, hgt, fun _ => hg, ledgerFrame_of_controlFrame hf, hl⟩

/-- INV-1 internal invariant at the generated deployment witness. -/
theorem before_noFuture : NoFutureNormalReceipts before :=
  noFuture_of_receiptsZero Deployment.Witness.after_receipts_zero

theorem before_LedgerInv : InvFacts before ∧ NoFutureNormalReceipts before :=
  ⟨before_facts, before_noFuture⟩

/-- The generated witness with only the strategy epoch word 216 advanced to 1
(the epoch advance of the stop boundary). -/
def bumped : ContractState :=
  before.withStorageWords fun k =>
    if k = .contractSlot (strategyOf before).toNat IdleCreditVault.epochNumber.slot then 1
    else before.storageWords k

theorem bumped_strategy : strategyOf bumped = strategyOf before := by decide +kernel

theorem bumped_226 (u : Address) (e : Uint256) :
    normalReceipt bumped u e = normalReceipt before u e := by
  unfold normalReceipt
  rw [bumped_strategy]
  simp [bumped]

/-- `normalReceipt_zero_of_noFuture`: every premise jointly (`NoFuture` on the
generated deployment witness, 226 frame, strict advance). -/
theorem noFuture_nonvacuous : ∃ s t, NoFutureNormalReceipts s ∧
    (∀ u e, normalReceipt t u e = normalReceipt s u e) ∧
    (epochWord s).val < (epochWord t).val ∧
    ∀ u, normalReceipt t u (epochWord t) = 0 := by
  have hadv : (epochWord before).val < (epochWord bumped).val := by decide +kernel
  exact ⟨before, bumped, before_noFuture, bumped_226, hadv,
    normalReceipt_zero_of_noFuture before_noFuture bumped_226 hadv⟩

/-- `pendingLedger_of_delta`: every premise (frame instance `a = 0`). -/
theorem delta_nonvacuous : ∃ (s t : ContractState) (a : Nat), PendingLedger s ∧ LedgerGuard t ∧
    (LedgerGuard t → LedgerGuard s) ∧ epochWord t = epochWord s ∧
    (pendingWord t).val = (pendingWord s).val + a ∧
    normalEpochBucket t (epochWord t) + openAPR0Sum t =
      normalEpochBucket s (epochWord s) + openAPR0Sum s + a ∧ PendingLedger t :=
  ⟨before, before, 0, before_facts.pending_ledger, before_guard, id, rfl, (Nat.add_zero _).symm, (Nat.add_zero _).symm,
    before_facts.pending_ledger⟩

theorem before_openSum_zero : openAPR0Sum before = 0 :=
  openAPR0Sum_zero fun u => Or.inr (Deployment.Witness.after_receipts_zero.1 u).2.2.2.1

/-- `pendingLedger_of_cleared`: every premise jointly on the generated wired
deployment witness (an `InvFacts ∧ NoFutureNormalReceipts` state), live guard. -/
theorem cleared_nonvacuous : ∃ t, InvFacts t ∧ NoFutureNormalReceipts t ∧ LedgerGuard t ∧
    pendingWord t = 0 ∧ (∀ u, normalReceipt t u (epochWord t) = 0) ∧ openAPR0Sum t = 0 ∧
    PendingLedger t := by
  have hp : pendingWord before = 0 := by decide +kernel
  have hb : ∀ u, normalReceipt before u (epochWord before) = 0 :=
    fun u => (Deployment.Witness.after_receipts_zero.2.1 u _).1
  exact ⟨before, before_facts, before_noFuture, before_guard, hp, hb, before_openSum_zero,
    pendingLedger_of_cleared hp hb before_openSum_zero⟩

theorem bumped_219 (u : Nat) :
    bumped.storageWords (.scoped (strategyOf before).toNat (.mapChain 219 [u] 1)) =
      before.storageWords (.scoped (strategyOf before).toNat (.mapChain 219 [u] 1)) := by
  simp [bumped]

/-- `stopBoundary_preserves`: every premise jointly, source state the generated
wired deployment witness (`InvFacts ∧ NoFutureNormalReceipts`, live guard),
target the epoch-advanced state with a live guard. Abstract boundary target,
not a generated `stopEpoch` result. -/
theorem stopBoundary_nonvacuous : ∃ s t, InvFacts s ∧ NoFutureNormalReceipts s ∧
    LedgerGuard s ∧ LedgerGuard t ∧ strategyOf t = strategyOf s ∧ pendingWord t = 0 ∧
    (epochWord t).val = (epochWord s).val + 1 ∧
    (∀ u e, normalReceipt t u e = normalReceipt s u e) ∧
    (∀ u : Nat, t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 1)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 1))) ∧
    PendingLedger t ∧ NoFutureNormalReceipts t := by
  have hp : pendingWord bumped = 0 := by decide +kernel
  have hadv : (epochWord bumped).val = (epochWord before).val + 1 := by decide +kernel
  have hg : LedgerGuard bumped := by constructor <;> decide +kernel
  exact ⟨before, bumped, before_facts, before_noFuture, before_guard, hg, bumped_strategy, hp,
    hadv, bumped_226, bumped_219,
    stopBoundary_preserves before_facts.apr0_stamps before_noFuture bumped_strategy hp hadv
      bumped_226 bumped_219⟩

end ParetoCreditVault.Audit.Verity.Source.InvLedger.Witness
