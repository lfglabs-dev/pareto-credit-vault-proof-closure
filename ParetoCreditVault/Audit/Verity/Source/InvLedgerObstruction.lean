import ParetoCreditVault.Audit.Verity.Source.InvLedger

/-! Stop-boundary obstruction for `PendingLedger` (track I-d). Abstract transition shape, not a generated `stopEpoch` run. -/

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

/-! ## Stop-boundary obstruction -/

/-- A normal receipt of user `0` stamped for the epoch after the current one. -/
def futureKey : StorageKey := .scoped 0 (.mapChain 226 [0, 1] 0)

/-- Open, non-defaulted pool; strategy word world 0; epoch 0; 211 = 0; one
future-epoch normal receipt. -/
def obsBefore : ContractState :=
  _root_.Verity.defaultState.withStorageWords fun k =>
    if k = .slot IdleCDOEpochVariant.epochEndDate.slot then 1
    else if k = futureKey then 1 else 0

/-- Stop-boundary shape: 211 stays cleared, epoch 216 advanced to 1. -/
def obsAfter : ContractState :=
  obsBefore.withStorageWords fun k =>
    if k = .contractSlot 0 IdleCreditVault.epochNumber.slot then 1 else obsBefore.storageWords k

theorem obs_strategy : strategyOf obsBefore = 0 ∧ strategyOf obsAfter = 0 := by
  constructor <;> decide +kernel

theorem obsBefore_ledger : PendingLedger obsBefore := by
  apply pendingLedger_of_cleared
  · decide +kernel
  · intro u
    simp [normalReceipt, obsBefore, futureKey, epochWord, obs_strategy.1]
  · apply openAPR0Sum_zero
    intro u
    right
    simp [obsBefore, futureKey, obs_strategy.1]

theorem obsBefore_receipts_zero (u : Address) :
    normalReceipt obsBefore u (epochWord obsBefore) = 0 := by
  simp [normalReceipt, obsBefore, futureKey, epochWord, obs_strategy.1]

theorem obsBefore_openSum_zero : openAPR0Sum obsBefore = 0 := by
  apply openAPR0Sum_zero
  intro u
  right
  simp [obsBefore, futureKey, obs_strategy.1]

/-- `pendingLedger_of_cleared`: every premise with a live guard. -/
theorem cleared_nonvacuous : ∃ t, LedgerGuard t ∧ pendingWord t = 0 ∧
    (∀ u, normalReceipt t u (epochWord t) = 0) ∧ openAPR0Sum t = 0 ∧ PendingLedger t :=
  ⟨obsBefore, by decide +kernel, by decide +kernel, obsBefore_receipts_zero,
    obsBefore_openSum_zero, obsBefore_ledger⟩

theorem obsAfter_not_ledger : ¬ PendingLedger obsAfter := by
  intro h
  have hl := h (by decide +kernel) (by decide +kernel)
  have hp : (pendingWord obsAfter).val = 0 := by decide +kernel
  have hr : (normalReceipt obsAfter 0 (epochWord obsAfter)).val = 1 := by decide +kernel
  have hge := normalEpochBucket_ge (s := obsAfter) 0 (epochWord obsAfter)
  simp only [pendingWord, epochWord] at hp hr hge
  rw [hp] at hl
  omega

/-- Kernel obstruction: guard live on both sides, 211 cleared, epoch advanced
by exactly one, strategy address and every strategy parked word kept, the
ledger holds before and fails after; the before state violates
`NoFutureNormalReceipts`. -/
theorem stop_boundary_obstruction : ∃ s t,
    LedgerGuard s ∧ LedgerGuard t ∧ PendingLedger s ∧ ¬ NoFutureNormalReceipts s ∧
    pendingWord t = 0 ∧ (epochWord t).val = (epochWord s).val + 1 ∧
    strategyOf t = strategyOf s ∧
    (∀ k, t.storageWords (.scoped (strategyOf s).toNat k) =
      s.storageWords (.scoped (strategyOf s).toNat k)) ∧
    ¬ PendingLedger t := by
  refine ⟨obsBefore, obsAfter, by decide +kernel, by decide +kernel, obsBefore_ledger, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, obsAfter_not_ledger⟩
  · intro hf
    have := hf 0 1 (by decide +kernel)
    revert this
    decide +kernel
  · intro k
    simp [obsAfter]

end ParetoCreditVault.Audit.Verity.Source.InvLedger.Witness
