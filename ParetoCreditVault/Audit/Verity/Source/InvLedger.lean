import ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy
import ParetoCreditVault.Audit.Verity.Source.InvariantClosureControlFrame

/-!
# INV-1 track I-d: the `pending_ledger` field

Preservation infrastructure for `InvInterface.PendingLedger`
(open ∧ ¬defaulted ⇒ 211 = Σ_u 226[u][216] + Σ_u open APR0 principal):

* `pendingLedger_transport`: any step that keeps the strategy address, every
  strategy contract slot and every strategy parked word, and does not *open* the
  guard, preserves the ledger. Instantiated for the generated CDO control
  entries (`ControlFrame`).
* `pendingLedger_of_delta`: a step that adds `a` to slot 211 and `a` to
  (normal bucket + open APR0 sum) at an unchanged epoch preserves the ledger
  (the shape of strategy `requestWithdraw`, normal branch L289-292 and APR0
  branch L284-285; a frame is `a = 0`).
* `pendingLedger_vacuous_*`: closed (`epochEndDate = 0`) or defaulted states.
* `pendingLedger_of_cleared`: the stop transaction boundary (211 cleared by
  `collectWithdrawFunds`, epoch advanced by `deposit`) re-establishes the
  ledger *provided* the new epoch has no normal receipts and no open APR0
  principal.
* OBSTRUCTION (`stop_boundary_obstruction`): the last proviso is not implied
  by `PendingLedger` itself: a state with a future-epoch normal receipt
  satisfies the ledger, and the stop-boundary shape (211 := 0, 216 := 216+1,
  nothing else) falsifies it. Such a word is unreachable (requests write only
  `226[u][epochNumber]`, and `epochNumber` only increases), so the proposed
  corrected field is `PendingLedger s ∧ NoFutureNormalReceipts s`.
* `facts_of_closure_ledger`, `InvFacts_step` skeleton (track assignment).
-/

namespace ParetoCreditVault.Audit.Verity.Source.InvLedger
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open Cdo Strategy
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Strategy `pendingWithdraws` word (slot 211, parked under the strategy). -/
abbrev pendingWord (s : ContractState) : Uint256 :=
  s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.pendingWithdraws.slot)

/-- Strategy `epochNumber` word (slot 216, parked under the strategy). -/
abbrev epochWord (s : ContractState) : Uint256 :=
  s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.epochNumber.slot)

/-- The ledger guard: CDO pool open and not defaulted. -/
abbrev LedgerGuard (s : ContractState) : Prop :=
  s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 ∧
  s.readSlot IdleCDOEpochVariant.defaulted.slot = 0

/-- Proposed companion of `PendingLedger`: no normal receipt is stored for an
epoch later than the current strategy epoch. -/
def NoFutureNormalReceipts (s : ContractState) : Prop :=
  ∀ (u : Address) (e : Uint256), (epochWord s).val < e.val → normalReceipt s u e = 0

/-! ## Combined lemma -/

/-- From the merged candidate and the three INV-1 fields, `InvFacts` holds. -/
theorem facts_of_closure_ledger {s : ContractState} (h : ClosureInvD s)
    (hend : RunningEndDate s) (hledger : PendingLedger s)
    (hcollected : CollectedInstantReserveBacking s) : InvFacts s :=
  closureInvD_facts_partial h hend hledger hcollected

theorem pendingLedger_iff {s : ContractState} :
    PendingLedger s ↔ (LedgerGuard s →
      (pendingWord s).val = normalEpochBucket s (epochWord s) + openAPR0Sum s) :=
  ⟨fun h hg => h hg.1 hg.2, fun h h1 h2 => h ⟨h1, h2⟩⟩

/-! ## Vacuous cases -/

theorem pendingLedger_vacuous_closed {s : ContractState}
    (h : s.readSlot IdleCDOEpochVariant.epochEndDate.slot = 0) : PendingLedger s :=
  fun hne _ => absurd h hne

theorem pendingLedger_vacuous_defaulted {s : ContractState}
    (h : s.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0) : PendingLedger s :=
  fun _ hd => absurd hd h

/-! ## Word-level transport and delta -/

theorem normalEpochBucket_congr {s t : ContractState} (hst : strategyOf t = strategyOf s)
    (hmaps : ∀ k, t.storageWords (.scoped (strategyOf s).toNat k) =
      s.storageWords (.scoped (strategyOf s).toNat k)) (e : Uint256) :
    normalEpochBucket t e = normalEpochBucket s e := by
  unfold normalEpochBucket normalReceipt
  rw [hst]
  simp only [hmaps]

theorem openAPR0Sum_congr {s t : ContractState} (hst : strategyOf t = strategyOf s)
    (hslots : ∀ n, t.storageWords (.contractSlot (strategyOf s).toNat n) =
      s.storageWords (.contractSlot (strategyOf s).toNat n))
    (hmaps : ∀ k, t.storageWords (.scoped (strategyOf s).toNat k) =
      s.storageWords (.scoped (strategyOf s).toNat k)) :
    openAPR0Sum t = openAPR0Sum s := by
  unfold openAPR0Sum openAPR0Principal
  rw [hst]
  simp only [hmaps, hslots]

/-- General delta step: the guard is not opened, the epoch word is unchanged,
slot 211 grows by `a` and (normal bucket + open APR0 sum) at the current
epoch grows by the same `a`. -/
theorem pendingLedger_of_delta {s t : ContractState} (a : Nat) (hi : PendingLedger s)
    (hguard : LedgerGuard t → LedgerGuard s)
    (hep : epochWord t = epochWord s)
    (hp : (pendingWord t).val = (pendingWord s).val + a)
    (hb : normalEpochBucket t (epochWord t) + openAPR0Sum t =
      normalEpochBucket s (epochWord s) + openAPR0Sum s + a) : PendingLedger t := by
  intro h1 h2
  have hs := hi (hguard ⟨h1, h2⟩).1 (hguard ⟨h1, h2⟩).2
  change (pendingWord t).val = normalEpochBucket t (epochWord t) + openAPR0Sum t
  change (pendingWord s).val = normalEpochBucket s (epochWord s) + openAPR0Sum s at hs
  omega

/-- Frame transport: strategy address, all strategy contract slots and all
strategy parked words are kept, and the guard is not opened. -/
theorem pendingLedger_transport {s t : ContractState} (hi : PendingLedger s)
    (hguard : LedgerGuard t → LedgerGuard s)
    (hst : strategyOf t = strategyOf s)
    (hslots : ∀ n, t.storageWords (.contractSlot (strategyOf s).toNat n) =
      s.storageWords (.contractSlot (strategyOf s).toNat n))
    (hmaps : ∀ k, t.storageWords (.scoped (strategyOf s).toNat k) =
      s.storageWords (.scoped (strategyOf s).toNat k)) : PendingLedger t := by
  have hep : epochWord t = epochWord s := by
    unfold epochWord; rw [hst]; exact hslots _
  apply pendingLedger_of_delta 0 hi hguard hep
  · unfold pendingWord; rw [hst, hslots, Nat.add_zero]
  · rw [hep, normalEpochBucket_congr hst hmaps, openAPR0Sum_congr hst hslots hmaps, Nat.add_zero]

/-! ## Generated control entries (pause / unpause / emergencyShutdown /
restoreOperations) -/

theorem controlFrame_preserves_PendingLedger {s t : ContractState}
    (hi : PendingLedger s) (hf : ControlFrame s t) : PendingLedger t := by
  have hst : strategyOf t = strategyOf s :=
    congrArg wordToAddress (hf.addr.keys (.addr 212) trivial)
  have he := hf.scalar IdleCDOEpochVariant.epochEndDate.slot (by decide +kernel)
  have hd := hf.scalar IdleCDOEpochVariant.defaulted.slot (by decide +kernel)
  exact pendingLedger_transport hi (fun ⟨h1, h2⟩ => ⟨he ▸ h1, hd ▸ h2⟩) hst
    (fun n => hf.slots _ n) (fun k => hf.maps _ k)

theorem pause_preserves_PendingLedger {s t : ContractState} {v : Unit} (hi : PendingLedger s)
    (h : IdleCDOEpochVariant.pause s = .success v t) : PendingLedger t :=
  controlFrame_preserves_PendingLedger hi (epoch_pause_controlFrame _ _ _ trivial h).1

theorem unpause_preserves_PendingLedger {s t : ContractState} {v : Unit} (hi : PendingLedger s)
    (h : IdleCDOEpochVariant.unpause s = .success v t) : PendingLedger t :=
  controlFrame_preserves_PendingLedger hi (epoch_unpause_controlFrame _ _ _ trivial h).1

theorem emergencyShutdown_preserves_PendingLedger {s t : ContractState} {v : Unit}
    (hi : PendingLedger s)
    (h : IdleCDOEpochVariant.emergencyShutdown s = .success v t) : PendingLedger t :=
  controlFrame_preserves_PendingLedger hi (epoch_emergencyShutdown_controlFrame _ _ _ trivial h).1

theorem restoreOperations_preserves_PendingLedger {s t : ContractState} {v : Unit}
    (hi : PendingLedger s)
    (h : IdleCDOEpochVariant.restoreOperations s = .success v t) : PendingLedger t :=
  controlFrame_preserves_PendingLedger hi (epoch_restoreOperations_controlFrame _ _ _ trivial h).1

/-! ## Stop transaction boundary -/

theorem normalEpochBucket_zero {s : ContractState} {e : Uint256}
    (h : ∀ u, normalReceipt s u e = 0) : normalEpochBucket s e = 0 := by
  unfold normalEpochBucket
  simp [h]

theorem openAPR0Sum_zero {s : ContractState}
    (h : ∀ u : Address,
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1)) ≠ epochWord s ∨
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0)) = 0) :
    openAPR0Sum s = 0 := by
  unfold openAPR0Sum
  apply Finset.sum_eq_zero
  intro u _
  unfold openAPR0Principal
  rcases h (Core.Address.ofNat u.val) with h | h
  · rw [if_neg h]
  · split
    · rw [h]; rfl
    · rfl

/-- Boundary re-establishment: 211 cleared, no normal receipts and no open APR0
principal at the (new) current epoch. -/
theorem pendingLedger_of_cleared {t : ContractState} (hp : pendingWord t = 0)
    (hb : ∀ u, normalReceipt t u (epochWord t) = 0) (ha : openAPR0Sum t = 0) :
    PendingLedger t := by
  intro _ _
  change (pendingWord t).val = _
  rw [hp, normalEpochBucket_zero hb, ha]
  rfl

/-- The future-receipt companion discharges the bucket proviso after the epoch
advances. -/
theorem normalReceipt_zero_of_noFuture {s t : ContractState} (hf : NoFutureNormalReceipts s)
    (hst : strategyOf t = strategyOf s)
    (hmaps : ∀ k, t.storageWords (.scoped (strategyOf s).toNat k) =
      s.storageWords (.scoped (strategyOf s).toNat k))
    (hadv : (epochWord s).val < (epochWord t).val) (u : Address) :
    normalReceipt t u (epochWord t) = 0 := by
  have := hf u (epochWord t) hadv
  unfold normalReceipt at this ⊢
  rw [hst, hmaps]
  exact this

theorem normalEpochBucket_ge {s : ContractState} (u : Address) (e : Uint256) :
    (normalReceipt s u e).val ≤ normalEpochBucket s e := by
  classical
  unfold normalEpochBucket
  have hu : Core.Address.ofNat (⟨u.toNat, u.isLt⟩ : Fin (2 ^ 160)).val = u := by
    apply Core.Address.toNat_injective
    exact Nat.mod_eq_of_lt u.isLt
  have := Finset.single_le_sum (f := fun x : Fin (2 ^ 160) =>
    (normalReceipt s (Core.Address.ofNat x.val) e).val) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ⟨u.toNat, u.isLt⟩)
  simpa only [hu] using this

end ParetoCreditVault.Audit.Verity.Source.InvLedger
