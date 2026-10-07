import ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy
import ParetoCreditVault.Audit.Verity.Source.InvariantClosureControlFrame

/-!
# INV-1 track I-d: the `pending_ledger` field

Preservation infrastructure for `InvInterface.PendingLedger`
(open ∧ ¬defaulted ⇒ 211 = Σ_u 226[u][216] + Σ_u open APR0 principal):

* `pendingLedger_transport`: any step that keeps the strategy address, the
  strategy slots 211/216, the normal receipt words 226[u][e] and the APR0
  words 219[u]/0,1 (`LedgerFrame`), and does not *open* the guard, preserves
  the ledger. Instantiated for the generated CDO control entries
  (`ControlFrame`).
* `pendingLedger_of_delta`: a step that adds `a` to slot 211 and `a` to
  (normal bucket + open APR0 sum) at an unchanged epoch preserves the ledger
  (the shape of strategy `requestWithdraw`, normal branch L289-292 and APR0
  branch L284-285; a frame is `a = 0`).
* `pendingLedger_vacuous_*`: closed (`epochEndDate = 0`) or defaulted states.
* `pendingLedger_of_cleared`: the stop transaction boundary (211 cleared by
  `collectWithdrawFunds`, epoch advanced by `deposit`) re-establishes the
  ledger *provided* the new epoch has no normal receipts and no open APR0
  principal.
* `NoFutureNormalReceipts` (controller decision): INV-1's internal invariant
  is `InvFacts s ∧ NoFutureNormalReceipts s`; field 22 is unchanged. It holds
  at every fresh generated deployment (`run_NoFutureNormalReceipts`) and
  discharges the bucket proviso of `pendingLedger_of_cleared`
  (`normalReceipt_zero_of_noFuture`). Without it `PendingLedger` alone is not
  self-inductive (`InvLedgerObstruction`).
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

/-- INV-1 supporting clause (controller decision): no normal receipt is stored
for an epoch later than the current strategy epoch 216. -/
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

/-- Targeted ledger frame: exactly the words `PendingLedger` and
`NoFutureNormalReceipts` read on the strategy side. -/
structure LedgerFrame (s t : ContractState) : Prop where
  strategy : strategyOf t = strategyOf s
  pending : pendingWord t = pendingWord s
  epoch : epochWord t = epochWord s
  normal : ∀ (u : Address) (e : Uint256), normalReceipt t u e = normalReceipt s u e
  apr0Principal : ∀ u : Nat, t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 0)) =
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 0))
  apr0Stamp : ∀ u : Nat, t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 1)) =
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 1))

theorem normalEpochBucket_congr {s t : ContractState} {e : Uint256}
    (h : ∀ u, normalReceipt t u e = normalReceipt s u e) :
    normalEpochBucket t e = normalEpochBucket s e := by
  unfold normalEpochBucket
  simp only [h]

theorem openAPR0Sum_congr {s t : ContractState} (hst : strategyOf t = strategyOf s)
    (hep : epochWord t = epochWord s)
    (h0 : ∀ u : Nat, t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 0)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 0)))
    (h1 : ∀ u : Nat, t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 1)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 1))) :
    openAPR0Sum t = openAPR0Sum s := by
  unfold openAPR0Sum openAPR0Principal
  simp only [epochWord] at hep
  rw [hep]
  simp only [hst, h0, h1]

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

/-- Frame transport over the targeted `LedgerFrame` (guard not opened). -/
theorem pendingLedger_transport {s t : ContractState} (hi : PendingLedger s)
    (hguard : LedgerGuard t → LedgerGuard s) (hf : LedgerFrame s t) : PendingLedger t := by
  apply pendingLedger_of_delta 0 hi hguard hf.epoch
  · rw [hf.pending, Nat.add_zero]
  · rw [hf.epoch, normalEpochBucket_congr (hf.normal · _),
      openAPR0Sum_congr hf.strategy hf.epoch hf.apr0Principal hf.apr0Stamp, Nat.add_zero]

theorem noFuture_transport {s t : ContractState} (hi : NoFutureNormalReceipts s)
    (hf : LedgerFrame s t) : NoFutureNormalReceipts t := by
  intro u e he
  rw [hf.normal]
  exact hi u e (by rw [← hf.epoch]; exact he)

/-- `ControlFrame` (generated CDO control entries) implies `LedgerFrame`. -/
theorem ledgerFrame_of_controlFrame {s t : ContractState} (hf : ControlFrame s t) :
    LedgerFrame s t := by
  have hst : strategyOf t = strategyOf s :=
    congrArg wordToAddress (hf.addr.keys (.addr 212) trivial)
  refine ⟨hst, ?_, ?_, ?_, fun u => hf.maps _ _, fun u => hf.maps _ _⟩
  · unfold pendingWord; rw [hst]; exact hf.slots _ _
  · unfold epochWord; rw [hst]; exact hf.slots _ _
  · intro u e; unfold normalReceipt; rw [hst]; exact hf.maps _ _

/-! ## Generated control entries (pause / unpause / emergencyShutdown /
restoreOperations) -/

theorem controlFrame_preserves_PendingLedger {s t : ContractState}
    (hi : PendingLedger s) (hf : ControlFrame s t) : PendingLedger t := by
  have he := hf.scalar IdleCDOEpochVariant.epochEndDate.slot (by decide +kernel)
  have hd := hf.scalar IdleCDOEpochVariant.defaulted.slot (by decide +kernel)
  exact pendingLedger_transport hi (fun ⟨h1, h2⟩ => ⟨he ▸ h1, hd ▸ h2⟩)
    (ledgerFrame_of_controlFrame hf)

theorem controlFrame_preserves_NoFuture {s t : ContractState}
    (hi : NoFutureNormalReceipts s) (hf : ControlFrame s t) : NoFutureNormalReceipts t :=
  noFuture_transport hi (ledgerFrame_of_controlFrame hf)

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

/-- `NoFutureNormalReceipts` discharges the bucket proviso after the epoch
advances; only the strategy address and the 226 words are framed. -/
theorem normalReceipt_zero_of_noFuture {s t : ContractState} (hf : NoFutureNormalReceipts s)
    (h226 : ∀ (u : Address) (e : Uint256), normalReceipt t u e = normalReceipt s u e)
    (hadv : (epochWord s).val < (epochWord t).val) (u : Address) :
    normalReceipt t u (epochWord t) = 0 := by
  rw [h226]
  exact hf u (epochWord t) hadv

/-- After a strict epoch advance with the 219 words framed, a state whose
stamps satisfied `APR0StampRange` has no open APR0 principal. -/
theorem openAPR0Sum_zero_of_advance {s t : ContractState} (hr : APR0StampRange s)
    (hst : strategyOf t = strategyOf s)
    (h1 : ∀ u : Nat, t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 1)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 1)))
    (hadv : (epochWord s).val < (epochWord t).val) : openAPR0Sum t = 0 := by
  apply openAPR0Sum_zero
  intro u
  left
  intro he
  have hb := (hr u).1
  rw [hst, h1] at he
  have : (epochWord t).val ≤ (epochWord s).val := by
    rw [← he]; exact hb
  omega

/-- Stop transaction boundary over targeted hypotheses: 211 cleared, epoch
advanced by one, strategy address, 226 and 219/1 words framed, guard not
opened. From `APR0StampRange ∧ NoFutureNormalReceipts` before, both
`PendingLedger` and `NoFutureNormalReceipts` hold after. -/
theorem stopBoundary_preserves {s t : ContractState}
    (hr : APR0StampRange s) (hf : NoFutureNormalReceipts s)
    (hst : strategyOf t = strategyOf s)
    (hp : pendingWord t = 0)
    (hadv : (epochWord t).val = (epochWord s).val + 1)
    (h226 : ∀ (u : Address) (e : Uint256), normalReceipt t u e = normalReceipt s u e)
    (h1 : ∀ u : Nat, t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 1)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u] 1))) :
    PendingLedger t ∧ NoFutureNormalReceipts t := by
  have hlt : (epochWord s).val < (epochWord t).val := by omega
  refine ⟨pendingLedger_of_cleared hp (normalReceipt_zero_of_noFuture hf h226 hlt)
    (openAPR0Sum_zero_of_advance hr hst h1 hlt), ?_⟩
  intro u e he
  rw [h226]
  exact hf u e (by omega)

/-! ## Fresh deployment -/

theorem noFuture_of_receiptsZero {s : ContractState} (hr : ReceiptWordsZero s) :
    NoFutureNormalReceipts s :=
  fun u e _ => (hr.2.1 u e).1

/-- Every successful fresh generated deployment satisfies
`NoFutureNormalReceipts` (hypotheses of `run_PendingLedger`). -/
theorem run_NoFutureNormalReceipts
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Deployment.Fresh s)
    (h : Deployment.run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    NoFutureNormalReceipts (t.enterHop owner cdo) :=
  noFuture_of_receiptsZero
    (Deployment.run_receipts cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name hfresh h).1

/-- INV-1 internal invariant at deployment: `InvFacts ∧ NoFutureNormalReceipts`
(hypotheses exactly those of `InvFactsDeploy.run_InvFacts`). -/
theorem run_InvFacts_noFuture
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Deployment.Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hcstr : cdo ≠ strategy) (hctok : cdo ≠ token)
    (hcaa : cdo ≠ aa) (hcbb : cdo ≠ bb) (hstok : strategy ≠ token)
    (haaowner : aa ≠ owner) (hbbowner : bb ≠ owner)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress) (hto : token ≠ owner)
    (htranches : aa ≠ bb)
    (hfaddr : aa ≠ token ∧ aa ≠ strategy ∧ bb ≠ token ∧ bb ≠ strategy)
    (h : Deployment.run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    InvFacts (t.enterHop owner cdo) ∧ NoFutureNormalReceipts (t.enterHop owner cdo) :=
  ⟨InvFactsDeploy.run_InvFacts cdo strategy token aa bb owner manager borrower fund decimals
      apr limit split name hfresh howner hocdo hcstr hctok hcaa hcbb hstok haaowner hbbowner
      hc0 hs0 hto htranches hfaddr h,
    run_NoFutureNormalReceipts cdo strategy token aa bb owner manager borrower fund decimals
      apr limit split name hfresh h⟩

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
