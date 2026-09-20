import ParetoCreditVault.Audit.Verity.Source.Gate1Parity
import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant
import ParetoCreditVault.Audit.Spec.Predicates

/-!
APR-1 on the generated model (brief `audit/briefs/guarantee-apr-1.md`).

Owner statement: once an epoch starts, the APR inputs USED for calculations
stay fixed; next-epoch updates cannot alter running-epoch interest; the
setters of the pinned strategy lack a running-epoch guard, so the
counterexample is primary and any no-in-epoch-update assumption stays
visible (client answer 7, assumption A7 in `audit/assumptions.yaml`).

The APR input used for calculations is the strategy's `lastApr` word
(slot 206): `IdleCreditVault.getApr` returns it (Gate-1 lemma 1), the CDO's
`_getStrategyApr` reads exactly that word through the bound view hop (Gate-1
lemma 2, `Gate1ParityCdo.lean`), and every interest calculation of the epoch
variant (`_calcInterest`, L800-802, used by `startEpoch` L260-263,
`depositDuringEpoch` L691-697 and `_calcInterestWithdrawRequest` L865/L875)
goes through `_getStrategyApr`.

1. COUNTEREXAMPLE (primary). `IdleCreditVault.setApr` (source L225-235) checks
   only `msg.sender ∈ {idleCDO, manager}` and the cap; it never reads the
   CDO's `isEpochRunning`. `manager_setApr_writes_lastApr` is the symbolic
   success path (any state, CDO set, manager caller, cap disabled) and
   `ce_manager_setApr_moves_apr` a kernel evaluation on a concrete state
   whose CDO flag `isEpochRunning` (slot 286, read through the CDO's
   namespaced `contractSlot` channel) is set. `apr1_stability_refuted`
   instantiates `Spec.CurrentEpochAprStability` with the generated setter
   step and refutes it.

2. THEOREM under A7. `A7Step` lists the strategy transitions that remain
   possible on the APR surface when the manager does not call
   `setApr`/`setAprs`/`setAprsWithBuffer` and the owner does not call
   `setMaxApr` during a running epoch: the three setters attempted by any
   other caller (they revert and `Contract.run` restores the state, Gate-1
   lemmas 4 and 7), the live reader `getApr`, and the remaining admin
   surface that touches the APR-adjacent slots (`setMaxApr` by the owner,
   which writes slot 221 only; `setManager` by the owner; `setCanTransfer`
   by the manager). `apr_used_stable_under_A7` proves
   `Spec.CurrentEpochAprStability A7Step epochRunning aprUsed`. Note that
   `setMaxApr` alone cannot move `lastApr`, so the `setMaxApr` clause of A7
   is not needed for the reader-side statement. The CDO's own
   `_setScaledApr` (which calls `setAprsWithBuffer` as `idleCDO`) runs only in
   `_stopEpoch`, `stopEpochWithDuration` and `finalizeDefault`, i.e. outside
   a running epoch, and is not part of `A7Step`.

No `sorry`, no `native_decide`, no project axiom (see `Source/Axioms.lean`).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Apr1

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Gate1Parity

/-- The epoch variant's `isEpochRunning` word slot (IdleCDOEpochVariant, slot 286). -/
abbrev cdoIsEpochRunningSlot : Nat := Cdo.IdleCDOEpochVariant.isEpochRunning.slot
/-- The strategy's `canTransfer` word slot (slot 214). -/
abbrev canTransferSlot : Nat := IdleCreditVault.canTransfer.slot

example : cdoIsEpochRunningSlot = 286 ∧ canTransferSlot = 214 := by decide

/-- "An epoch is running": the CDO's `isEpochRunning` word, read from the
strategy's world through the CDO's namespaced `contractSlot` channel at the
`idleCDO` address, is nonzero. -/
abbrev epochRunning (s : ContractState) : Prop :=
  s.storageWords (.contractSlot (s.readAddrSlot idleCDOSlot).toNat cdoIsEpochRunningSlot) ≠ 0

/-- The APR input used for calculations: the strategy's `lastApr` word. -/
abbrev aprUsed (s : ContractState) : Nat := (s.readSlot lastAprSlot).val

/-- The post-state of running `c` on `s` under `Contract.run` (a revert
restores `s`). -/
abbrev after {α : Type} (c : Contract α) (s : ContractState) : ContractState :=
  (Contract.run c s).snd

/-! ### 1. Counterexample -/

/-- The generated `setApr` as a transition relation (successful runs). -/
abbrev stepSetApr (s s' : ContractState) : Prop :=
  ∃ apr : Uint256, (IdleCreditVault.setApr apr).run s = ContractResult.success () s'

/-- Symbolic success path of `setApr` for the manager with the CDO set and the
cap disabled: the only effect is the `lastApr` write (source L225-235). -/
theorem manager_setApr_writes_lastApr (s : ContractState) (apr : Uint256)
    (hcdo : s.readAddrSlot idleCDOSlot ≠ zeroAddress)
    (hsender : s.sender = s.readAddrSlot managerSlot)
    (hcap : s.readSlot maxAprSlot = 0) :
    (IdleCreditVault.setApr apr).run s = ContractResult.success () (s.writeSlot lastAprSlot apr) := by
  have hcdo0 : s.readAddrSlot idleCDOSlot ≠ 0 := hcdo
  simp [IdleCreditVault.setApr, msgSender, getStorageAddr, getStorage, setStorage, _root_.Verity.require, _root_.Verity.pure, _root_.Verity.bind, Bind.bind, Pure.pure, Contract.run, Contracts.revertCustomError, Contracts.formatCustomError, hcdo0, hsender, hcap]

/-- The manager can move the APR used for calculations while an epoch runs:
nothing in `setApr` consults the CDO's running flag. -/
theorem manager_can_move_apr_while_epoch_runs (s : ContractState) (apr : Uint256)
    (hrun : epochRunning s)
    (hcdo : s.readAddrSlot idleCDOSlot ≠ zeroAddress)
    (hsender : s.sender = s.readAddrSlot managerSlot)
    (hcap : s.readSlot maxAprSlot = 0)
    (hne : s.readSlot lastAprSlot ≠ apr) :
    ∃ s', stepSetApr s s' ∧ epochRunning s ∧ aprUsed s' ≠ aprUsed s := by
  refine ⟨s.writeSlot lastAprSlot apr, ⟨apr, manager_setApr_writes_lastApr s apr hcdo hsender hcap⟩, hrun, ?_⟩
  show ((s.writeSlot lastAprSlot apr).readSlot lastAprSlot).val ≠ (s.readSlot lastAprSlot).val
  rw [ContractState.readSlot_writeSlot_same]
  intro h
  exact hne (_root_.Verity.Core.Uint256.ext h).symm

/-- Concrete CE state: CDO at address 7 with `isEpochRunning = 1`, manager at
address 9 (the caller), `lastApr = 1000`, `maxApr = 0`. -/
def ceState : ContractState :=
  let s1 := ContractState.writeAddrSlot Verity.defaultState IdleCreditVault.idleCDO.slot (7 : Address)
  let s2 := ContractState.writeAddrSlot s1 IdleCreditVault.manager.slot (9 : Address)
  let s3 := ContractState.writeSlot s2 IdleCreditVault.lastApr.slot 1000
  let s4 := ContractState.writeSlot s3 IdleCreditVault.maxApr.slot 0
  let s5 := ContractState.writeContractSlot s4 7 cdoIsEpochRunningSlot 1
  { s5 with sender := (9 : Address) }

/-- The APR the manager sets mid-epoch. -/
def ceApr : Uint256 := 5000

def ceRun : ContractResult Unit := (IdleCreditVault.setApr ceApr).run ceState

def ceCheck : Bool :=
  match ceRun with
  | .success _ s' => decide (aprUsed s' ≠ aprUsed ceState)
  | .revert _ _ => false

theorem ce_epoch_running : epochRunning ceState := by decide

/-- CE-APR-1: on the concrete running-epoch state the manager's `setApr`
succeeds and changes the APR used for calculations (1000 → 5000). -/
theorem ce_manager_setApr_moves_apr : ceCheck = true := by decide

theorem ce_exists_move :
    ∃ s', stepSetApr ceState s' ∧ aprUsed s' ≠ aprUsed ceState := by
  have h : ceCheck = true := ce_manager_setApr_moves_apr
  unfold ceCheck at h
  revert h
  match hr : ceRun with
  | .success () s' =>
    intro h
    change decide (aprUsed s' ≠ aprUsed ceState) = true at h
    exact ⟨s', ⟨ceApr, hr⟩, of_decide_eq_true h⟩
  | .revert _ _ =>
    intro h
    change false = true at h
    exact absurd h Bool.false_ne_true

/-- APR-1 as stated (no assumption) is false for the generated model: the
manager's `setApr` step moves the APR used for calculations while an epoch
runs. -/
theorem apr1_stability_refuted :
    ¬ ParetoCreditVault.Audit.Spec.CurrentEpochAprStability stepSetApr epochRunning aprUsed := by
  intro h
  obtain ⟨s', hstep, hne⟩ := ce_exists_move
  exact hne (h ceState s' hstep ce_epoch_running)

/-! ### 2. Theorem under A7 -/

/-- Success path of `setMaxApr` for the owner: writes `maxApr` (slot 221) only. -/
theorem owner_setMaxApr_run (s : ContractState) (newMax : Uint256)
    (howner : s.sender = s.readAddrSlot ownerSlot) :
    (IdleCreditVault.setMaxApr newMax).run s = ContractResult.success () (s.writeSlot maxAprSlot newMax) := by
  simp [IdleCreditVault.setMaxApr, msgSender, getStorageAddr, getStorage, setStorage, setStorageAddr, _root_.Verity.require, _root_.Verity.pure, _root_.Verity.bind, Bind.bind, Pure.pure, Contract.run, Contracts.revertCustomError, Contracts.formatCustomError, howner]

/-- Success path of `setManager` for the owner: writes the `manager` address
slot (208) only. -/
theorem owner_setManager_run (s : ContractState) (m : Address)
    (howner : s.sender = s.readAddrSlot ownerSlot) :
    (IdleCreditVault.setManager m).run s = ContractResult.success () (s.writeAddrSlot managerSlot m) := by
  simp [IdleCreditVault.setManager, msgSender, getStorageAddr, getStorage, setStorage, setStorageAddr, _root_.Verity.require, _root_.Verity.pure, _root_.Verity.bind, Bind.bind, Pure.pure, Contract.run, Contracts.revertCustomError, Contracts.formatCustomError, howner]

/-- Success path of `setCanTransfer false` for the manager: writes
`canTransfer` (slot 214) only (source L948-951). -/
theorem manager_setCanTransfer_run (s : ContractState)
    (hsender : s.sender = s.readAddrSlot managerSlot) :
    (IdleCreditVault.setCanTransfer false).run s = ContractResult.success () (s.writeSlot canTransferSlot 0) := by
  simp [IdleCreditVault.setCanTransfer, msgSender, getStorageAddr, getStorage, setStorage, setStorageAddr, _root_.Verity.require, _root_.Verity.pure, _root_.Verity.bind, Bind.bind, Pure.pure, Contract.run, Contracts.revertCustomError, Contracts.formatCustomError, hsender]

/-- `aprUsed` after a run whose result is known. -/
theorem aprUsed_after_of_run {α : Type} {c : Contract α} {s : ContractState}
    {r : ContractResult α} (h : Contract.run c s = r) :
    aprUsed (after c s) = aprUsed r.snd := by
  show aprUsed (Contract.run c s).snd = aprUsed r.snd
  rw [h]

/-- A word write to another slot does not move `lastApr`. -/
-- (`slot` is a token of the contract DSL, so the binder is named `n`.)
theorem aprUsed_writeSlot_other (s : ContractState) {n : Nat}
    (h : lastAprSlot ≠ n) (v : Uint256) :
    aprUsed (s.writeSlot n v) = aprUsed s := by
  show ((s.writeSlot n v).readSlot lastAprSlot).val = (s.readSlot lastAprSlot).val
  rw [ContractState.readSlot_writeSlot_other s h v]

/-- An address-slot write does not move `lastApr` (the `.addr` channel is
disjoint from the `.slot` channel). -/
theorem aprUsed_writeAddrSlot (s : ContractState) (n : Nat) (a : Address) :
    aprUsed (s.writeAddrSlot n a) = aprUsed s := by
  show ((s.writeAddrSlot n a).readSlot lastAprSlot).val = (s.readSlot lastAprSlot).val
  simp [ContractState.readSlot]

/-- The strategy transitions on the APR surface that A7 leaves possible while
an epoch runs (assumption A7: the manager does not call `setApr`, `setAprs`,
`setAprsWithBuffer` and the owner does not call `setMaxApr`; the last clause
is kept for fidelity to A7 although `setMaxApr` cannot move `lastApr`). The
pre-state `s` is a parameter of the relation (not an index), so `cases` on an
`A7Step s s'` keeps `s` and substitutes only `s'`. -/
inductive A7Step (s : ContractState) : ContractState → Prop
  /-- `setApr` attempted by a caller that is neither the CDO nor the manager. -/
  | setAprByOther (apr : Uint256)
      (hcdo : s.readAddrSlot idleCDOSlot ≠ zeroAddress)
      (hsender : s.sender ≠ s.readAddrSlot idleCDOSlot)
      (hmanager : s.sender ≠ s.readAddrSlot managerSlot) :
      A7Step s (after (IdleCreditVault.setApr apr) s)
  /-- `setAprs` attempted by a caller that is neither the CDO nor the manager. -/
  | setAprsByOther (newUnscaled newApr : Uint256)
      (hcdo : s.readAddrSlot idleCDOSlot ≠ zeroAddress)
      (hsender : s.sender ≠ s.readAddrSlot idleCDOSlot)
      (hmanager : s.sender ≠ s.readAddrSlot managerSlot) :
      A7Step s (after (IdleCreditVault.setAprs newUnscaled newApr) s)
  /-- The live reader. -/
  | getAprView : A7Step s (after IdleCreditVault.getApr s)
  /-- `setMaxApr` by the owner (writes the cap only). -/
  | setMaxAprByOwner (newMax : Uint256)
      (howner : s.sender = s.readAddrSlot ownerSlot) :
      A7Step s (after (IdleCreditVault.setMaxApr newMax) s)
  /-- `setManager` by the owner. -/
  | setManagerByOwner (m : Address)
      (howner : s.sender = s.readAddrSlot ownerSlot) :
      A7Step s (after (IdleCreditVault.setManager m) s)
  /-- `setCanTransfer(false)` by the manager. -/
  | setCanTransferByManager
      (hsender : s.sender = s.readAddrSlot managerSlot) :
      A7Step s (after (IdleCreditVault.setCanTransfer false) s)

/-- APR-1 under A7: none of the `A7Step` transitions changes the APR used for
calculations (whether or not an epoch runs). -/
theorem apr_used_stable_under_A7 :
    ParetoCreditVault.Audit.Spec.CurrentEpochAprStability A7Step epochRunning aprUsed := by
  intro s s' hstep _
  cases hstep with
  | setAprByOther apr hcdo hsender hmanager =>
    exact aprUsed_after_of_run (setApr_rejected_caller_rolls_back s apr hcdo hsender hmanager)
  | setAprsByOther newUnscaled newApr hcdo hsender hmanager =>
    exact aprUsed_after_of_run
      (setAprs_auth_failure_rolls_back_unscaled s newUnscaled newApr hcdo hsender hmanager)
  | getAprView =>
    have h : Contract.run IdleCreditVault.getApr s =
        ContractResult.success (s.readSlot lastAprSlot) s := by
      simp [Contract.run, live_getApr_reads_lastApr s]
    exact aprUsed_after_of_run h
  | setMaxAprByOwner newMax howner =>
    have hne : lastAprSlot ≠ maxAprSlot := by decide
    exact (aprUsed_after_of_run (owner_setMaxApr_run s newMax howner)).trans
      (aprUsed_writeSlot_other s hne newMax)
  | setManagerByOwner m howner =>
    exact (aprUsed_after_of_run (owner_setManager_run s m howner)).trans
      (aprUsed_writeAddrSlot s managerSlot m)
  | setCanTransferByManager hsender =>
    have hne : lastAprSlot ≠ canTransferSlot := by decide
    exact (aprUsed_after_of_run (manager_setCanTransfer_run s hsender)).trans
      (aprUsed_writeSlot_other s hne 0)

end ParetoCreditVault.Audit.Verity.Source.Apr1
