import ParetoCreditVault.Audit.Verity.Source.Apr1
import ParetoCreditVault.Audit.Verity.Source.Interest1
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStrategy
import ParetoCreditVault.Audit.Verity.Source.G2LossWitnessFacts

/-!
# G-5 / APR-1 (under A-INV-FACTS; `CE-APR-1` & `APR-BUFFER-BYPASS-1` remediated at `2ac4eab34d`)

Named variant of `Spec.CurrentEpochAprStability` over ARBITRARY finite traces
of the strategy APR surface (`Apr1.A7Step`: `setAprs`/`setAprsWithBuffer`
attempted by ANY non-CDO caller — including `manager`! — on a wired strategy
under `Links.paretoCtxAtStrategy`, the conservative internal-helper step
`setAprByNonCdo` for `_setApr`, the `getApr` view, owner `setMaxApr`, owner
`setManager`, manager `setCanTransfer(false)`), started at the actual strategy
entry state of a CDO state satisfying `InvFacts` with a running epoch
(`isEpochRunning ≠ 0`, the CDO view read by `epochRunning`).

Main theorem `apr1_trace_under_invfacts_A7`: along every such trace the APR used
for calculations (strategy `lastApr`, slot 206) stays equal to the APR the CDO
reads at the start of the trace (`Interest1.strategyApr`, the word the
generated `_calcInterest` uses).

Remediations & internal helper characterization (`440fe500bf` / `2ac4eab34d`):
* `CE-APR-1` is **remediated** on wired deployments (`idleCDO ≠ 0`):
  `Apr1.ce_manager_setApr_reverts_while_running` (`apr1_manager_setApr_reverts_while_running`)
  proves that even with `sender = manager`, internal `_setApr` reverts with
  `"NotAllowed()"` while an epoch runs (and therefore both external APR setters
  `setAprs` and `setAprsWithBuffer` roll back).
* `APR-BUFFER-BYPASS-1` is **remediated** at `2ac4eab34d` by removing public
  1-arg `setApr` and making `_setApr` `internal` (`FunctionSpec.isInternal = true`);
  `apr1_internal_setApr_buffer_witness` characterizes the isolated internal
  helper `_setApr` on `bufferState` (not an externally reachable entrypoint).

Witness `apr1_joint_witness`: on the merged G-2 interface state
(`G2Loss.Witness.before`, all InvFacts fields, `isEpochRunning = 1`) a
two-step trace (non-CDO internal `_setApr` step, then `getApr`) is built from
actual generated runs, with every premise discharged.
-/

namespace ParetoCreditVault.Audit.Verity.Source.G5Apr
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Apr1
open ParetoCreditVault.Audit.Verity.Source.Gate1Parity
set_option maxRecDepth 20000

/-- Finite traces of APR-surface steps (strategy world), each pre-state inside a
running epoch. -/
inductive A7Trace : ContractState → ContractState → Prop where
  | nil (s : ContractState) : A7Trace s s
  | cons {s u t : ContractState} (running : epochRunning s) (step : A7Step s u)
      (tail : A7Trace u t) : A7Trace s t

/-- Every `A7Trace` keeps the APR used for calculations. -/
theorem a7Trace_aprUsed {s t : ContractState} (h : A7Trace s t) : aprUsed t = aprUsed s := by
  induction h with
  | nil => rfl
  | @cons s u t running step _ ih => exact ih.trans (apr_used_stable_under_A7 s u step running)

/-- The strategy entry state reads, as its own `lastApr`, the word the CDO
reads through `_getStrategyApr` (`Interest1.strategyApr`). -/
theorem entry_aprUsed (s : ContractState) (caller : Address) :
    aprUsed (strategyEntryState s caller) = (Interest1.strategyApr s).val := by
  rfl

/-- Inside the entry state, `epochRunning` reads the CDO's own `isEpochRunning`
word when the strategy's `idleCDO` is wired to the CDO (InvFacts field 1). -/
theorem entry_running {s : ContractState} (caller : Address) (hi : InvFacts s)
    (hr : s.readSlot Cdo.IdleCDOEpochVariant.isEpochRunning.slot ≠ 0) :
    epochRunning (strategyEntryState s caller) := by
  have hc := hi.deployment.cdo.strat_cdo
  have hs : strategyOf s = s.readAddrSlot 212 := rfl
  have he : (strategyEntryState s caller).readAddrSlot idleCDOSlot = s.thisAddress := by
    simp only [strategyEntryState, ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, ContractState.readAddrSlot, ContractState.storageAddr]
    rw [← hi.deployment.cdo.strat_eq] at hc
    exact hc
  unfold epochRunning
  rw [he]
  intro h0
  apply hr
  have h1 : s.storageWords (.slot cdoIsEpochRunningSlot) = 0 := by
    simpa [strategyEntryState, ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords] using h0
  exact h1

/-- APR-1 (under A-INV-FACTS): from any InvFacts CDO state with a running
epoch, every `A7Trace` of the strategy (entered by any non-CDO caller, including
`manager`!) keeps the APR used for calculations equal to the APR the CDO reads
at the start. -/
theorem apr1_trace_under_invfacts_A7 {s t : ContractState} (caller : Address)
    (_hi : InvFacts s)
    (_hr : s.readSlot Cdo.IdleCDOEpochVariant.isEpochRunning.slot ≠ 0)
    (htr : A7Trace (strategyEntryState s caller) t) :
    aprUsed t = (Interest1.strategyApr s).val :=
  (a7Trace_aprUsed htr).trans (entry_aprUsed s caller)

/-- `CE-APR-1` remediated: on the concrete running-epoch state, invoking
internal `_setApr` with `sender = manager` reverts with `"NotAllowed()"` and
rolls back. -/
theorem apr1_manager_setApr_reverts_while_running :
    (Strategy.IdleCreditVault._setApr (ctxAt ceState) ceApr).run ceState =
      ContractResult.revert "NotAllowed()" ceState :=
  ce_manager_setApr_reverts_while_running

/-- Isolated internal helper characterization (`APR-BUFFER-BYPASS-1` remediated
externally at `2ac4eab34d`): during the buffer between epochs, running the
internal helper `_setApr` directly updates `lastApr` without updating
`unscaledApr` (reachable externally only after `setAprs` / `setAprsWithBuffer`
writes `unscaledApr`). -/
theorem apr1_internal_setApr_buffer_witness :
    ∃ s', (Strategy.IdleCreditVault._setApr (ctxAt bufferState) 100).run bufferState =
      ContractResult.success () s' ∧
      aprUsed s' = 100 ∧
      unscaledAprOf s' = 1000 :=
  internal_setApr_buffer_witness

/-! ### Joint witness -/
namespace Witness

abbrev before : ContractState := G2Loss.Witness.before
abbrev caller : Address := 11
abbrev q0 : ContractState := strategyEntryState before caller
abbrev q1 : ContractState := after (Strategy.IdleCreditVault._setApr (ctxAt q0) 5000) q0
abbrev q2 : ContractState := after Strategy.IdleCreditVault.getApr q1

theorem running_cdo : before.readSlot Cdo.IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
  decide +kernel

theorem trace : A7Trace q0 q2 := by
  have r0 : epochRunning q0 := entry_running caller G2Loss.Witness.facts running_cdo
  have hrev : (Strategy.IdleCreditVault._setApr (ctxAt q0) 5000).run q0 =
      ContractResult.revert "NotAllowed()" q0 :=
    setApr_nonCdo_running_rolls_back
      (q0.readAddrSlot idleCDOSlot) q0.thisAddress (q0.readAddrSlot Strategy.IdleCreditVault.token.slot)
      q0 5000 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) r0
  have hq1 : q1 = q0 := by
    show (Contract.run (Strategy.IdleCreditVault._setApr (ctxAt q0) 5000) q0).snd = q0
    rw [hrev]
    rfl
  have r1 : epochRunning q1 := hq1 ▸ r0
  refine .cons r0 (.setAprByNonCdo 5000 (by decide +kernel) (by decide +kernel) (by decide +kernel)) ?_
  exact .cons r1 .getAprView (.nil q2)

/-- Every premise of `apr1_trace_under_invfacts_A7` holds together, with a
two-step trace of actual generated runs. -/
theorem apr1_joint_witness :
    ∃ s t, InvFacts s ∧ s.readSlot Cdo.IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 ∧
      A7Trace (strategyEntryState s caller) t ∧
      aprUsed t = (Interest1.strategyApr s).val :=
  ⟨before, q2, G2Loss.Witness.facts, running_cdo, trace,
    apr1_trace_under_invfacts_A7 caller G2Loss.Witness.facts running_cdo trace⟩

end Witness
end ParetoCreditVault.Audit.Verity.Source.G5Apr
