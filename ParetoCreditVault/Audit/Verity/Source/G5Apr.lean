import ParetoCreditVault.Audit.Verity.Source.Apr1
import ParetoCreditVault.Audit.Verity.Source.Interest1
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStrategy
import ParetoCreditVault.Audit.Verity.Source.G2LossWitnessFacts

/-!
# G-5 / APR-1 (under A-INV-FACTS + A7)

Named variant of `Spec.CurrentEpochAprStability` over ARBITRARY finite traces
of the strategy APR surface left open by assumption A7 (`Apr1.A7Step`: rejected
`setApr`/`setAprs`/`setAprsWithBuffer` by non-CDO non-manager callers, the
`getApr` view, owner `setMaxApr`, owner `setManager`, manager
`setCanTransfer(false)`), started at the actual strategy entry state of a CDO
state satisfying `InvFacts` with a running epoch (`isEpochRunning ≠ 0`, the CDO
view read by `epochRunning`).

Main theorem `apr1_trace_under_invfacts_A7`: along every such trace the APR used
for calculations (strategy `lastApr`, slot 206) stays equal to the APR the CDO
reads at the start of the trace (`Interest1.strategyApr`, the word the
generated `_calcInterest` uses).

Scope (named, not hidden): the trace constructors are the A7 surface of
`Apr1`; that every OTHER generated strategy body leaves slot 206 unchanged is
the build-time T4 writer-surface check of `Apr1` (§3), not re-proved here as a
kernel theorem over all public bodies.

Why A7 is necessary (CE-APR-1, restated unchanged): `Apr1.apr1_stability_refuted`
— the manager's successful `setApr` moves `lastApr` while an epoch runs, so the
unrestricted statement is false; `apr1_requires_A7` below re-exports it.

Witness `apr1_joint_witness`: on the merged G-2 interface state
(`G2Loss.Witness.before`, all InvFacts fields, `isEpochRunning = 1`) a
two-step A7 trace (rejected foreign `setApr`, then `getApr`) is built from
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

/-- Finite traces of A7 steps (strategy world), each pre-state inside a
running epoch. -/
inductive A7Trace : ContractState → ContractState → Prop where
  | nil (s : ContractState) : A7Trace s s
  | cons {s u t : ContractState} (running : epochRunning s) (step : A7Step s u)
      (tail : A7Trace u t) : A7Trace s t

/-- Every A7 trace keeps the APR used for calculations. -/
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

/-- APR-1 (under A-INV-FACTS + A7): from any InvFacts CDO state with a running
epoch, every A7 trace of the strategy (entered by any caller) keeps the APR
used for calculations equal to the APR the CDO reads at the start. -/
theorem apr1_trace_under_invfacts_A7 {s t : ContractState} (caller : Address)
    (_hi : InvFacts s)
    (_hr : s.readSlot Cdo.IdleCDOEpochVariant.isEpochRunning.slot ≠ 0)
    (htr : A7Trace (strategyEntryState s caller) t) :
    aprUsed t = (Interest1.strategyApr s).val :=
  (a7Trace_aprUsed htr).trans (entry_aprUsed s caller)

/-- CE-APR-1, restated unchanged: without A7 the statement is false (the
manager's `setApr` moves `lastApr` while an epoch runs). This is why A7 is a
premise of the variant. -/
theorem apr1_requires_A7 :
    ¬ ParetoCreditVault.Audit.Spec.CurrentEpochAprStability stepSetApr epochRunning aprUsed :=
  apr1_stability_refuted

/-! ### Joint witness -/
namespace Witness

abbrev before : ContractState := G2Loss.Witness.before
abbrev caller : Address := 11
abbrev q0 : ContractState := strategyEntryState before caller
abbrev q1 : ContractState := after (Strategy.IdleCreditVault.setApr 5000) q0
abbrev q2 : ContractState := after Strategy.IdleCreditVault.getApr q1

theorem running_cdo : before.readSlot Cdo.IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
  decide +kernel

theorem trace : A7Trace q0 q2 := by
  have r0 : epochRunning q0 := entry_running caller G2Loss.Witness.facts running_cdo
  have r1 : epochRunning q1 := fun h => by
    have : q1.storageWords (.contractSlot (q1.readAddrSlot idleCDOSlot).toNat cdoIsEpochRunningSlot) ≠ 0 := by
      decide +kernel
    exact this h
  refine .cons r0 (.setAprByOther 5000 (by decide +kernel) (by decide +kernel) (by decide +kernel)) ?_
  exact .cons r1 .getAprView (.nil q2)

/-- Every premise of `apr1_trace_under_invfacts_A7` holds together, with a
nontrivial (the G-2 interface state carries `lastApr = 0`; a nonzero-APR
InvFacts state is not claimed here) two-step trace of actual generated runs. -/
theorem apr1_joint_witness :
    ∃ s t, InvFacts s ∧ s.readSlot Cdo.IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 ∧
      A7Trace (strategyEntryState s caller) t ∧
      aprUsed t = (Interest1.strategyApr s).val :=
  ⟨before, q2, G2Loss.Witness.facts, running_cdo, trace,
    apr1_trace_under_invfacts_A7 caller G2Loss.Witness.facts running_cdo trace⟩

end Witness
end ParetoCreditVault.Audit.Verity.Source.G5Apr
