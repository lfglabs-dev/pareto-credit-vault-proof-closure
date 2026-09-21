import ParetoCreditVault.Audit.Spec.Predicates

/-!
RECOVERY-1 arithmetic on the independent domain (`Nat`, source units of
`Audit/Spec/Units`). Pinned source: IdleCreditVault.sol
`finalizeDefaultRecovery` (L661-710, generated model L977-1046):

* `activeBasis  = activeBalance + activeInterest` (`_defaultActiveInterestBasis`,
  fee net; waived when `fee == 0`);
* `pendingBasis = pendingWithdraws + (pendingInstant≠0 ?
  instantWithdrawClaimsByEpoch[epoch] : 0)` (`defaultPendingClaimBasis`);
* `T = activeBasis + pendingBasis` and the call reverts when `T == 0`;
* `R0 = _recoveredAmount + prefundedReserve + heldReserve` (the shared
  reserve `reserveAmount`, `_defaultPrefundedInstantReserve` +
  `defaultRecoveryReserve`);
* `recoveryPrice r = floor(R0 * 1e18 / T)` (`priceProd = R0 * RECOVERY_FULL`,
  `divPanic priceProd T`) — the ONE shared multiplier;
* `activeFinalNAV = floor(activeBasis * r / 1e18)` and
  `defaultBBNav = floor(defaultBBNav0 * r / 1e18)` reuse the SAME `r` over
  the two bases (equal ratio, not independently rounded percentages).

This module imports only `Audit/Spec/Predicates`. No theorem here claims
RECOVERY-1 of any implementation. Kernel `decide` / `rfl` on `Nat`/`Option`
equalities only (LOSS-1 `LossArithmetic` pattern).
-/

namespace ParetoCreditVault.Audit.Spec.RecoveryArithmetic
open ParetoCreditVault.Audit.Spec
open ParetoCreditVault.Audit.Spec.Units

/-- Counted total basis `T = activeBasis + pendingBasis`. -/
def totalBasis (activeBasis pendingBasis : Nat) : Nat :=
  activeBasis + pendingBasis

/-- Shared recovery reserve `R0 = recovered + prefunded + held`. -/
def reserveAmount (recovered prefunded held : Nat) : Nat :=
  recovered + prefunded + held

/-- Common recovery multiplier `r = floor(R0 * 1e18 / T)`. -/
def recoveryMultiplier (reserveR0 totalT : Nat) : Nat :=
  reserveR0 * recoveryFull / totalT

/-- A tranche's finalized NAV: its base scaled by the shared multiplier,
`floor(base * r / 1e18)`. Both AA and BB use the SAME `r`. -/
def trancheFinalNAV (base multiplier : Nat) : Nat :=
  base * multiplier / recoveryFull

/-! ### Multiplier is defined exactly on `T > 0` and matches the source floor -/

theorem multiplier_defined_w1 :
    RecoveryMultiplier 270 300 = some 900000000000000000 := by decide

theorem multiplier_undefined_zero :
    RecoveryMultiplier 5 0 = none := by decide

theorem recovery_multiplier_w1 :
    recoveryMultiplier 270 300 = 900000000000000000 := by decide

/-! ### Zero / subprecision / par / above-par recovery -/

/-- Zero recovery: `R0 = 0 ⇒ r = 0`. -/
theorem multiplier_zero_recovery :
    recoveryMultiplier 0 300 = 0 := by decide

/-- Subprecision recovery: `R0 < T ⇒ r < 1e18`. -/
theorem multiplier_subprecision :
    recoveryMultiplier 270 300 < recoveryFull := by decide

/-- Par recovery: `R0 = T ⇒ r = 1e18`. -/
theorem multiplier_par :
    recoveryMultiplier 300 300 = recoveryFull := by decide

/-- Above-par recovery: `R0 > T ⇒ r > 1e18`. -/
theorem multiplier_above_par :
    recoveryFull < recoveryMultiplier 600 300 := by decide

/-! ### Basis and reserve composition -/

theorem total_basis_w1 :
    totalBasis 500 300 = 800 := by decide

theorem reserve_amount_w1 :
    reserveAmount 100 30 20 = 150 := by decide

/-! ### One shared multiplier over the two defined bases

"Equal ratio" means a single multiplier `r` applied to the AA and BB bases,
NOT identical original-deposit percentages. At par both bases are preserved;
at a half multiplier both are halved by the same `r`. -/

theorem shared_multiplier_par :
    trancheFinalNAV 200 recoveryFull = 200 ∧
    trancheFinalNAV 100 recoveryFull = 100 := by decide

theorem shared_multiplier_half :
    recoveryMultiplier 300 600 = 500000000000000000 ∧
    trancheFinalNAV 200 (recoveryMultiplier 300 600) = 100 ∧
    trancheFinalNAV 100 (recoveryMultiplier 300 600) = 50 := by decide

/-! ### Named-assumption instantiation of the RECOVERY-1 predicate -/

/-- A successful one-time finalization on a `T = 300`, `R0 = 270` witness:
defaulted, not previously finalized, finalized afterwards, `T > 0`, and the
recorded multiplier is exactly `floor(270 * 1e18 / 300) = 9e17`. -/
theorem one_time_finalization_w1 :
    OneTimeDefaultFinalization true false true 270 300 900000000000000000 :=
  ⟨rfl, rfl, rfl, by decide, by decide⟩

end ParetoCreditVault.Audit.Spec.RecoveryArithmetic
