import ParetoCreditVault.Audit.Spec.Units

/-!
Independent formal predicates for the seven mandatory Pareto Credit Vault
properties (PRICE-1, APR-1, INTEREST-1, APR0-1, LOSS-1, RECOVERY-1, CLAIM-1).

STATUS: independent predicates over named observations. Implementation
modules instantiate selected fragments on generated executions; this module
does not assert that every clause of any guarantee has been discharged.
The guarantee registry (`audit/guarantees.yaml`) keeps all seven properties
OPEN. Existence of these predicates is not evidence of correctness and does
not discharge any clause of the owner brief.

Independence: this module imports only `Audit/Spec/Units` (source-pinned
constants). It does not import, quantify over, or reuse any canonical model
transition body, so the predicates cannot be made true by construction.
Parameters named `step`, `epochRunning`, `managerRegisteredLoss`,
`hardDefaultFinalization`, etc. are abstract observations that a future
canonical model and its independent reviewer must instantiate and justify.

Domains are explicit parameters rather than hidden validity assumptions:
predicates quantify over arbitrary states and arbitrary finite lists of
participants/payments supplied by the caller.
-/

namespace ParetoCreditVault.Audit.Spec
open ParetoCreditVault.Audit.Spec.Units

/-- Candidate well-formed initialized accounting checkpoint: the baseline
domain of every property. Provisional and unvalidated against the canonical
model; `audit/PROPERTIES.md` still requires a reviewed concrete checkpoint
predicate whose consistency is maintained through transitions. -/
structure Checkpoint where
  navAA : Nat
  navBB : Nat
  priceAA : Nat
  priceBB : Nat
  supplyAA : Nat
  supplyBB : Nat
  contractValue : Nat
  strategyUnderlyingBalance : Nat

/-- Minimal checkpoint coherence: the recorded contract value is exactly the
sum of the two tranche NAVs. Exact price-times-supply equality is explicitly
NOT assumed (see PROPERTIES.md units/domain notes). -/
def WellFormedCheckpoint (c : Checkpoint) : Prop :=
  c.contractValue = c.navAA + c.navBB

/-- PRICE-1 — Price preservation and permitted reductions.
For initialized nonempty tranches, an included epoch/accounting step may
strictly reduce a tranche price ONLY through a manager-registered loss or a
hard-default finalization. Saved prices, virtual observations, empty/wiped
tranches and ordinary/forced accounting distinctions are the instantiating
model's obligation; this predicate fixes the exception restriction itself. -/
def PricePreservation {State : Type}
    (step : State → State → Prop)
    (initializedNonempty : State → Prop)
    (tranchePrice : State → Nat)
    (managerRegisteredLoss hardDefaultFinalization : State → State → Prop) : Prop :=
  ∀ before after : State,
    step before after →
    initializedNonempty before →
    tranchePrice after < tranchePrice before →
    managerRegisteredLoss before after ∨ hardDefaultFinalization before after

/-- PRICE-1, revised statement (client proposal, 2026-09-23): "prices only go
down after a registered loss, a default, or management-fee accrual". Same
shape as `PricePreservation` with a third permitted reduction. The original
predicate is kept: its refutation (CE-1, a management-fee accrual) stays on
record, and this predicate is the one the revised PRICE-1 must establish.
`managementFeeAccrual` is an observation the instantiating model must
justify (a positive management fee accrued by the step), not a free escape
clause. -/
def PricePreservationWithFees {State : Type}
    (step : State → State → Prop)
    (initializedNonempty : State → Prop)
    (tranchePrice : State → Nat)
    (managerRegisteredLoss defaultEvent managementFeeAccrual : State → State → Prop) : Prop :=
  ∀ before after : State,
    step before after →
    initializedNonempty before →
    tranchePrice after < tranchePrice before →
    managerRegisteredLoss before after ∨ defaultEvent before after ∨
      managementFeeAccrual before after

/-- APR-1 — Current-epoch APR stability.
While an epoch is running, the APR input actually USED for interest
calculations is identical before and after any included step; next-epoch
updates cannot alter running-epoch interest. The pinned strategy setters
expose no running-epoch guard, so instantiating `epochRunning` and
`aprUsedForCalculations` against live `getApr` readers is expected to produce
a counterexample, which remains primary per the owner brief. -/
def CurrentEpochAprStability {State : Type}
    (step : State → State → Prop)
    (epochRunning : State → Prop)
    (aprUsedForCalculations : State → Nat) : Prop :=
  ∀ before after : State,
    step before after →
    epochRunning before →
    aprUsedForCalculations after = aprUsedForCalculations before

/-- INTEREST-1 — start-of-epoch expected interest, preserving the pinned
formula: `pendingFees + max(calcInterest(NAV) + signedAdjustment, 0)`, with the
signed adjustment cleared afterwards. Division order inside
`calcInterestWithApr` is the source order (see Units). -/
def startEpochExpectedInterest
    (pendingFees nav apr epochDuration : Nat) (signedAdjustment : Int) : Nat :=
  pendingFees + (max ((calcInterestWithApr nav apr epochDuration : Int) + signedAdjustment) 0).toNat

/-- Settlement observations extend the start predicate without changing its
original seven-argument meaning. Fees are the stop's charged-interest fee
observation, and deltas are a sum of independently specified adjustments. -/
inductive InterestPhase where
  | start
  | stop (specDeltas : Int) (fees : Nat)

/-- Source rounding: compute the full-duration interest first, then scale by
remaining epoch time plus buffer. APR/100 truncation happens in
`calcInterestWithApr`; the second floor division is intentional. -/
def depositEpochInterest (amount apr duration buffer remaining : Nat) : Nat :=
  calcInterestWithApr amount apr duration * (remaining + buffer) / (duration + buffer)

/-- The write-off cancels the tranche split adjustment before scaling. Both
floor divisions are retained; this need not equal full-duration interest. -/
def writeOffEpochInterest (amount apr duration buffer : Nat) : Nat :=
  (calcInterestWithApr amount apr duration * duration / (duration + buffer)) *
    (duration + buffer) / duration

/-- INTEREST-1: start commitment, or the actual STOP credit obtained from that
commitment plus independent signed adjustment sum minus charged fees,
clamped at zero. The signed start adjustment must have been cleared. The
optional phase preserves the original start-fragment predicate definition. -/
def CorrectEpochInterest
    (pendingFees nav apr epochDuration : Nat)
    (signedAdjustment : Int)
    (recordedInterest : Nat)
    (adjustmentAfter : Int)
    (phase : InterestPhase := .start) : Prop :=
  recordedInterest = (match phase with
    | .start => startEpochExpectedInterest pendingFees nav apr epochDuration signedAdjustment
    | .stop deltas fees =>
      ((startEpochExpectedInterest pendingFees nav apr epochDuration signedAdjustment : Int) +
        deltas - fees).toNat) ∧
  adjustmentAfter = 0

/-- APR0-1 — a single APR-zero request retains its principal exactly once and
is credited at most its own request epoch's realized-interest share; later
settlements, later requests and later epochs cannot credit it again. -/
def Apr0PrincipalInterestOnce
    (principalRequested principalCredited interestCredited requestEpochRealizedShare : Nat) : Prop :=
  principalCredited = principalRequested ∧
  interestCredited ≤ requestEpochRealizedShare

/-- APR0-1 — stored per-epoch APR0 rate:
`floor(netInterest * 1e18 / principal)`, defined only for positive principal
(the source reverts otherwise). -/
def Apr0StoredRate (netInterest principal : Nat) : Option Nat :=
  if principal = 0 then none
  else some (netInterest * recoveryFull / principal)

/-- APR0-1 — rounded per-user interest amounts never exceed the epoch bucket
allocation; the nonnegative residue `bucketAllocation - sum` is identified as
remaining in the bucket. -/
def Apr0RoundedSumWithinBucket (roundedInterests : List Nat) (bucketAllocation : Nat) : Prop :=
  roundedInterests.sum ≤ bucketAllocation

/-- LOSS-1 — Explicit-loss allocation.
For a successful registered-loss stop with eligible active basis `activeA` and
pending basis `pendingQ` (positive total), the pending tranche receives
exactly `floor(loss * pendingQ / (activeA + pendingQ))` and the remainder is
allocated active-side, BB first. The zero-basis case is excluded here because
the source rejects it; preserving that rejection is a separate clause. -/
def ExplicitLossAllocation
    (loss pendingQ activeA pendingAllocation activeAllocation : Nat) : Prop :=
  activeA + pendingQ > 0 ∧
  pendingAllocation = loss * pendingQ / (activeA + pendingQ) ∧
  pendingAllocation + activeAllocation = loss

/-- RECOVERY-1 — recovery multiplier:
`r = floor(R0 * 1e18 / T)`, defined only for total basis `T > 0`. -/
def RecoveryMultiplier (externalRecoveryR0 totalBasisT : Nat) : Option Nat :=
  if totalBasisT = 0 then none
  else some (externalRecoveryR0 * recoveryFull / totalBasisT)

/-- RECOVERY-1 — One-time backed default finalization.
Finalization requires the CDO to be defaulted, must not already be finalized,
succeeds exactly once, and records the shared multiplier
`floor(R0 * 1e18 / T)` over the actual counted basis `T > 0`. Basis
composition (active gross backing, applicable interest, current normal/APR0
and instant receipts, already-reserved funds, partial instant prefunding,
exclusion of old funded claims) is the instantiating model's obligation. -/
def OneTimeDefaultFinalization
    (cdoDefaulted finalizedBefore finalizedAfter : Bool)
    (externalRecoveryR0 totalBasisT recordedMultiplier : Nat) : Prop :=
  cdoDefaulted = true ∧
  finalizedBefore = false ∧
  finalizedAfter = true ∧
  totalBasisT > 0 ∧
  recordedMultiplier = externalRecoveryR0 * recoveryFull / totalBasisT

/-- CLAIM-1 — recovery reserve conservation and cash protection over arbitrary
finite eligible claim sequences: payouts deplete but never exceed the initial
recovery reserve, and the strategy's underlying balance always covers the
remaining reserve. Solvency must be DERIVED from finalization/allocation,
never assumed; dust need not be distributable. -/
def RecoveryReserveConservation
    (initialRecoveryReserve remainingReserve cumulativeRecoveryPayouts
     strategyUnderlyingBalance : Nat) : Prop :=
  remainingReserve + cumulativeRecoveryPayouts = initialRecoveryReserve ∧
  strategyUnderlyingBalance ≥ remainingReserve

/-- CLAIM-1 — single-use entitlements: over an arbitrary finite claim
sequence, each distinct entitlement is paid at most once (repeated claim
attempts may revert or return 0, but never repay). Other participants'
entitlements and backing are preserved. -/
def SingleUseClaims (paymentsPerEntitlement : List Nat) : Prop :=
  ∀ count ∈ paymentsPerEntitlement, count ≤ 1

end ParetoCreditVault.Audit.Spec
