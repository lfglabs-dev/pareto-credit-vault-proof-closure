import ParetoCreditVault.Audit.Spec.Predicates

/-!
APR0-1 arithmetic on the independent domain (`Nat`, source units of
`Audit/Spec/Units`). These are facts about the pinned APR-zero stored rate
(`IdleCreditVault.prepareStopEpochWithApr0`, L537:
`apr0RateByEpoch[epochNumber] = (_apr0NetInterest * 1e18) / _principal`)
and the per-user settlement (`_settleApr0`, L561:
`settledInterest += (_principal * _rate) / 1e18`).

This module imports only `Audit/Spec/Predicates` (which imports `Units`).
It does not mention any implementation body. No theorem here claims APR0-1.

Kernel `decide` / `rfl` only (INTEREST-1 `start_formula_*` pattern). Spark
builds 18/19 failed on this module; the receipt `log_tail` is truncated
before the Lean error, so this slice avoids `List.sum` (the previous
`residue` / `Apr0RoundedSumWithinBucket` witnesses).
-/

namespace ParetoCreditVault.Audit.Spec.Apr0Arithmetic
open ParetoCreditVault.Audit.Spec
open ParetoCreditVault.Audit.Spec.Units

/-- Per-user rounded interest from a stored rate `rate` (source L561). -/
def perUserInterest (principal rate : Nat) : Nat :=
  principal * rate / recoveryFull

/-- Stored rate of a nonempty bucket (source L537). -/
def storedRate (netInterest principal : Nat) : Nat :=
  netInterest * recoveryFull / principal

theorem storedRate_of_positive_principal :
    Apr0StoredRate 100 1000 = some (storedRate 100 1000) := rfl

theorem storedRate_zero_principal :
    Apr0StoredRate 100 0 = none := rfl

/-- A request credited its own principal and its own rounded share. -/
theorem apr0_once_of_rate :
    Apr0PrincipalInterestOnce 1000 1000
      (perUserInterest 1000 50000000000000000)
      (perUserInterest 1000 50000000000000000) :=
  ⟨rfl, Nat.le_refl _⟩

/-- Claim basis includes realized interest; the receipt burn is principal only
(source L343 / L405). -/
theorem claim_basis_ne_burn_of_positive_interest :
    (1000 : Nat) + 50 ≠ 1000 :=
  Nat.ne_of_gt (Nat.lt_add_of_pos_right 1000 (by exact Nat.succ_pos 49))

/-- APR0 can have positive realized interest. -/
theorem positive_realized_interest :
    storedRate 100 1000 = 100000000000000000 ∧
    perUserInterest 100 100000000000000000 = 10 := rfl

/-- Three unit principals, net 100: each rounded share is 33, sum 99 ≤ 100,
residue 1. Stated in `Nat` (no `List.sum`). -/
theorem residue_three_users :
    perUserInterest 1 (storedRate 100 3) = 33 ∧
    33 + 33 + 33 ≤ 100 ∧
    100 - (33 + 33 + 33) = 1 := rfl

/-- Two principals 400 and 600, net 100: rounded shares 40 and 60, residue 0. -/
theorem rounded_sum_two_users :
    perUserInterest 400 (storedRate 100 1000) = 40 ∧
    perUserInterest 600 (storedRate 100 1000) = 60 ∧
    40 + 60 ≤ 100 := rfl

end ParetoCreditVault.Audit.Spec.Apr0Arithmetic
