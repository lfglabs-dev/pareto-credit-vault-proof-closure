import ParetoCreditVault.Audit.Spec.Predicates

/-!
APR0-1 arithmetic on the independent domain (`Nat`, source units of
`Audit/Spec/Units`). These are facts about the pinned APR-zero stored rate
(`IdleCreditVault.prepareStopEpochWithApr0`, L537:
`apr0RateByEpoch[epochNumber] = (_apr0NetInterest * 1e18) / _principal`)
and the per-user settlement (`_settleApr0`, L561:
`settledInterest += (_principal * _rate) / 1e18`).

This module imports only `Audit/Spec/Predicates` (which imports `Units`).
It does not mention any implementation body; the connection to the generated
model is made by the witnesses in `Audit/Verity/Source/Apr0.lean` and by the
brief `audit/briefs/guarantee-apr0-1.md`. No theorem here claims APR0-1.

Kernel `decide` / `rfl` only (same pattern as INTEREST-1 `start_formula_*`):
Spark build 18 at `b28dbb9` failed on a general `List.sum` lemma in this
module; the error line was truncated from the receipt `log_tail`.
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

/-- Residue identified by the owner statement: bucket allocation minus the
sum of rounded per-user interests. -/
def residue (principals : List Nat) (netInterest : Nat) : Nat :=
  netInterest -
    (principals.map (fun p =>
      perUserInterest p (storedRate netInterest principals.sum))).sum

theorem storedRate_of_positive_principal :
    Apr0StoredRate 100 1000 = some (storedRate 100 1000) := by
  decide

theorem storedRate_zero_principal :
    Apr0StoredRate 100 0 = none := rfl

/-- A request that is credited its own principal and its own rounded share
satisfies `Apr0PrincipalInterestOnce` (equality on the interest bound). -/
theorem apr0_once_of_rate :
    Apr0PrincipalInterestOnce 1000 1000
      (perUserInterest 1000 50000000000000000)
      (perUserInterest 1000 50000000000000000) :=
  ⟨rfl, Nat.le_refl _⟩

/-- Claim basis includes realized interest; the receipt burn is principal only
(source L343 / L405: burn `normal + apr0Principal`, pay that plus interest). -/
theorem claim_basis_ne_burn_of_positive_interest :
    (1000 : Nat) + 50 ≠ 1000 := by
  decide

/-- APR0 can have positive realized interest: net 100 on principal 1000 yields
rate `1e17` and per-user interest 10 on a 100-unit request. -/
theorem positive_realized_interest :
    storedRate 100 1000 = 10 ^ 17 ∧ perUserInterest 100 (10 ^ 17) = 10 := by
  decide

/-- Three unit principals in a bucket of 100: each gets 33, sum 99, residue 1.
Rounded individual interests (99) never exceed the bucket (100). -/
theorem residue_witness :
    Apr0RoundedSumWithinBucket
      ([1, 1, 1].map (fun p => perUserInterest p (storedRate 100 3))) 100 ∧
    residue [1, 1, 1] 100 = 1 ∧
    ([1, 1, 1].map (fun p => perUserInterest p (storedRate 100 3))) = [33, 33, 33] := by
  decide

/-- Two principals 400 and 600, net interest 100: rates and rounded shares
sum to 99 ≤ 100 (residue 1). -/
theorem rounded_sum_two_users :
    Apr0RoundedSumWithinBucket
      ([400, 600].map (fun p => perUserInterest p (storedRate 100 1000))) 100 ∧
    residue [400, 600] 100 = 1 := by
  decide

end ParetoCreditVault.Audit.Spec.Apr0Arithmetic
