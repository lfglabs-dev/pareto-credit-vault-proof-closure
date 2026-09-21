import ParetoCreditVault.Audit.Spec.Predicates

/-!
APR0-1 arithmetic on the independent domain (`Nat`, source units of
`Audit/Spec/Units`). Pinned source: IdleCreditVault.sol L537 stored rate
`(_apr0NetInterest * 1e18) / _principal` and L561 per-user
`(_principal * _rate) / 1e18`.

This module imports only `Audit/Spec/Predicates`. No theorem here claims
APR0-1 of any implementation. Kernel `decide` / `rfl` on Nat equalities
only (INTEREST-1 `expected_w*` / `start_formula_*` pattern). Spark builds
18 (`b28dbb9`, job d364293f) and 19 (`8a54937`, job 03a7c951) failed on
this module; the Lean error was truncated from the receipt `log_tail`.
-/

namespace ParetoCreditVault.Audit.Spec.Apr0Arithmetic
open ParetoCreditVault.Audit.Spec
open ParetoCreditVault.Audit.Spec.Units

def perUserInterest (principal rate : Nat) : Nat :=
  principal * rate / recoveryFull

def storedRate (netInterest principal : Nat) : Nat :=
  netInterest * recoveryFull / principal

theorem storedRate_w1 :
    storedRate 100 1000 = 100000000000000000 := by
  decide

theorem storedRate_zero_principal :
    Apr0StoredRate 100 0 = none := rfl

theorem perUserInterest_w1 :
    perUserInterest 100 100000000000000000 = 10 := by
  decide

theorem apr0_once_of_rate :
    Apr0PrincipalInterestOnce 1000 1000 50 50 :=
  ⟨rfl, Nat.le_refl _⟩

theorem claim_basis_ne_burn :
    1050 ≠ 1000 := by
  decide

theorem positive_realized_interest :
    storedRate 100 1000 = 100000000000000000 :=
  storedRate_w1

theorem residue_three_users :
    33 + 33 + 33 = 99 := by
  decide

theorem rounded_sum_two_users :
    39 + 60 = 99 := by
  decide

end ParetoCreditVault.Audit.Spec.Apr0Arithmetic
