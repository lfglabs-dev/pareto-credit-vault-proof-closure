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
-/

namespace ParetoCreditVault.Audit.Spec.Apr0Arithmetic
open ParetoCreditVault.Audit.Spec
open ParetoCreditVault.Audit.Spec.Units
set_option linter.unusedVariables false

/-- Per-user rounded interest from a stored rate `rate` (source L561). -/
def perUserInterest (principal rate : Nat) : Nat :=
  principal * rate / recoveryFull

/-- Stored rate of a nonempty bucket (source L537). -/
def storedRate (netInterest principal : Nat) : Nat :=
  netInterest * recoveryFull / principal

theorem storedRate_of_positive_principal (netInterest principal : Nat)
    (hp : principal ≠ 0) :
    Apr0StoredRate netInterest principal = some (storedRate netInterest principal) := by
  unfold Apr0StoredRate storedRate
  simp [hp]

theorem storedRate_zero_principal (netInterest : Nat) :
    Apr0StoredRate netInterest 0 = none := rfl

/-- Floor-division is superadditive in the numerator: `⌊a/d⌋ + ⌊b/d⌋ ≤ ⌊(a+b)/d⌋`. -/
theorem add_div_le (a b d : Nat) (hd : 0 < d) :
    a / d + b / d ≤ (a + b) / d := by
  have hmul : (a / d + b / d) * d ≤ a + b := by
    have ha : (a / d) * d ≤ a := Nat.div_mul_le_self a d
    have hb : (b / d) * d ≤ b := Nat.div_mul_le_self b d
    rw [Nat.add_mul]
    exact Nat.add_le_add ha hb
  exact (Nat.le_div_iff_mul_le hd).mpr hmul

theorem sum_nil : ([] : List Nat).sum = 0 := rfl

theorem sum_cons (a : Nat) (t : List Nat) : (a :: t).sum = a + t.sum := rfl

/-- Sum of per-element floors never exceeds the floor of the sum. -/
theorem sum_map_div_le (d : Nat) (xs : List Nat) (hd : 0 < d) :
    (xs.map (· / d)).sum ≤ xs.sum / d := by
  induction xs with
  | nil => simp [sum_nil]
  | cons a t ih =>
    rw [List.map_cons, sum_cons, sum_cons]
    exact Nat.le_trans (Nat.add_le_add_left ih (a / d)) (add_div_le a t.sum d hd)

theorem sum_mul_left (R : Nat) (xs : List Nat) :
    (xs.map (fun p => p * R)).sum = xs.sum * R := by
  induction xs with
  | nil => simp [sum_nil]
  | cons a t ih =>
    rw [List.map_cons, sum_cons, sum_cons, ih, Nat.add_mul]

/-- Residue identified by the owner statement: bucket allocation minus the
sum of rounded per-user interests. -/
def residue (principals : List Nat) (netInterest : Nat) : Nat :=
  netInterest -
    (principals.map (fun p =>
      perUserInterest p (storedRate netInterest principals.sum))).sum

/-- Rounded individual interest sums never exceed the epoch bucket allocation. -/
theorem rounded_sum_le_bucket (principals : List Nat) (netInterest : Nat) :
    Apr0RoundedSumWithinBucket
      (principals.map (fun p => perUserInterest p (storedRate netInterest principals.sum)))
      netInterest := by
  unfold Apr0RoundedSumWithinBucket perUserInterest storedRate
  have hd : 0 < recoveryFull := by decide
  have hsum :=
    sum_map_div_le recoveryFull
      (principals.map (fun p => p * (netInterest * recoveryFull / principals.sum))) hd
  have hsum' :
      (principals.map (fun p =>
        p * (netInterest * recoveryFull / principals.sum) / recoveryFull)).sum ≤
        (principals.map (fun p =>
          p * (netInterest * recoveryFull / principals.sum))).sum / recoveryFull := by
    simpa [List.map_map, Function.comp] using hsum
  rw [sum_mul_left] at hsum'
  have hle :
      principals.sum * (netInterest * recoveryFull / principals.sum) ≤
        netInterest * recoveryFull := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self (netInterest * recoveryFull) principals.sum
  have hdiv :
      (principals.sum * (netInterest * recoveryFull / principals.sum)) / recoveryFull ≤
        (netInterest * recoveryFull) / recoveryFull :=
    Nat.div_le_div_right hle
  have hr : netInterest * recoveryFull / recoveryFull = netInterest :=
    Nat.mul_div_right netInterest hd
  exact Nat.le_trans hsum' (hdiv.trans (by rw [hr]))

/-- A request that is credited its own principal and its own rounded share
satisfies `Apr0PrincipalInterestOnce` (equality on the interest bound). -/
theorem apr0_once_of_rate (principal rate : Nat) :
    Apr0PrincipalInterestOnce principal principal
      (perUserInterest principal rate) (perUserInterest principal rate) :=
  ⟨rfl, Nat.le_refl _⟩

/-- Claim basis includes realized interest; the receipt burn is principal only
(source L343 / L405: burn `normal + apr0Principal`, pay that plus interest). -/
theorem claim_basis_ne_burn_of_positive_interest (principal interest : Nat)
    (hi : 0 < interest) :
    principal + interest ≠ principal := by
  omega

/-- APR0 can have positive realized interest: net 100 on principal 1000 yields
rate `1e17` and per-user interest 10 on a 100-unit request. -/
theorem positive_realized_interest :
    storedRate 100 1000 = 10 ^ 17 ∧ perUserInterest 100 (10 ^ 17) = 10 := by
  decide

/-- Three unit principals in a bucket of 100: each gets 33, sum 99, residue 1. -/
theorem residue_witness :
    Apr0RoundedSumWithinBucket
      ([1, 1, 1].map (fun p => perUserInterest p (storedRate 100 3))) 100 ∧
    residue [1, 1, 1] 100 = 1 ∧
    ([1, 1, 1].map (fun p => perUserInterest p (storedRate 100 3))) = [33, 33, 33] := by
  decide

end ParetoCreditVault.Audit.Spec.Apr0Arithmetic
