import ParetoCreditVault.Audit.Spec.Predicates

/-!
CLAIM-1 arithmetic on the independent domain (`Nat`, source units of
`Audit/Spec/Units`). Pinned source: IdleCreditVault.sol
`_transferDefaultRecovery` (L912-917, generated model L373-382),
`_claimDefaultedWithdrawRequest` (L772-784),
`_claimPostDefaultWithdrawRequest` (L760-767),
`_transferFundedClaim` (L897-907):

* recovery payout `paid = floor(claimBasis * defaultRecoveryPrice / 1e18)`;
* every defaulted / post-default transfer subtracts from
  `defaultRecoveryReserve` (`remainingReserve + paid = reserveBefore`);
* post-default receipts are paid 1:1 (haircut already applied at request);
* old funded claims transfer without spending the recovery reserve;
* a zero payout is a no-op (dust / empty entitlement);
* overdraw (`paid > remainingReserve`) reverts via `subPanic`;
* repeated claims may pay 0 the second time, never repay (`count ≤ 1`).

This module imports only `Audit/Spec/Predicates`. No theorem here claims
CLAIM-1 of any implementation. Kernel `decide` / `rfl` on `Nat` equalities
only (RECOVERY-1 `RecoveryArithmetic` pattern).
-/

namespace ParetoCreditVault.Audit.Spec.ClaimArithmetic
open ParetoCreditVault.Audit.Spec
open ParetoCreditVault.Audit.Spec.Units

/-- Recovery payout of a defaulted receipt:
`floor(claimBasis * r / 1e18)`. -/
def recoveryPayout (claimBasis recoveryPrice : Nat) : Nat :=
  claimBasis * recoveryPrice / recoveryFull

/-- Remaining reserve after a recovery payout. -/
def remainingAfter (reserve payout : Nat) : Nat :=
  reserve - payout

/-- Post-default receipts are already haircut: paid 1:1, no second ratio. -/
def postDefaultPayout (requestAmount : Nat) : Nat :=
  requestAmount

/-! ### Conservation over a finite recovery sequence -/

theorem conservation_w1 :
    RecoveryReserveConservation 150 50 100 200 :=
  ⟨rfl, Nat.le_add_left 50 150⟩

theorem conservation_exhausted :
    RecoveryReserveConservation 150 0 150 0 :=
  ⟨rfl, Nat.le_refl 0⟩

/-- Dust need not be distributable: 1 unit remains after 99 paid. -/
theorem conservation_dust :
    RecoveryReserveConservation 100 1 99 1 :=
  ⟨rfl, Nat.le_refl 1⟩

/-- Old funded claims do not spend the recovery reserve: cumulative
recovery payouts stay 0 and remaining = initial. -/
theorem old_funded_preserves_reserve :
    RecoveryReserveConservation 150 150 0 400 :=
  ⟨rfl, Nat.le_add_left 150 250⟩

/-! ### Payout formula (shared multiplier, same `r` as RECOVERY-1) -/

theorem payout_par :
    recoveryPayout 200 recoveryFull = 200 := by decide

theorem payout_half :
    recoveryPayout 200 500000000000000000 = 100 := by decide

theorem payout_w1 :
    recoveryPayout 300 900000000000000000 = 270 := by decide

theorem payout_zero_price :
    recoveryPayout 300 0 = 0 := by decide

theorem payout_zero_basis :
    recoveryPayout 0 900000000000000000 = 0 := by decide

/-! ### Two-user sequence and remaining-reserve arithmetic -/

theorem remaining_after_w1 :
    remainingAfter 150 90 = 60 := by decide

theorem two_user_sequence :
    remainingAfter 150 90 = 60 ∧
    remainingAfter 60 60 = 0 ∧
    90 + 60 = 150 := by decide

/-! ### Post-default: no second haircut -/

theorem post_default_no_second_haircut :
    postDefaultPayout 80 = 80 ∧
    postDefaultPayout 80 ≠ recoveryPayout 80 500000000000000000 := by decide

/-! ### Single-use entitlements (Bool encoding; `List.Mem` is a recursive
def, not an inductive, so `cases`/`simp` on `∈` is the INTEREST-1
Decidable / build-25 class). Repeated claims may pay 0, never repay. -/

def paymentsAtMostOnce (xs : List Nat) : Bool :=
  xs.all (fun n => decide (n ≤ 1))

theorem single_use_w1 :
    paymentsAtMostOnce [1, 0, 1] = true := by decide

theorem single_use_empty :
    paymentsAtMostOnce [] = true := by decide

theorem single_use_zero_payout_clears :
    paymentsAtMostOnce [0] = true := by decide

/-! ### Named-assumption instantiations of the CLAIM-1 predicates -/

theorem conservation_generated_shape :
    RecoveryReserveConservation 270 0 270 270 :=
  ⟨rfl, Nat.le_refl 270⟩

end ParetoCreditVault.Audit.Spec.ClaimArithmetic
