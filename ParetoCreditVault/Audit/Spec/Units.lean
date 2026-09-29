/-!
Independent specification units for the Pareto Credit Vault assessment.

These constants and the interest formula are taken directly from the pinned
Solidity sources (`artifacts.lock.json`: idle-tranches
`54502d162e58fef706e7c3dfd24e59c442ae5576`) and the unit policy in
`audit/PROPERTIES.md`. This module intentionally imports NOTHING from the
implementation side (`Audit/Common`, future `Audit/Verity`): specifications
share units and observations, never transition bodies or
implementation-derived expected answers.

Values here are specification-level mathematical integers (`Nat`). Checked
Solidity word arithmetic with intermediate overflow and division order is the
canonical model's obligation (`ParetoCreditVault.Audit.Common.Arithmetic`),
not this module's.
-/

namespace ParetoCreditVault.Audit.Spec.Units

/-- Source accounting year: `YEAR = 365 days` (IdleCreditVault.sol). -/
def yearSeconds : Nat := 365 * 24 * 60 * 60

/-- `ONE_TRANCHE_TOKEN = 1e18`; tranche supplies and the APR base unit use
18 decimals. APR uses 1e18 per percentage point, so 100% is `100 * 1e18`. -/
def oneTrancheToken : Nat := 10 ^ 18

/-- `FULL_ALLOC = 100_000`: allocation percentage scale. -/
def fullAlloc : Nat := 100000

/-- `RECOVERY_FULL = 1e18`: recovery ratio and APR0 rate scale. -/
def recoveryFull : Nat := 10 ^ 18

/-- Epoch interest, preserving the source division order of
`IdleCDOEpochVariant._calcInterestWithApr`:
`_amount * (_apr / 100) * epochDuration / (365 days * ONE_TRANCHE_TOKEN)`.
The truncation of `_apr / 100` happens BEFORE the multiplications. -/
def calcInterestWithApr (amount apr epochDuration : Nat) : Nat :=
  amount * (apr / 100) * epochDuration / (yearSeconds * oneTrancheToken)

end ParetoCreditVault.Audit.Spec.Units
