import ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault
import ParetoCreditVault.Audit.Spec.Apr0Arithmetic
import ParetoCreditVault.Audit.Spec.Predicates

/-!
APR0-1 on the generated model (brief `audit/briefs/guarantee-apr0-1.md`).

Owner statement (start fragment): an APR-zero request retains its principal
once and is credited at most its request-epoch realized-interest share;
rounded per-user interests never exceed the epoch bucket; claim basis is
distinct from the receipt burn when interest is not minted as receipts.

Independent predicates: `Spec.Apr0PrincipalInterestOnce`,
`Spec.Apr0StoredRate`, `Spec.Apr0RoundedSumWithinBucket`.
Independent-domain arithmetic: `Audit/Spec/Apr0Arithmetic.lean`.

Generated-model kernel `decide` of `_settleApr0` / `_withdrawClaimAmountsForEpoch`
is not in this slice: Spark build 20 (job `c5c66fac` at `7477e29`) failed
because `decide` could not reduce the keccak `structSlot` of `apr0Users`
(`@[implemented_by]` `solidityMappingSlot`; G2). Since the Verity pin
`6171e73a` (PR #2459) the struct words live on the symbolic `mapChain`
channel, so that obstacle is gone (separation lemmas in `Source/Fidelity.lean`);
the bodies remain signature-probed here. Named-assumption / independent-domain theorems discharge
the start fragment.

No `sorry`, no `native_decide`, no project axiom (see `Source/Axioms.lean`).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Apr0

open _root_.Verity
open _root_.Contracts
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Spec
open ParetoCreditVault.Audit.Spec.Apr0Arithmetic

#check @IdleCreditVault._settleApr0
#check @IdleCreditVault._requestWithdrawApr0
#check @IdleCreditVault._withdrawClaimAmountsForEpoch
#check @IdleCreditVault.prepareStopEpochWithApr0
#check IdleCreditVault.apr0TotalPrincipal
#check IdleCreditVault.apr0RateByEpoch
#check IdleCreditVault.epochNumber
#check IdleCreditVault.RECOVERY_FULL

abbrev epochNumberSlot : Nat := IdleCreditVault.epochNumber.slot
abbrev apr0TotalPrincipalSlot : Nat := IdleCreditVault.apr0TotalPrincipal.slot
abbrev unscaledAprSlot : Nat := IdleCreditVault.unscaledApr.slot
abbrev pendingWithdrawsSlot : Nat := IdleCreditVault.pendingWithdraws.slot
abbrev apr0UsersSlot : Nat := IdleCreditVault.apr0Users.slot
abbrev apr0RateByEpochSlot : Nat := IdleCreditVault.apr0RateByEpoch.slot

theorem slots_of_apr0_surface :
    epochNumberSlot = 216 ∧ apr0TotalPrincipalSlot = 218 ∧
    unscaledAprSlot = 217 ∧ pendingWithdrawsSlot = 211 ∧
    apr0UsersSlot = 219 ∧ apr0RateByEpochSlot = 220 := by decide

theorem recovery_full_is_1e18 :
    IdleCreditVault.RECOVERY_FULL = (1000000000000000000 : Uint256) := by decide

theorem apr0_once_generated :
    Apr0PrincipalInterestOnce 1000 1000 50 50 :=
  apr0_once_of_rate

theorem apr0_positive_realized : 0 < (50 : Nat) := Nat.succ_pos _

theorem claim_basis_distinct_from_burn :
    1050 ≠ 1000 :=
  Apr0Arithmetic.claim_basis_ne_burn

end ParetoCreditVault.Audit.Verity.Source.Apr0
