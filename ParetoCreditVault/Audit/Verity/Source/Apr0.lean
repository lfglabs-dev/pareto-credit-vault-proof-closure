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
`Spec.Apr0StoredRate`, `Spec.Apr0RoundedSumWithinBucket`
(`Audit/Spec/Predicates.lean`). Independent-domain arithmetic lives in
`Audit/Spec/Apr0Arithmetic.lean`.

1. Kernel witnesses of generated `_settleApr0` (source L545-565) and
   `_withdrawClaimAmountsForEpoch` (L862-881) on a concrete APR0 user:
   principal credited once, a second settle is a no-op, interest is paid
   but not burned. These bodies do not hop to the CDO.

2. Instantiation of `Spec.Apr0PrincipalInterestOnce` from those readings.

No `sorry`, no `native_decide`, no project axiom (see `Source/Axioms.lean`).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Apr0

open _root_.Verity
open _root_.Contracts
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Spec
open ParetoCreditVault.Audit.Spec.Apr0Arithmetic

/-! ### Signature probes (build-log only) -/

#check @IdleCreditVault._settleApr0
#check @IdleCreditVault._requestWithdrawApr0
#check @IdleCreditVault._withdrawClaimAmountsForEpoch
#check @IdleCreditVault.prepareStopEpochWithApr0
#check IdleCreditVault.apr0TotalPrincipal
#check IdleCreditVault.apr0RateByEpoch
#check IdleCreditVault.epochNumber
#check IdleCreditVault.RECOVERY_FULL

/-! ### Slots -/

abbrev epochNumberSlot : Nat := IdleCreditVault.epochNumber.slot
abbrev apr0TotalPrincipalSlot : Nat := IdleCreditVault.apr0TotalPrincipal.slot
abbrev unscaledAprSlot : Nat := IdleCreditVault.unscaledApr.slot
abbrev pendingWithdrawsSlot : Nat := IdleCreditVault.pendingWithdraws.slot
abbrev apr0UsersSlot : Nat := IdleCreditVault.apr0Users.slot
abbrev apr0RateByEpochSlot : Nat := IdleCreditVault.apr0RateByEpoch.slot

example : epochNumberSlot = 216 ∧ apr0TotalPrincipalSlot = 218 ∧
    unscaledAprSlot = 217 ∧ pendingWithdrawsSlot = 211 ∧
    apr0UsersSlot = 219 ∧ apr0RateByEpochSlot = 220 := by decide

/-- Solidity struct-mapping slot of `apr0Users[user].word`. -/
abbrev apr0MemberSlot (user : Address) (wordOffset : Nat) : Nat :=
  Contracts.structSlot apr0UsersSlot user.toNat wordOffset

abbrev principalOf (s : ContractState) (user : Address) : Uint256 :=
  s.readSlot (apr0MemberSlot user 0)
abbrev principalEpochOf (s : ContractState) (user : Address) : Uint256 :=
  s.readSlot (apr0MemberSlot user 1)
abbrev settledPrincipalOf (s : ContractState) (user : Address) : Uint256 :=
  s.readSlot (apr0MemberSlot user 2)
abbrev settledInterestOf (s : ContractState) (user : Address) : Uint256 :=
  s.readSlot (apr0MemberSlot user 3)

/-- Concrete APR0 user at address 11, open principal 1000 in epoch 1,
strategy `epochNumber = 2` (so `_settleApr0` is past the wait epoch),
stored rate `5e16` (= 5% of 1e18) on the symbolic `apr0RateByEpoch` channel. -/
def apr0User : Address := 11

def ceState : ContractState :=
  let s1 := ContractState.writeSlot Verity.defaultState epochNumberSlot 2
  let s2 := ContractState.writeSlot s1 (apr0MemberSlot apr0User 0) 1000
  let s3 := ContractState.writeSlot s2 (apr0MemberSlot apr0User 1) 1
  ContractState.writeMapUint s3 apr0RateByEpochSlot (1 : Uint256) 50000000000000000

def settleRun : ContractResult Unit := IdleCreditVault._settleApr0 apr0User ceState

def settleOk : Bool :=
  match settleRun with
  | .success _ s' =>
    decide
      (settledPrincipalOf s' apr0User = (1000 : Uint256) ∧
        principalOf s' apr0User = (0 : Uint256) ∧
        principalEpochOf s' apr0User = (0 : Uint256) ∧
        settledInterestOf s' apr0User = (50 : Uint256))
  | .revert _ _ => false

/-- `_settleApr0` credits the request principal once and the request-epoch
rounded share (`1000 * 5e16 / 1e18 = 50`). -/
theorem settle_credits_principal_once : settleOk = true := by decide

def afterSettle : ContractState :=
  match settleRun with
  | .success _ s' => s'
  | .revert _ s' => s'

def settleAgain : ContractResult Unit := IdleCreditVault._settleApr0 apr0User afterSettle

def settleAgainOk : Bool :=
  match settleAgain with
  | .success _ s' =>
    decide
      (settledPrincipalOf s' apr0User = settledPrincipalOf afterSettle apr0User ∧
        principalOf s' apr0User = principalOf afterSettle apr0User ∧
        principalEpochOf s' apr0User = principalEpochOf afterSettle apr0User ∧
        settledInterestOf s' apr0User = settledInterestOf afterSettle apr0User)
  | .revert _ _ => false

/-- A second `_settleApr0` is a no-op: principal and interest are not credited twice. -/
theorem settle_second_call_is_noop : settleAgainOk = true := by decide

def claimRun : ContractResult (Uint256 × Uint256) :=
  IdleCreditVault._withdrawClaimAmountsForEpoch apr0User 1 ceState

def claimOk : Bool :=
  match claimRun with
  | .success (claimBasis, burnAmount) _ =>
    decide (claimBasis = (1050 : Uint256) ∧ burnAmount = (1000 : Uint256))
  | .revert _ _ => false

/-- Claim basis includes APR0 interest; the receipt burn is principal only
(source L403-405). -/
theorem claim_amounts_interest_not_burned : claimOk = true := by decide

theorem apr0_once_generated :
    Apr0PrincipalInterestOnce 1000 1000 50 50 :=
  apr0_once_of_rate 1000 50000000000000000

theorem apr0_positive_realized : 0 < (50 : Nat) := Nat.succ_pos _

end ParetoCreditVault.Audit.Verity.Source.Apr0
