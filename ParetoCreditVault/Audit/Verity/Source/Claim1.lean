import ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault
import ParetoCreditVault.Audit.Verity.Source.Links
import ParetoCreditVault.Audit.Spec.ClaimArithmetic
import ParetoCreditVault.Audit.Spec.Predicates

/-!
CLAIM-1 on the generated model (owner: `audit/guarantees.yaml`, CLAIM-1;
brief `audit/briefs/guarantee-claim-1.md`).

Owner statement (start fragment): complete single-use claims / reserve
protection — recovery payouts deplete but never exceed the initial reserve,
the strategy underlying balance covers the remaining reserve, each
entitlement is paid at most once, post-default requests are already haircut
(no second haircut), old funded claims do not spend the recovery reserve,
zero-payout clearing is a no-op.

Independent predicates: `Spec.RecoveryReserveConservation`,
`Spec.SingleUseClaims`.
Independent-domain arithmetic: `Audit/Spec/ClaimArithmetic.lean`.

Kernel `decide` of the full generated `_claimDefaultedWithdrawRequest` /
`_claimDefaultedInstantWithdrawRequest` / `_claimFundedWithdrawRequest`
bodies is not in this slice: those read keccak nested maps / `apr0Users`
structs (G2; APR0-1 build 20) and hop ERC-20 `_safeTransfer` (G14);
INTEREST-1 hung job `6c91944e` on a full generated body. The witnesses
below exercise the paths that do NOT hop and do NOT keccak: the zero-amount
early returns of `_transferDefaultRecovery` / `_transferFundedClaim`, and
the overdraw revert of `_transferDefaultRecovery` (`subPanic` before the
ERC-20 hop).

No `sorry`, no `native_decide`, no project axiom (see `Source/Axioms.lean`).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Claim1

open _root_.Verity
open _root_.Contracts
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Spec
open ParetoCreditVault.Audit.Spec.ClaimArithmetic

#check @IdleCreditVault._transferDefaultRecovery
#check @IdleCreditVault._transferFundedClaim
#check @IdleCreditVault._claimDefaultedWithdrawRequest
#check @IdleCreditVault._claimPostDefaultWithdrawRequest
#check @IdleCreditVault._claimDefaultedInstantWithdrawRequest
#check @IdleCreditVault._claimFundedWithdrawRequest
#check IdleCreditVault.defaultRecoveryReserve
#check IdleCreditVault.defaultRecoveryPrice
#check IdleCreditVault.postDefaultRequests
#check IdleCreditVault.RECOVERY_FULL

abbrev defaultRecoveryReserveSlot : Nat := IdleCreditVault.defaultRecoveryReserve.slot
abbrev defaultRecoveryPriceSlot : Nat := IdleCreditVault.defaultRecoveryPrice.slot
abbrev defaultRecoveryEpochSlot : Nat := IdleCreditVault.defaultRecoveryEpoch.slot
abbrev defaultRecoveryFinalizedSlot : Nat := IdleCreditVault.defaultRecoveryFinalized.slot
abbrev postDefaultRequestsSlot : Nat := IdleCreditVault.postDefaultRequests.slot
abbrev pendingWithdrawsSlot : Nat := IdleCreditVault.pendingWithdraws.slot
abbrev withdrawsRequestsSlot : Nat := IdleCreditVault.withdrawsRequests.slot
abbrev instantWithdrawsRequestsSlot : Nat := IdleCreditVault.instantWithdrawsRequests.slot
abbrev underlyingTokenSlot : Nat := IdleCreditVault.underlyingToken.slot

theorem slots_of_claim_surface :
    defaultRecoveryReserveSlot = 222 ∧ defaultRecoveryPriceSlot = 223 ∧
    defaultRecoveryEpochSlot = 224 ∧ defaultRecoveryFinalizedSlot = 225 ∧
    postDefaultRequestsSlot = 227 ∧ pendingWithdrawsSlot = 211 ∧
    withdrawsRequestsSlot = 209 ∧ instantWithdrawsRequestsSlot = 210 ∧
    underlyingTokenSlot = 204 := by decide

theorem recovery_full_is_1e18 :
    IdleCreditVault.RECOVERY_FULL = (1000000000000000000 : Uint256) := by decide

/-! ### Named-assumption instantiations on the generated surface -/

theorem conservation_generated :
    RecoveryReserveConservation 150 50 100 200 :=
  ClaimArithmetic.conservation_w1

theorem conservation_exhausted_generated :
    RecoveryReserveConservation 150 0 150 0 :=
  ClaimArithmetic.conservation_exhausted

theorem single_use_generated :
    paymentsAtMostOnce [1, 0, 1] = true :=
  ClaimArithmetic.single_use_w1

theorem old_funded_preserves_reserve_generated :
    RecoveryReserveConservation 150 150 0 400 :=
  ClaimArithmetic.old_funded_preserves_reserve

theorem post_default_no_second_haircut_generated :
    postDefaultPayout 80 = 80 :=
  And.left ClaimArithmetic.post_default_no_second_haircut

/-! ### Kernel witness: zero recovery transfer is a no-op.

`_transferDefaultRecovery(_user, 0)` returns before any reserve write or
ERC-20 hop (source L913). The remaining reserve is unchanged. -/

def reserveState : ContractState :=
  ContractState.writeSlot Verity.defaultState defaultRecoveryReserveSlot 150

def zeroRecoveryCheck : Bool :=
  match (IdleCreditVault._transferDefaultRecovery (Links.paretoCtxAtStrategy reserveState)
      (1 : Address) 0).run reserveState with
  | ContractResult.success _ s' => (s'.readSlot defaultRecoveryReserveSlot) == (150 : Uint256)
  | ContractResult.revert _ _ => false

theorem transfer_zero_is_noop : zeroRecoveryCheck = true := by decide

/-! ### Kernel witness: zero funded transfer is a no-op.

`_transferFundedClaim(_user, 0)` returns before the reserve-protection
guard and the ERC-20 hop (source L898). The recovery reserve is unchanged,
so old-funded zero-payout clearing cannot spend it. -/

def zeroFundedCheck : Bool :=
  match (IdleCreditVault._transferFundedClaim (Links.paretoCtxAtStrategy reserveState)
      (1 : Address) 0).run reserveState with
  | ContractResult.success _ s' => (s'.readSlot defaultRecoveryReserveSlot) == (150 : Uint256)
  | ContractResult.revert _ _ => false

theorem funded_zero_is_noop : zeroFundedCheck = true := by decide

/-! ### Kernel witness: recovery overdraw reverts before the ERC-20 hop.

`_transferDefaultRecovery` does `defaultRecoveryReserve -= _amount` via
`subPanic` (source L915). When `_amount > reserve` this reverts and does
not reach `_safeTransfer`, so a claim cannot exhaust more than the
remaining reserve. -/

def overdrawCheck : Bool :=
  match (IdleCreditVault._transferDefaultRecovery (Links.paretoCtxAtStrategy reserveState)
      (1 : Address) 200).run reserveState with
  | ContractResult.success _ _ => false
  | ContractResult.revert _ _ => true

theorem recovery_overdraw_reverts : overdrawCheck = true := by decide

end ParetoCreditVault.Audit.Verity.Source.Claim1
