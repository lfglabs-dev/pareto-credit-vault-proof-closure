import ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault
import ParetoCreditVault.Audit.Verity.Source.Links
import ParetoCreditVault.Audit.Spec.RecoveryArithmetic
import ParetoCreditVault.Audit.Spec.Predicates

/-!
RECOVERY-1 on the generated model (owner: `audit/guarantees.yaml`, RECOVERY-1;
brief `audit/briefs/guarantee-recovery-1.md`).

Owner statement (start fragment): one-time backed default finalization —
requires the CDO to be defaulted, cannot finalize twice, counts each eligible
basis once, establishes the shared reserve/multiplier `r = floor(R0 * 1e18 / T)`
with `T > 0`, and updates the active/BB NAVs with that single multiplier.

Independent predicates: `Spec.OneTimeDefaultFinalization`,
`Spec.RecoveryMultiplier`.
Independent-domain arithmetic: `Audit/Spec/RecoveryArithmetic.lean`.

The full success path of `finalizeDefaultRecovery` reads the CDO through the
unbound `IIdleCDOEpochVariant` views (`_defaultActiveInterestBasis`,
`_defaultBBBasis`, `_cdoDefaulted`; G23) and is not kernel-evaluated here
(the LOSS-1 `_stopEpoch` / `_lossActiveBasis` pattern). The generated-model
witnesses below exercise the paths that do NOT touch the CDO: the
double-finalization guard (`finalizeDefaultRecovery` reverts before any CDO
read once `defaultRecoveryFinalized ≠ 0`), the reserve one-time lock
(`reserveDefaultRecovery`), and the two pure basis readers
(`defaultPendingClaimBasis`, `_defaultPrefundedInstantReserve`) on their
no-instant branch.

No `sorry`, no `native_decide`, no project axiom (see `Source/Axioms.lean`).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Recovery1

open _root_.Verity
open _root_.Contracts
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Spec
open ParetoCreditVault.Audit.Spec.RecoveryArithmetic

#check @IdleCreditVault.finalizeDefaultRecovery
#check @IdleCreditVault.reserveDefaultRecovery
#check @IdleCreditVault.defaultPendingClaimBasis
#check @IdleCreditVault._defaultPrefundedInstantReserve
#check IdleCreditVault.defaultRecoveryReserve
#check IdleCreditVault.defaultRecoveryPrice
#check IdleCreditVault.defaultRecoveryFinalized
#check IdleCreditVault.defaultRecoveryInitialized
#check IdleCreditVault.RECOVERY_FULL

abbrev pendingWithdrawsSlot : Nat := IdleCreditVault.pendingWithdraws.slot
abbrev pendingInstantWithdrawsSlot : Nat := IdleCreditVault.pendingInstantWithdraws.slot
abbrev defaultRecoveryReserveSlot : Nat := IdleCreditVault.defaultRecoveryReserve.slot
abbrev defaultRecoveryPriceSlot : Nat := IdleCreditVault.defaultRecoveryPrice.slot
abbrev defaultRecoveryEpochSlot : Nat := IdleCreditVault.defaultRecoveryEpoch.slot
abbrev defaultRecoveryFinalizedSlot : Nat := IdleCreditVault.defaultRecoveryFinalized.slot
abbrev defaultRecoveryInitializedSlot : Nat := IdleCreditVault.defaultRecoveryInitialized.slot
abbrev idleCDOSlot : Nat := IdleCreditVault.idleCDO.slot
abbrev epochNumberSlot : Nat := IdleCreditVault.epochNumber.slot

theorem slots_of_recovery_surface :
    defaultRecoveryReserveSlot = 222 ∧ defaultRecoveryPriceSlot = 223 ∧
    defaultRecoveryEpochSlot = 224 ∧ defaultRecoveryFinalizedSlot = 225 ∧
    defaultRecoveryInitializedSlot = 231 ∧ pendingWithdrawsSlot = 211 ∧
    pendingInstantWithdrawsSlot = 212 ∧ idleCDOSlot = 205 ∧
    epochNumberSlot = 216 := by decide

theorem recovery_full_is_1e18 :
    IdleCreditVault.RECOVERY_FULL = (1000000000000000000 : Uint256) := by decide

/-! ### Named-assumption / multiplier instantiations on the generated surface -/

theorem one_time_finalization_generated :
    OneTimeDefaultFinalization true false true 270 300 900000000000000000 :=
  RecoveryArithmetic.one_time_finalization_w1

theorem recovery_multiplier_generated :
    RecoveryMultiplier 270 300 = some 900000000000000000 :=
  RecoveryArithmetic.multiplier_defined_w1

theorem recovery_multiplier_undefined_generated :
    RecoveryMultiplier 5 0 = none :=
  RecoveryArithmetic.multiplier_undefined_zero

/-! ### Kernel witness: cannot finalize twice.

With `defaultRecoveryInitialized = 1` (so `_ensureDefaultRecoveryInitialized`
returns without reading the CDO) and `defaultRecoveryFinalized = 1`, the
caller being the CDO, `finalizeDefaultRecovery` reverts at the
`finalized ≠ 0` guard (source L666-669) BEFORE any CDO view is read. -/

def cdoAddr : Address := (5 : Address)

def finalizeTwiceState : ContractState :=
  let s1 := ContractState.writeAddrSlot Verity.defaultState idleCDOSlot cdoAddr
  let s2 := ContractState.writeSlot s1 defaultRecoveryInitializedSlot 1
  let s3 := ContractState.writeSlot s2 defaultRecoveryFinalizedSlot 1
  { s3 with sender := cdoAddr }

def finalizeTwiceCheck : Bool :=
  match IdleCreditVault.finalizeDefaultRecovery (Links.paretoCtxAtStrategy finalizeTwiceState) 0 (0 : Address)
      finalizeTwiceState with
  | .success _ _ => false
  | .revert _ _ => true

theorem finalize_twice_reverts : finalizeTwiceCheck = true := by decide

/-! ### Kernel witness: the recovery reserve is locked once finalized.

`reserveDefaultRecovery` accumulates the shared reserve while
`defaultRecoveryFinalized = 0` and reverts once it is set (source L629-633),
so no eligible contribution can be added after the one-time finalization. -/

def reserveOpenState : ContractState :=
  let s1 := ContractState.writeAddrSlot Verity.defaultState idleCDOSlot cdoAddr
  let s2 := ContractState.writeSlot s1 defaultRecoveryFinalizedSlot 0
  let s3 := ContractState.writeSlot s2 defaultRecoveryReserveSlot 100
  { s3 with sender := cdoAddr }

def reserveAddCheck : Bool :=
  match (IdleCreditVault.reserveDefaultRecovery 50).run reserveOpenState with
  | .success _ s' => (s'.readSlot defaultRecoveryReserveSlot) == (150 : Uint256)
  | .revert _ _ => false

theorem reserve_accumulates : reserveAddCheck = true := by decide

def reserveClosedState : ContractState :=
  ContractState.writeSlot reserveOpenState defaultRecoveryFinalizedSlot 1

def reserveLockedCheck : Bool :=
  match (IdleCreditVault.reserveDefaultRecovery 50).run reserveClosedState with
  | .success _ _ => false
  | .revert _ _ => true

theorem reserve_locked_after_finalize : reserveLockedCheck = true := by decide

/-! ### Kernel witness: pure basis readers on the no-instant branch.

`defaultPendingClaimBasis` returns `pendingWithdraws` when
`pendingInstantWithdraws = 0` (no instant claims to add; source L644-649), and
`_defaultPrefundedInstantReserve` returns 0 in the same case (source L716-723).
Neither reads the CDO. -/

def basisState : ContractState :=
  let s1 := ContractState.writeSlot Verity.defaultState pendingWithdrawsSlot 500
  ContractState.writeSlot s1 pendingInstantWithdrawsSlot 0

def basisCheck : Bool :=
  match IdleCreditVault.defaultPendingClaimBasis basisState with
  | .success b _ => b == (500 : Uint256)
  | .revert _ _ => false

theorem pending_basis_no_instant : basisCheck = true := by decide

def prefundState : ContractState :=
  ContractState.writeSlot Verity.defaultState pendingInstantWithdrawsSlot 0

def prefundCheck : Bool :=
  match IdleCreditVault._defaultPrefundedInstantReserve prefundState with
  | .success r _ => r == (0 : Uint256)
  | .revert _ _ => false

theorem prefunded_reserve_no_instant : prefundCheck = true := by decide

end ParetoCreditVault.Audit.Verity.Source.Recovery1
