import ParetoCreditVault.Audit.Verity.Source.InvFinalizeAllowance

/-!
INV-1 track I-c, iteration 3, part (3): `StrategySelfAllowanceZero` frame,
primitive level. In the generated model the underlying ERC-20 allowance
table is written only by the token hops `_safeTransfer` (allowances kept)
and `_safeTransferFrom` (only the spent row `(src, caller)` decreases, and
a zero row admits no positive spend). Both CDO and strategy bodies use these
two primitives; `IdleCreditVault` has no `approve`. Hence every zero
allowance row, in particular `allowance[strategy][strategy]`, stays zero
across each primitive, from any executing contract distinct from the token.
Per-entry Hoare lifts over all public entries remain OPEN (see PR body).
-/

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps

/-- `_safeTransfer` (strategy or CDO body) keeps every underlying allowance row. -/
theorem selfAllowance_safeTransfer {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {token dst a : Address} {amount : Uint256} {v : Unit}
    (hne : s.thisAddress.toNat ≠ token.toNat)
    (hz : ClaimCore.uallow s token a a = 0)
    (h : IdleCreditVault._safeTransfer ctx token dst amount s = .success v t) :
    ClaimCore.uallow t token a a = 0 := by
  rw [safeTransfer_preserves_allowance hne h]; exact hz

/-- `_safeTransferFrom` (strategy or CDO body) never raises a zero allowance row. -/
theorem selfAllowance_safeTransferFrom {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {token src dst a : Address} {amount : Uint256} {v : Unit}
    (hne : s.thisAddress.toNat ≠ token.toNat)
    (hz : ClaimCore.uallow s token a a = 0)
    (h : IdleCreditVault._safeTransferFrom ctx token src dst amount s = .success v t) :
    ClaimCore.uallow t token a a = 0 :=
  safeTransferFrom_preserves_extreme_allowance hne (Or.inl rfl) hz h

/-- CDO-side wrappers are the same generated primitives. -/
theorem selfAllowance_cdo_safeTransfer {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {token dst a : Address} {amount : Uint256} {v : Unit}
    (hne : s.thisAddress.toNat ≠ token.toNat)
    (hz : ClaimCore.uallow s token a a = 0)
    (h : IdleCDOCreditVault._safeTransfer ctx token dst amount s = .success v t) :
    ClaimCore.uallow t token a a = 0 :=
  selfAllowance_safeTransfer (ctx := ctx) hne hz (by simpa only [IdleCDOCreditVault._safeTransfer,
    IdleCreditVault._safeTransfer] using h)

theorem selfAllowance_cdo_safeTransferFrom {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {token src dst a : Address} {amount : Uint256} {v : Unit}
    (hne : s.thisAddress.toNat ≠ token.toNat)
    (hz : ClaimCore.uallow s token a a = 0)
    (h : IdleCDOCreditVault._safeTransferFrom ctx token src dst amount s = .success v t) :
    ClaimCore.uallow t token a a = 0 :=
  selfAllowance_safeTransferFrom (ctx := ctx) hne hz (by simpa only [IdleCDOCreditVault._safeTransferFrom,
    IdleCreditVault._safeTransferFrom] using h)

/-- Non-vacuity: a real nonzero strategy payout (merged ClaimNonvacuity instant
claim path is not needed; a direct generated transfer suffices) is covered by
the deployment witness, whose self row is zero. -/
theorem selfAllowance_deployment_zero :
    StrategySelfAllowanceZero EpochStopWitness.finalizing := by
  unfold StrategySelfAllowanceZero; decide +kernel

end ParetoCreditVault.Audit.Verity.Source.Invariant
