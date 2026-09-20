import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant
import Verity.Core.Model.ModeledCall

/-!
Gate-1 parity (epoch half): the infrastructure lemmas of the former
hand-written `Audit/Verity/Gate1.lean` (deleted; statements recorded in
`audit/briefs/closure-gate1-parity.md`) that mention `IdleCDOEpochVariant` (Gate-1 numbers
12, 14, 15, 16), restated against the `verity_contract`-generated definitions
under `Audit/Verity/Source/Cdo/`. The strategy-only lemmas live in
`Gate1Parity.lean`.

The hand-written Gate-1 model spelled the `try this.sendFundsToBorrower(x)`
block as a separate `trySendFundsToBorrower` combinator over `enter`/`commit`.
The generated model keeps the block inline in `startEpoch` and lowers it to
`Contract.tryWith (Contract.selfCall (sendFundsToBorrower ctx x)) onSuccess
onFailure` (Verity `docs/PARETO_MODEL_SUPPORT.md`, Feature 3). The lemmas below
therefore quantify over the continuations and pin the attempt to the generated
`sendFundsToBorrower` hop, and lemma 16 instantiates the failure continuation
with the catch body exactly as written in the source
(`_transferUnderlyings`, `reserveDefaultRecovery`, `_handleBorrowerDefault`).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Gate1ParityEpoch

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- The entry frame of a CALL-shaped self-call: `sender := this`, no value,
empty returndata (Verity `Contract.selfCall`). -/
abbrev selfEntry (s : ContractState) : ContractState :=
  { s with sender := s.thisAddress, msgValue := 0, returndata := [] }

/-- Lemma 12: a failing `finalizeDefault` (CDO skim, strategy recovery
finalization, or the late transfer) leaves no trace under `Contract.run`. -/
theorem finalizeDefault_failure_rolls_back
    (ctx : Contracts.ExecutableCallContext) (s attempted : ContractState)
    (recoveredAmount : Uint256) (recoverySource : Address) (reason : String)
    (h : IdleCDOEpochVariant.finalizeDefault ctx recoveredAmount recoverySource s =
      ContractResult.revert reason attempted) :
    (IdleCDOEpochVariant.finalizeDefault ctx recoveredAmount recoverySource).run s =
      ContractResult.revert reason s := by
  simp only [Contract.run, h]

/-- Lemma 14: when the `sendFundsToBorrower` self-call reverts, the catch
continuation starts from the pre-call snapshot `s`. -/
theorem caught_self_call_starts_at_pre_call_snapshot
    (ctx : Contracts.ExecutableCallContext) (s attempted : ContractState)
    (amount : Uint256) (reason : String)
    (onSuccess : Unit → Contract Unit) (onFailure : String → Contract Unit)
    (h : IdleCDOEpochVariant.sendFundsToBorrower ctx amount (selfEntry s) =
      ContractResult.revert reason attempted) :
    Contract.tryWith (Contract.selfCall (IdleCDOEpochVariant.sendFundsToBorrower ctx amount)) onSuccess onFailure s =
      onFailure reason s := by
  have hrun : (Contract.selfCall (IdleCDOEpochVariant.sendFundsToBorrower ctx amount)).run s =
      ContractResult.revert reason s := by
    have hsc := _root_.Verity.MultiContract.selfCall_failure (IdleCDOEpochVariant.sendFundsToBorrower ctx amount) s reason attempted h
    simp [Contract.run, hsc]
  exact caught_failure_starts_at_snapshot _ onSuccess onFailure s reason hrun

/-- Lemma 15: a revert inside the try success body is not caught; under
`Contract.run` the whole transaction rolls back to `s`. -/
theorem sendFunds_success_body_failure_is_not_caught
    (ctx : Contracts.ExecutableCallContext) (s after attempted : ContractState)
    (amount : Uint256) (reason : String)
    (onSuccess : Unit → Contract Unit) (onFailure : String → Contract Unit)
    (hc : (Contract.selfCall (IdleCDOEpochVariant.sendFundsToBorrower ctx amount)).run s =
      ContractResult.success () after)
    (hf : onSuccess () after = ContractResult.revert reason attempted) :
    (Contract.tryWith (Contract.selfCall (IdleCDOEpochVariant.sendFundsToBorrower ctx amount)) onSuccess onFailure).run s =
      ContractResult.revert reason s := by
  have htry := success_body_failure_not_caught _ onSuccess onFailure s after attempted () reason hc hf
  simp only [Contract.run, htry]

end ParetoCreditVault.Audit.Verity.Source.Gate1ParityEpoch
