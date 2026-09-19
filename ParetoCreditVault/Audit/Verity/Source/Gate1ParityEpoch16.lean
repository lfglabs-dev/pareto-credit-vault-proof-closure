import ParetoCreditVault.Audit.Verity.Source.Gate1ParityEpoch

/-!
Gate-1 parity, lemma 16, against the generated `IdleCDOEpochVariant`.

The hand-written model factored the `try this.sendFundsToBorrower(x) {..}
catch {..}` block of `startEpoch` into a `trySendFundsToBorrower` combinator
and proved that a failed hop starts the catch body from the outer snapshot.
The generated model keeps the block inline; its executable lowering
(Verity `Verity/Macro/Translate.lean`, `rewriteForEachExecutableDoElem`) is

  `Contract.tryWith (Contract.selfCall (sendFundsToBorrower(_toBorrower)))
     (fun _ => do <then-block>) (fun _ => do <catch-block>)`

with the then/catch blocks exactly as written in the source
(`_startEpochProgrammableBorrower _pendingWithdraws` and
`_transferUnderlyings _strategy _toBorrower; _strategyReserveDefaultRecovery
_strategy _toBorrower; _handleBorrowerDefault _toBorrower`), every helper
taking the executable call context `ctx`. Lemma 16 below is that lowering with
the source continuations spelled out, so the statement pins the catch body
rather than an abstract continuation.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Gate1ParityEpoch

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- Lemma 16: when the `sendFundsToBorrower` hop reverts, `startEpoch`'s
catch body (transfer the underlyings to the strategy, reserve the default
recovery, mark the default) runs from the pre-call snapshot `s`. -/
theorem trySendFundsToBorrower_failed_call_keeps_outer_snapshot_as_catch_start
    (ctx : Contracts.ExecutableCallContext) (s attempted : ContractState)
    (amount pendingWithdraws : Uint256) (strat : Address) (reason : String)
    (h : IdleCDOEpochVariant.sendFundsToBorrower ctx amount (selfEntry s) =
      ContractResult.revert reason attempted) :
    Contract.tryWith (Contract.selfCall (IdleCDOEpochVariant.sendFundsToBorrower ctx amount))
      (fun _ => do
        IdleCDOEpochVariant._startEpochProgrammableBorrower ctx pendingWithdraws)
      (fun _ => do
        IdleCDOEpochVariant._transferUnderlyings ctx strat amount
        IdleCDOEpochVariant._strategyReserveDefaultRecovery ctx strat amount
        IdleCDOEpochVariant._handleBorrowerDefault ctx amount) s =
    (do
      IdleCDOEpochVariant._transferUnderlyings ctx strat amount
      IdleCDOEpochVariant._strategyReserveDefaultRecovery ctx strat amount
      IdleCDOEpochVariant._handleBorrowerDefault ctx amount) s :=
  caught_self_call_starts_at_pre_call_snapshot ctx s attempted amount reason _ _ h

end ParetoCreditVault.Audit.Verity.Source.Gate1ParityEpoch
