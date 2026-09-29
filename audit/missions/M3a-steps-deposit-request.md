# M3a: Step summaries for deposits and withdraw requests

Track: Steps. Branch `m3a/steps-deposit`. New module
`ParetoCreditVault/Audit/Verity/Source/Steps/Deposit.lean` (and siblings under
`Source/Steps/` if needed). Reuse `Common/Exec.lean`, `StepsCdo.lean`,
`StepsStrategy.lean`, `StepsLinks.lean`, `Fidelity.lean`; salvage draft
`Source/PriceCore.lean` on branch `salvage/be655506-price` (unbuilt).

## Deliverable
For each generated entry point `depositAA`, `depositBB` (CreditVault L99,
L107 -> `_deposit` L191), `depositDuringEpoch` (EpochVariant L656),
`requestWithdraw` (EpochVariant L739 and strategy L243),
`requestInstantWithdraw` (strategy L356): a success-characterisation theorem
for every pre-state satisfying the deployment wiring (`StepsCdo.cdoFrm`
invariant) and every call context refining `Links.paretoCtx`:
`fn.run s = success v s'` implies explicit post-values of every accounting
slot/channel any guarantee reads (lastNAVAA/BB, priceAA/BB, tranche supplies,
pendingWithdraws, pendingInstantWithdraws, withdraw-request mappings,
expectedEpochInterest, the signed adjustment, pendingWithdrawFees, strategy
balances) as functions of the pre-state and arguments, plus a frame lemma
(everything else unchanged). Reverts roll back (no summary needed).
State them so M4 can prove invariant preservation from them alone.
Name convention: `Steps.<fn>_success`, `Steps.<fn>_frame`.
