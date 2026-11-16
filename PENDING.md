# Integration proof status

The former write-off obligation is replaced in source by the proof of
`Interest1Stop.writeOffDeposit_interest` ported from candidate
`aa3eb032f68be63abf85836ff1777749ee77133c`. Its explicit assumption and
downstream parameters have been removed. This source change is awaiting
compilation and same-commit axiom verification; it is not a gate-pass claim.

## Stated premise: fee floor

`WriteoffMath` remains the operator-approved premise
`pendingWithdrawFees ≤ expectedEpochInterest`. The reconciliation conclusion
requires that floor; the post-state formula in `writeOffDeposit_interest`
covers successful calls without that floor as well. When the initial expected
interest is below the fees, the contract raises it to the fee floor.

The transaction-boundary invariants do not derive this premise. In particular,
the trace's generic preservation step tracks expected interest without
tracking pending fees or withdrawal permissions. No reachability theorem is
asserted here. The stated-premise decision and approved model-definition and
statement changes remain documented in `SPEC-CHANGES.md`.

## Outstanding validation

- Compile the integrated proof and all affected dependents.
- Three resource limits are retained as listed deviations: cash `9,600,000`; `finalizeDefault_fees` and `finalizeDefault_unclaimedFees` each `4,000,000`. Pending hypotheses: none.
- Obtain the trusted integration commit with both candidate ancestries.
- After steward verification/push, run statement comparison against
  `6599011a703a7d489d230105bb1ec8596a9cd43b`, integration, full build, restricted
  axiom inventory, and the controller-confirmed fixed-target Foundry gate.
