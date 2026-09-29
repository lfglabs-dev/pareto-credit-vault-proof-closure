# M7: RECOVERY-1 full finalization path

Track: Recovery. Branch `m7/recovery`. Module `Source/Recovery1Full.lean`.
Depends on M3c.

## Deliverable
For the generated `finalizeDefaultRecovery` success path: requires
default; cannot finalize twice (already witnessed; lift to all states);
each eligible contribution counted once (active gross backing, applicable
interest `_defaultActiveInterestBasis`, current normal/APR0 receipts,
applicable instant receipts incl. `instantWithdrawClaimsByEpoch` on the
`mapChain` channel, already reserved funds, partially funded instant
claims); old funded claims excluded; one common multiplier
`r = floor(R0*1e18/T)` applied to active NAV, BB NAV (`_defaultBBBasis` with
`trancheAPRSplitRatio`) and prices. Instantiate
`Spec.OneTimeDefaultFinalization` / `Spec.RecoveryMultiplier` on the generated
step. Update RECOVERY-1 in `guarantees.yaml` and the brief.
