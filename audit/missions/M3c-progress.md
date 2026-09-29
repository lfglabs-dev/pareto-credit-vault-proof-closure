# M3c progress

Branch `m3c/steps-claims` at the fast-forward of `salvage/wip-m3c-2c7e677c`
(`e1c3348`). The salvage tail of `finalizeDefaultRecovery_success` ended in
`trace_state` and did not compile; it is dropped. Everything above it in
`Source/Steps/Claims.lean` is kept.

| entry point (generated) | already proved | missing |
|---|---|---|
| `claimWithdrawRequest` (strategy L746, dispatcher) | — | success + frame: returned amount is the sum of the branch amounts actually taken, receipts/reserve/flags per branch |
| `_claimFundedWithdrawRequest` (L521) | `_claimFundedWithdrawRequest_success`, `_claimFundedWithdrawRequest_frame`, `_claimFundedWithdrawRequest_balances` | done (payout, receipts, burn, token movement, reserve/flag frame) |
| `_claimPostDefaultWithdrawRequest` (L472) | — | success + frame: post-default receipt cleared, burn, recovery-token transfer, returned amount |
| `_claimDefaultedWithdrawRequest` (L484) | — | success + frame: claim cleared at `defaultRecoveryEpoch`, pending basis reduced, burn, price-scaled recovery payout |
| `_claimLossAdjustedWithdrawRequest` (L502) | — | success + frame: loss-epoch claim cleared, burn, price-scaled funded payout |
| `_clearWithdrawClaimForEpoch` (L434) | — | success + frame: exact post-values of per-epoch requests, aggregate, APR0 principal/epoch, `apr0TotalPrincipal`, `lastWithdrawRequest`; returned basis and burn |
| `claimInstantWithdrawRequest` (L790) | — | success + frame: instant request burned and funded, plus the defaulted-instant branch when both flags are set |
| `_claimDefaultedInstantWithdrawRequest` (L553) | — | success + frame: per-epoch instant request, aggregate, pending instant, epoch claims, burn, price-scaled recovery payout |
| `finalizeDefault` (CDO L651) | `finalizeDefault_success`, `finalizeDefault_frame` | post-values of the CDO words the frame keeps; confirm against the generated body |
| `reserveDefaultRecovery` (L990) | `reserveDefaultRecovery_success`, `reserveDefaultRecovery_frame` | done (reserve word) |
| `finalizeDefaultRecovery` (L1002) | helpers: `_ensureDefaultRecoveryInitialized_success/frame`, `strategyMint_success`, `_defaultActiveInterestBasis_success/frame`, `_defaultBBBasis_success/frame`, `_defaultPrefundedInstantReserve_success/frame`, `defaultPendingClaimBasis_success/frame`, `finalizeDefaultRecovery_wiring_frame` | the composing theorem: recovery price, reserve, finalized flags, share adjustment, BB NAV, underlying collection |
| `_defaultPrefundedInstantReserve` (L581) | `_defaultPrefundedInstantReserve_success/frame` | done |
| `defaultPendingClaimBasis` (L634) | `defaultPendingClaimBasis_success/frame` | done |
| `_defaultActiveInterestBasis` (L596) | `_defaultActiveInterestBasis_success/frame` | done |
| `_defaultBBBasis` (L611) | `_defaultBBBasis_success/frame` | done |

Working order: `_clearWithdrawClaimForEpoch`, then the three claim branches,
then the two dispatchers, then `finalizeDefaultRecovery`.
