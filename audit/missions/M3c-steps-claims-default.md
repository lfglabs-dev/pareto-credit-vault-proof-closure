# M3c: Step summaries for claims and default

Track: Steps. Branch `m3c/steps-claims`. New module
`ParetoCreditVault/Audit/Verity/Source/Steps/Claims.lean`. Start from the
salvaged `Source/ClaimCore.lean` on branch `salvage/be655506-claimcore`
(ERC-20 transfer specs, token-hop specs, hop algebra) after checking it
builds at the current pin.

## Deliverable
Success characterisation + frame (same shape as M3a) for:
`claimWithdrawRequest` (EpochVariant L967, strategy L301) and each branch
(`_claimFundedWithdrawRequest` L319, `_claimPostDefaultWithdrawRequest`
L760, `_claimDefaultedWithdrawRequest` L772,
`_claimLossAdjustedWithdrawRequest` L789, `_clearWithdrawClaimForEpoch`
L811), `claimInstantWithdrawRequest` (EpochVariant L975, strategy L380,
`_claimDefaultedInstantWithdrawRequest` L842), `finalizeDefault`
(EpochVariant L194), `reserveDefaultRecovery` (strategy L629),
`finalizeDefaultRecovery` (strategy L661 with `_defaultActiveInterestBasis`
L728, `_defaultBBBasis` L744, `_defaultPrefundedInstantReserve` L716,
`defaultPendingClaimBasis` L644). Explicit post-values of receipts,
reserve, recovery price, finalized flags, token balances moved.
