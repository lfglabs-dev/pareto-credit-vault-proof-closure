# M9: CLAIM-1

Track: Claim. Branch `m9/claim`. Module `Source/Claim1Full.lean`. Depends on
M3c and M4.

## Deliverable
1. Reserve conservation over an ARBITRARY finite sequence of claims (any
   participants, any order), with ghost sums tied to the real
   `withdrawsRequests`, `postDefaultRequests`,
   `instantWithdrawsRequestsByEpoch` mappings; each receipt paid at most
   once; nobody's payment consumes another's entitlement or backing.
2. `strategyUnderlyingBalance >= remainingReserve` preserved by every entry
   point (uses M4's `Inv`).
3. Liveness under explicit token assumptions (named in
   `assumptions.yaml`): from settlement/finalization, every eligible included
   entitlement has a successful claim call.
4. Mixed old/current claims in one `claimWithdrawRequest` call and the
   `defaultInstantWithdrawsFinalized` gate on the instant dispatcher.
Instantiate `Spec.RecoveryReserveConservation` / `Spec.SingleUseClaims`.
Update CLAIM-1 in `guarantees.yaml` and the brief.
