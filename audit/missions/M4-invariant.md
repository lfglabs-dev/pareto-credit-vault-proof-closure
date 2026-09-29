# M4: Deployment invariant and A-P1 preservation

Track: Inv. Branch `m4/invariant`. Module `Source/Invariant.lean`.
Depends on M3a/M3b/M3c being merged (use their step summaries only).

## Deliverable
1. `Inv s`: deployment wiring (tranche/strategy/token addresses, minter =
   CDO, strategy.idleCDO = CDO), A-P3 (fee <= FULL_ALLOC), A-P1 for AA and BB
   over the real tranche supply (`Fidelity.trancheSupply_reads_tranche_totalSupply`),
   and accounting identities (`pendingWithdraws` = sum of open receipts,
   `pendingInstantWithdraws` likewise, reserve <= strategy balance).
2. `Inv` holds after `initialize` (+ first deposit).
3. Preservation by every public entry point EXCEPT `depositDuringEpoch`
   for A-P1: CE-4 shows it breaks A-P1; prove the exact negative statement
   (`depositDuringEpoch_can_break_AP1`, kernel witness) and preservation of
   the other conjuncts by it.
4. Consequence: PRICE-1 revised holds over any episode with no
   `depositDuringEpoch` (compose with `Price1Proof.price1_revised_under_assumptions`),
   discharging A-P1 and A-P3 as hypotheses. Update `audit/assumptions.yaml`
   (A-P1 becomes a theorem on that class of episodes) and PRICE-1 in
   `guarantees.yaml`.
