# INV-1: deployment and inductive invariant

Status: OPEN. The binding review is [M4-5 steering](../missions/M4-5-steering.md).
The current Lean candidate has deployment establishment and partial preservation;
its unconditional APR0 equality must be replaced before claiming induction.
PRICE-1/A-P1 episode discharge remains open, with CE-4 retained.

The required domain includes epoch stamps bounded by the strategy epoch (zero
principal has zero stamp), phase-split APR0 accounting (equality before default,
upper bound after default), and zero aggregate and open principal when the pool
is closed without default. Collected instant reserve backing is base
IdleCreditVault logic and remains in scope for AA-only vaults. The source helper
`_defaultPrefundedInstantReserve` is its literal identifier; the reserve is
collected instant reserve, independent of the excluded prefunded-vault variant.
A named finalization premise is permitted if the full cash ledger cannot yet be
proved, with its obligation linked to RECOVERY-1/LOSS-1.

The old witnesses are not source findings:

| Witness | Controller classification | Required treatment |
| --- | --- | --- |
| ClaimPhaseCE | Unreachable closed pool with current principal | Exclude by closed-pool clause |
| StopPhaseCE | Expected borrower-default behavior | Use post-default APR0 inequality |
| FutureAprRequestCE, FutureCdoRequestCE | Future stamps are unreachable | Exclude by stamp-range clause |
| FinalizeReserveCE | Missing collected instant cash backing | Exclude by backing clause or named finalize premise |
| AprPrepareCE, EpochAdvanceCE, SendReserveCE, ReserveDefaultCE | Internal CDO call boundaries | Retain only as internal-boundary facts |

Fresh generated deployment is established by `Deployment.run_initialInvD` and
`Deployment.run_fresh_distinct` for the current candidate. Main's deployment
proof has been merged, and both nested Inv' constructors have been repaired
using `Invariant.cdoNoReceipts_of_zero`. Verification of the merged baseline is
running in the fresh Spark clone `~/work/m4-5-sol`.

Remaining work is the four-clause domain repair and establishment, preservation
for strategy/CDO request and normal claims, every stop branch and duration
composition, finalization, CDO depositAA/BB, epoch depositAA/BB and
`depositDuringEpoch` except its price checkpoint. Every public-entry theorem
needs a nontrivial kernel success witness; at least one stop must have nonzero
AA and BB supplies. Existing preservation theorems and witnesses require
revalidation on the repaired domain. No source-answerable client question is
needed for these obligations.

The final head requires a full Spark build, foundational-only axiom audit and
one final M4 receipt. PR #22 must report PROVED / EXCLUDED / MISSING coverage
and remain unmerged.
