# M4-5 steering (controller review of PR #22 at bce1bac, 2026-10-01)

None of the obstructions (a)-(e) is a genuine protocol finding; none is out of
client scope. Four are over-strong invariant clauses; (d) exposes a missing
cash-backing clause. Slots: 218 = apr0TotalPrincipal, 219[u] = per-user APR0
principal + epoch stamp.

| | witness | verdict | fix |
|---|---|---|---|
| (a) | ClaimPhaseCE (c595779): epochEndDate=0, defaulted=0, total 200, user 200 stamped current epoch; normal claim deletes user APR0 data, total stays 200 | unreachable: close-pool stop runs prepareStopEpochWithApr0 (zeroes total, strategy L540) then deposit bumps epochNumber (L610); finalizeDefault (L223) sets defaulted; once closed L259/L285 skip APR0 branch | clause (iii) |
| (b) | StopPhaseCE (13ab81d): public stopEpoch with borrower default; prepare zeroes total, catch at L503 skips deposit, user principal stays open | reachable but expected by source (L826 saturating clear before default finalization); after default startEpoch/stopEpoch/new requests blocked | clause (ii) |
| (c) | FutureAprRequestCE (41af17d): stamp 1 > epochNumber 0 | unreachable: stamps set only to current epochNumber or 0 (L564/L572/L830/delete); epochNumber only +1 at L610 | clause (i) |
| (d) | FinalizeReserveCE (23c4749): defaulted, instant bucket 200, pendingInstantWithdraws 1, strategy holds 0; finalizeDefault records reserve 199 unbacked | unreachable: bucket - pending is exactly what collectInstantWithdrawFunds moved in (L401-402, CDO L281); while pending != 0 instant claims are blocked. IN SCOPE: `_defaultPrefundedInstantReserve` is base IdleCreditVault logic used by AA-only vaults, NOT the excluded prefunded-vault variant | clause (iv) |
| (e) | FutureCdoRequestCE (467aad3): (c) lifted to CDO requestWithdraw under A-CDO-SELF-1 | as (c) | clause (i) |

AprPrepareCE, EpochAdvanceCE, SendReserveCE, ReserveDefaultCE are mid-CDO-call
states: reclassify as internal-call-boundary facts, not refutations. InvD is
claimed only at public CDO entries and at strategy entries called directly by
the CDO.

## Clauses to add to Inv' (each proved inductive and established in Deployment.lean)
(i) stamp range: forall u, stamp(u) <= epochNumber, and principal(u) = 0 -> stamp(u) = 0.
(ii) phase-split APR0 accounting: defaulted = 0 -> total = sum open; defaulted != 0 -> total <= sum open.
(iii) closed pool: epochEndDate = 0 and defaulted = 0 -> total = 0 and sum open = 0.
(iv) collected instant reserve backing: pending != 0 -> pending <= bucket[epochNumber] and
     reserve + (bucket[epochNumber] - pending) (+ funded-unclaimed if needed for induction) <= strategy underlying.
     If the full ledger is too large: named premise for finalizeDefault only, linked to the
     RECOVERY-1/LOSS-1 ledger obligation. Rename "prefunded" -> "collected instant reserve".

## Coverage still needed
- Re-prove under new Inv': strategy+CDO requestWithdraw, strategy+CDO claimWithdrawRequest,
  stopEpoch/stopEpochWithDuration (all branches, merged composition summaries), finalizeDefault.
  Replace (a)-(e) with `excluded by clause X` lemmas (not InvD before).
- MISSING today: CDO depositAA/BB, epoch deposits AA/BB, depositDuringEpoch (all clauses except
  the price checkpoint, cite CE-4), non-default stop branches.
- Add a stop witness with nonzero AA/BB tranche supplies.

## Housekeeping
- Merge origin/main (contains PR #21): conflict only in AxiomsTrack/Inv.lean (take both);
  fix Deployment.lean flat Inv' constructors (~L343 run_initialInv'_given_strategy, ~L1060
  Witness.after_inv') as `<<...7 fields...>, Invariant.cdoNoReceipts_of_zero hr>` and establish
  the new clauses (zero receipts, epochNumber = 0, reserve 0).
- Move M4 text out of PRICE-1 `open` into a dedicated guarantee/brief entry (INV-1 / guarantee-inv.md).
- Do not send source questions answerable from source to the client.
- Keep only the latest build receipt; head 467aad3 has no receipt; record a full build on the final head.
- Scratch probes of the previous worker: branch salvage/wip-m4-4-f239269d (d2026f2).
