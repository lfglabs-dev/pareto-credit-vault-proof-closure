# LOSS-1: registered-loss stop on the generated model

Status: **OPEN**, with universal allocation, complete-stop receipt transport,
post-burn repricing and the signed negative-gain waterfall proved on the
merged summary domain. The open-ledger establishment obligation remains
blocked; no reachable protocol counterexample is asserted.

Source: Idle-Labs/idle-tranches `54502d1`, generated model under
`ParetoCreditVault/Audit/Verity/Source/`, Verity
`600014d5be3ece57be639d8ec617b9c4736d02cd`, Lean 4.31.0.
Proof module: `Source/Loss1Full.lean`. Every theorem is audited in
`Source/AxiomsTrack/Loss.lean`; only propext, Classical.choice and Quot.sound
are permitted. Neither the generated bodies nor `Audit/Spec/Predicates.lean`
are changed.

## Owner statement and independent predicate

> Successful registered-loss stop: pending+active loss=L. Pending allocation
> floor(L*Q/(A+Q)) for actual eligible active A and pending Q; remainder
> active, BB first. Old funded receipts not charged again. Establish actual
> computed bases/updates, not free helper inputs. Preserve zero-basis,
> rejected-loss and zero-price cases.

`Spec.ExplicitLossAllocation L Q A pendingLoss activeLoss` is the conjunction
`A+Q>0`, `pendingLoss=L*Q/(A+Q)`, and `pendingLoss+activeLoss=L`, all in Nat.
The successful zero-loss preview is separate: it returns `(Q,0)` even when
the total basis is zero, outside that predicate's positive-basis domain.

## Exact proof domain

The composed stops are the actual generated
`IdleCDOEpochVariant._stopEpoch ctx apr 0 loss`, using the merged M3b step
summaries and final-state value corollaries. The hypotheses are refinement
with the faithful Pareto link responder, StopInv (including excluded
programmable-borrower mode), existing strategy/underlying/tranche wiring,
strategy APR0 total-principal slot 218 zero, and the cash or minted selector.
Full poststate/receipt results also use the existing universal journal
borrower-pull-readiness hypothesis. Allocation needs no pull-readiness
hypothesis. Nonzero allocation requires `loss != 0`; post-burn repricing
and waterfall composition select a nonzero actual active remainder.

The argument zero is the interest override; expectedEpochInterest may be
nonzero. The composed results cover both representations of that interest.
Nonzero APR0 principal and nonzero interest override remain open because
those registered-loss compositions are not summarized in the merged inputs.
No new deployment, ledger, arithmetic-bound or reachability assumption is
introduced.

## Clause table

All names in this table are in `Loss1Full` unless otherwise qualified.

| Clause | Evidence | Status and exact limit |
|---|---|---|
| Actual eligible active A | `activeBasis`, generated `Steps.lossActiveBasis_value`, cash/minted `bases` witnesses | Actual `_lossActiveBasis` at the real preparation/accrual prefix, not a free helper input |
| Actual pending Q | `pendingBasis_entry` | Q is entry strategy pendingWithdraws slot 211; it is not pendingInstantWithdraws slot 212 |
| Pending floor | `preview_explicitAllocation`, `cash_explicitAllocation`, `minted_explicitAllocation` | Universal Nat floor at the actual successful generated step on the stated domain |
| Pending + active = L | Same independent-predicate theorems | Universal; pending allocation is Q minus returned funding, active allocation is the returned remainder |
| Active burn and final repricing | `cash_repricing`, `mint_repricing` | Exact final AA/BB NAV and price equations after burning the computed nonzero active remainder |
| BB first | `accounting_bbFirst`, `cash_waterfall`, `mint_waterfall` | PARTIAL: `accounting_bbFirst` is a state-independent identity gated by `NegativeWaterfallEnabled`; signed BB cap and AA remainder compose with final NAVs for the actual mixed negative-gain branch, but `cash_waterfall`/`mint_waterfall` do not yet link the burned active remainder to the gain BB absorbs (clause kept OPEN); positive-gain, empty-supply and single-tranche cases retain their own summary branches |
| Receipt words survive the entire stop | `cash_receipts`, `mint_receipts` | Every real strategy mapChain word is unchanged, including normal 226 and instant 228; no injectivity axiom |
| Full-address-domain ghost sums | `cash_fullDomain_sums`, `mint_fullDomain_sums`, `entryReceiptSum_channel` | Both sums over Fin (2^160) survive complete stops at every epoch and observe the real mapping channel |
| Q equals the open receipt sum | `Witness.entryLedger_mismatch`, `entryToken_inconsistent` | **BLOCKED**: malformed raw witness is excluded by A-DEPLOY-1's underlying-token component; ledger establishment/preservation on permitted reachable states is unproved |
| Old funded receipts not charged again | Full mapChain preservation; `collect_oldPrice` | Receipt words are preserved end-to-end and other epochs' prices at collection; full-stop old-price preservation and open/funded classification remain open |
| Normal versus instant pending | `pendingBasis_entry`; distinct complete-domain sums | Normal Q is identified; instant receipt words are independently preserved. Open-bucket accounting is not inferred from that distinction |
| APR0 open principal | Explicit zero-total-principal composition premise | Nonzero principal, lazy user settlement and loss+APR0 remain open |
| Zero basis, nonzero loss | `preview_zeroBasis_rejected`, `Witness.zeroBasisHypotheses`, `zeroBasis_rejected` | Universal generated preview rejection with all guard premises simultaneously inhabited |
| Excessive loss | `preview_lossBound`, `preview_excessLoss_rejected`, `Witness.excessBasisHypotheses`, `excessBasis_rejected` | With Q=0 successful preview requires L<=A; with Q!=0 requires L<A+Q. Rejected selector has complete kernel non-vacuity |
| Zero price | `collect_partial_nonzero`, `collect_zeroPrice_rejected`, `Witness.collection_zeroPrice_case` | Successful partial collection has nonzero scaled price; zero-price partial collection has no successful poststate |
| Zero registered loss | `Loss1.preview_zero_loss_keeps_pending`; merged no-loss preview summary | Returns Q unchanged and active loss zero |
| Full-stop guard propagation | Preview/collection rejection results above | Explicit zero-basis/excess-loss/zero-price complete-stop rejection corollaries remain open |
| Loss with override | No composed result | OPEN |

The checked-add/mul/div/sub lemmas expose exact Nat values and safety bounds
from successful generated operations. Thus the floor and conservation proofs
do not silently reinterpret wrapped words as natural arithmetic.

## Simultaneous non-vacuity

`Witness.allocationNonvacuous`, `MintedWitness.allocationNonvacuous`, and both
`receiptsNonvacuous` theorems supply every corresponding composed hypothesis
at once, with successful nonzero full generated stops. Collection partial,
different-epoch and zero-price selectors have separate complete witnesses.

| Witness | L | A | Q | Funding | Active remainder | Additional evidence |
|---|---:|---:|---:|---:|---:|---|
| `Witness` / `StopRegisteredLossWitness` | 20 | 181 | 20 | 19 | 19 | Cash allocation, repricing, receipt/sum transport |
| `MintedWitness` | 20 | 200 | 20 | 19 | 19 | Minted allocation, repricing, receipt/sum transport |
| `NegativeWitness` | 20 | 100 | 20 | 17 | 17 | Actual AA/BB supplies 100; saved NAVs 60/40; final NAVs 60/23 |
| `NegativeMintWitness` | 20 | 100 | 20 | 17 | 17 | Same nonempty-tranche negative waterfall in minted mode |

Both negative `waterfallNonvacuous` theorems establish every composed premise
and every `NegativeWaterfallEnabled` selector together at the actual forced
accounting input. The BB equation is the source's signed
`max(netGain,-savedBBNAV)`; AA gets `netGain-BBGain`. The active remainder
need not equal accounting's net negative gain in arbitrary states. No
unconditional natural-number debit formula is claimed.

The salvaged `DualWitness` is a valid successful positive-net-gain/zero-supply
observation, not a nonempty-tranche witness. `supplies_zero` proves its
actual supplies are zero: its scoped slot writes do not populate the
canonical contractSlot channel read by the generated tranche. Its retained
BB NAV is not presented as a reachable source bug.

## Exact ledger blocker and witness classification

For the supported zero-override, zero-APR0-principal normal loss path, the
remaining goal is to establish actual entry pendingWithdraws slot 211 as
`entryNormalReceiptSum s strat currentEpoch` over the entire address domain
in real mapChain 226, with already funded epochs excluded. Establishment
must come from generated initialization and inductive preservation through
requests, funding, claims and epoch transitions. Transport to the actual
preview then uses `pendingBasis_entry` and the complete-stop receipt frame.

The original successful raw stop witness has Q=20 and every normal epoch
receipt zero. `entryLedger_mismatch` proves the mismatch symbolically over
the full domain. `entryToken_words` and `entryToken_inconsistent` prove it
has borrower underlying balance 1000 and underlying totalSupply zero,
violating A-DEPLOY-1's underlying TokenConsistency component. That component
is already available as `Recovery1Full.TokenConsistency`, copied verbatim
from M4-3. Hence this raw witness is excluded, not a reachable protocol
counterexample. No finding on reachable source states is asserted.

PR #17 remains open. Its latest `Invariant.DeployState` consists of wiring,
underlying/strategy token consistency, recovery initialization and deployment
allowances; it contains no pending/open-ledger equality or reachable-history
relation. The part-2 ReceiptAccounting candidate equates per-user aggregate
209 with historical epoch buckets, not pending scalar 211 with open buckets.
Ordinary funded claims preserve historical 226 words, so summing all epochs
would include already funded claims. Excluding the raw witness does not
establish the target on the remaining domain. A substitute ledger assumption
would violate this mission's constraints and is not added.

The ledger goal has remained unresolved since `ec835ce` (2026-09-30 12:50:31
UTC). Under mission README rule 10, the review handoff is a draft with this
exact blocker; LOSS-1 remains OPEN. Other open clauses are explicitly listed
in the table rather than treated as proved by helper equations.

## Build evidence

Full Spark build at `8baaff11aa09f1cf53113204f6c9f978abddb3ec`: exit 0,
1457 jobs, 73.470 seconds, 78 permitted-axiom audits, zero error lines and
zero sorry warnings. Receipt: `audit/receipts/mission-M6-8baaff1-build.json`.
This earlier receipt predates the complete-stop receipt frame and the
nonempty-tranche waterfall witnesses. The final full-library receipt is
recorded below after validating the complete delivered proof set.

Final delivery build: `facaf2639eeab1d527cc85dabb62f589bfc47199`, full `lake build ParetoCreditVault`
exit 0, 1457 jobs, 3.12 seconds, 182/182 Loss axiom reports
verified against the track; only propext/Classical.choice/Quot.sound, zero error
lines and zero sorry warnings. Receipt:
`audit/receipts/mission-M6-facaf26-build.json`. This validates the complete
delivered proof set, including receipt frames and signed BB-first composition.
