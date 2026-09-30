# M3c progress

The requested salvage commit `5bf15af` was fast-forwarded onto
`m3c/steps-claims` from `de48b80`. The pre-salvage prefix passed a direct
Lean check on Spark (exit 0). The initial targeted build failed in
`_clearWithdrawClaimForEpoch_success`: the zero branch retained an unresolved
BEq-to-equality goal; the nonzero branch exceeded 4,000,000 heartbeats during
`claims_to_pure`, followed by an indentation parse error at line 887.
The uncompiled clearing success/frame pair is dropped as instructed.
`contractIte_success`, `_withdrawClaimAmountsForEpoch_success`, and the
pre-state amount/storage definitions are retained. The retained Claims targeted
build passed on Spark (exit 0, 1245 jobs, Claims 52s), logged in
`/tmp/m3c-sol-retained.log`.

Build workspace: Spark `~/work/m3c-sol`, warm `.lake` copied from
`~/work/m3c-grok`; `lake exe cache get` succeeded. Initial targeted log:
`/tmp/m3c-sol-claims.log`; successful prefix log: `/tmp/m3c-sol-base.log`.
These are not full-build receipts.

Merged `origin/main` with both axiom-track lists preserved. The old
link-table predicate is renamed `RefinesParetoLinks`; main's executable-context
`Steps.RefinesPareto` retains its name. Combined axiom-track build passed on Spark (exit 0, 1256 jobs),
`/tmp/m3c-sol-merged-axioms.log`. Merge pushed as `8c290e1`. The returned
axiom-output tail uses only the permitted axioms; complete log retrieval
for an exhaustive audit remains pending.

Spark connectivity returned. The pending helper check finished with a
storage-map type mismatch, fixed by proving that scalar writes preserve
parked token balances/allowances. New Claims helpers:
`ubal_writeSlot`, `uallow_writeSlot`, `_transferDefaultRecovery_success`,
`_transferDefaultRecovery_frame`, `_transferDefaultRecovery_reserve`.
The last theorem uses the generated named reserve-slot constant and proves
its exact decrement; the success summary fixes the token movement.
Combined axiom-track rebuild passed (exit 0, 1256 jobs), logged in
`/tmp/m3c-sol-recovery-axioms.log`. The five new dependency lists contain
only `propext` and `Quot.sound`. The complete prior merged log was retrieved
and all 96 dependency lists contained only permitted axioms.

Post-default claim success/frame and four projections passed the combined
axiom-track build (exit 0, 1256 jobs), `/tmp/m3c-sol-postdefault-axioms.log`.
The six new dependency lists use only `propext` and `Quot.sound`.

Funded per-channel projections (`_claimFundedWithdrawRequest_local`,
`_claimFundedWithdrawRequest_receipts`, `_claimFundedWithdrawRequest_recovery`)
and the concrete nonzero witness `fundedClaim_nonvacuous` passed the combined
axiom-track build (exit 0, 1256 jobs),
`/tmp/m3c-sol-funded-witness-axioms.log`. The witness uses canonical Pareto
context, user 1, strategy 2, underlying 3, CDO 4, and pays/burns one word.
All four new dependency lists contain only permitted axioms.

Claim-clearing reconstruction now passes its standalone Lean check (exit 0),
`/tmp/m3c-clear-check.log`, including preserved caller addresses and named
per-epoch receipt / total-principal projections. Combined track build passed
(exit 0, 1256 jobs), `/tmp/m3c-sol-clear-axioms.log`; all five new axiom lists
use only `propext` and `Quot.sound`.

`strategyMint_success` is now proved and passed the combined axiom-track
build (exit 0, 1256 jobs), `/tmp/m3c-sol-mint-axioms.log`; its dependency list
uses only `propext` and `Quot.sound`.

Defaulted-claim success/frame, local storage, named reserve/pending projections,
and exact token balances passed the combined axiom-track build (exit 0,
1256 jobs), `/tmp/m3c-sol-defaulted-axioms.log`. The same build verifies
`_ensureDefaultRecoveryInitialized_success/frame`: exact initialized/transfer
flags, pending-basis/principal resets, all other words, and caller addresses.
All nine new dependency lists contain only permitted axioms.

Loss-adjusted claim success/frame, local storage, last-request/recovery
projections, and exact underlying balances passed the combined axiom-track
build (exit 0, 1256 jobs), `/tmp/m3c-sol-loss-axioms.log`. All nine new axiom
lists use only permitted axioms.

Defaulted-instant success/frame and six local/channel projections passed the
combined axiom-track build (exit 0, 1256 jobs),
`/tmp/m3c-sol-defaulted-instant-axioms.log`. Returned basis is distinguished
from the price-scaled underlying payout; per-epoch receipt, aggregate,
pending instant, epoch claims, share burn, reserve, and token effects are
fixed by the pre-state. The same build checks five faithful-context read /
active-interest / BB-basis lemmas using main's executable-context
`Steps.RefinesPareto`. All 13 new dependency lists use only permitted axioms.

| entry point (generated) | already proved | missing |
|---|---|---|
| `claimWithdrawRequest` (strategy L746, dispatcher) | `claimWithdrawRequest_success/frame/balances/reserve/finalized` | done (precise branch summaries, checked returned sum, staged token movements) |
| `_claimFundedWithdrawRequest` (L521) | `_claimFundedWithdrawRequest_success`, `_claimFundedWithdrawRequest_frame`, `_claimFundedWithdrawRequest_balances` | done (payout, receipts, burn, token movement, reserve/flag frame) |
| `_claimPostDefaultWithdrawRequest` (L472) | `_claimPostDefaultWithdrawRequest_success/frame/local/receipt/reserve/balances` | done (exact payout, strategy burn, receipt cleared, reserve decrement, underlying balance movement; generated named constants in receipt/reserve projections) |
| `_claimDefaultedWithdrawRequest` (L484) | `_claimDefaultedWithdrawRequest_success/local/frame/reserve/pending/balances` | done (epoch receipt clearing, pending basis reduction, share burn, price-scaled payout, exact reserve/token effects) |
| `_claimLossAdjustedWithdrawRequest` (L502) | `_claimLossAdjustedWithdrawRequest_success/local/frame/lastRequest/recovery/balances` | done (zero-price/zero-basis branches, epoch receipt clearing, burn, scaled funded payout, protected reserve and exact token balances) |
| `_clearWithdrawClaimForEpoch` (L434) | `_clearWithdrawClaimForEpoch_success/frame/addresses/epochReceipt/totalPrincipal` | done (exact amounts, every storage key, caller addresses, named receipt/principal projections) |
| `claimInstantWithdrawRequest` (L790) | `claimInstantWithdrawRequest_success/frame/receipt/reserve/balances` | done (default recovery branch and funded tail, named receipt/reserve effects, token movements) |
| `_claimDefaultedInstantWithdrawRequest` (L553) | `_claimDefaultedInstantWithdrawRequest_success/local/frame/epochReceipt/reserve/pending/epochClaims/balances` | done (returned claim basis, scaled payout, exact receipts/burn/saturating pending/epoch claims/reserve/token effects) |
| `finalizeDefault` (CDO L651) | `finalizeDefault_success/frame/fees/unclaimedFees/harvest` | exact CDO NAV and price accounting remains |
| `reserveDefaultRecovery` (L990) | `reserveDefaultRecovery_success`, `reserveDefaultRecovery_frame` | done (reserve word) |
| `finalizeDefaultRecovery` (L1002) | `finalizeDefaultRecovery_success/frame/channels/balances`, `recoveryFinalPost_accounting/allowances` | done (initialization, reserve, price, flags, epoch, exact share words, BB NAV, underlying balances and allowance effects) |
| `_defaultPrefundedInstantReserve` (L581) | `_defaultPrefundedInstantReserve_success/frame` | done |
| `defaultPendingClaimBasis` (L634) | `defaultPendingClaimBasis_success/frame` | done |
| `_defaultActiveInterestBasis` (L596) | `_defaultActiveInterestBasis_success/frame` | done |
| `_defaultBBBasis` (L611) | `_defaultBBBasis_success/frame` | done |

Working order: `_clearWithdrawClaimForEpoch`, then the three claim branches,
then the two dispatchers, then `finalizeDefaultRecovery`.

Normal withdrawal dispatcher: generated success and frame composition now proved, with a named balance projection showing each recovery/loss/funded transfer and the returned checked sum. Standalone Spark Lean check and combined axiom-track build passed (exit 0, 1256 jobs), `/tmp/m3c-sol-withdraw-axioms.log`; all 21 new theorem dependency lists contain only permitted axioms.

Instant dispatcher: success/frame, named instant-request zero and reserve-decrement projections, and two-stage token movement passed standalone Lean on Spark. Combined axiom-track build passed (exit 0, 1256 jobs), `/tmp/m3c-sol-instant-axioms.log`; all 13 new theorem dependency lists contain only permitted axioms.

CDO wrappers: `cdo_claimWithdrawRequest_success/frame`, `cdo_claimInstantWithdrawRequest_success/frame/receipt`, and supporting strategy wiring frames passed standalone Lean on Spark. Success fixes the inherited explicit strategy summary and the exact hop commit; the frames preserve every CDO scalar accounting slot. Success uses CDO wiring plus the strategy/underlying separation needed by token-hop accounting. Combined axiom audit build passed (exit 0, 1256 jobs), `/tmp/m3c-sol-cdo-axioms.log`; all eight new theorem dependency lists contain only permitted axioms.

Normal dispatcher named reserve and finalized-flag projections passed standalone Lean on Spark. `withdrawRecoveryPayout` fixes the reserve decrement directly from the pre-state. Combined audit build passed (exit 0, 1256 jobs), `/tmp/m3c-sol-withdraw-projections-axioms.log`; all three new dependency lists use only permitted axioms. Full-library checkpoint build at `78ce9df` passed (exit 0, 1296 jobs), `/tmp/m3c-sol-full-checkpoint.log`; final receipt still requires the completed proof head.

Recovery finalizer: full generated success composition, plain-key frame, named reserve/price/finalized/epoch projections, explicit share adjustment, returned BB NAV, token collection and allowance effects passed standalone Spark Lean. CDO fee and management-fee zero projections also passed. Combined axiom track passed (exit 0, 1256 jobs), `/tmp/m3c-sol-finalizer-axioms.log`; all 24 new theorem dependency lists use only permitted axioms. The sole remaining entry is full CDO `finalizeDefault` accounting beyond its proved epoch modes and fee-rate reset.

Direct finalizer share-balance / supply projections, faithful underlying / strategy balance-read lemmas, management-fee accrual at zero rates, and the full read-only frame of the generated virtual-price helper passed standalone Spark Lean and the combined audit (exit 0, 1256 jobs), `/tmp/m3c-sol-accounting-helpers-axioms.log`. All eight new dependency lists contain only permitted axioms. Full CDO NAV/price and post-accrual fee composition remain temporary proof obligations.

Forced virtual-price success now has an explicit pure price/gain formula at the generated caller's nonzero skip flag, with native tranche supply reads and successful signed arithmetic. Combined Spark axiom track passed (exit 0, 1256 jobs), `/tmp/m3c-sol-virtual-price-axioms.log`; all seven new dependency lists use only permitted axioms. Faithful contract-value arithmetic, full zero-rate accrual state, force-update zero fees, and the public `finalizeDefault_unclaimedFees` projection passed standalone Lean. Their combined audit is pending. Full public CDO NAV/price composition remains open; harvest-clock composition is being checked.

## Remaining obligation and bounded fallback

The same public CDO `finalizeDefault` accounting composition has been under
active investigation for approximately two hours (from about 01:35 UTC on
2026-09-30). The independently checked recovery finalizer, claims, fee resets,
contract-value reads, and forced virtual-price formula are retained. Deliver
these as a draft under mission rule 10; this is a proof-composition gap, not a
counterexample or an added deployment assumption.

The exact remaining goal is the public finalizer's four accounting words.
Let `A` be the finalized strategy share balance, `B` the returned recovery BB
NAV, `U` the CDO underlying balance after donation skimming and recovery
collection, and `q` the CDO accounting seed with fee / management / unclaimed
fees zero, `lastNAVAA = A - B`, `lastNAVBB = B`, and `skipDefaultCheck = 1`.
The seed must be derived from the successful generated donation/recovery
stages and the original wiring / faithful context, rather than assumed.
Set `N = A + U`, `L = (A - B) + B`, and

```text
rAA = virtualResult q q.AATranche N L (A - B) q.trancheAPRSplitRatio
rBB = virtualResult q q.BBTranche N L B       q.trancheAPRSplitRatio
shutdown = (rBB.2 < toInt256 0 && signedNeg rBB.2 >= toInt256 B)
           || (L != 0 && N == 0)
```

The missing public composition must prove:

```text
t.lastNAVAA = toUint256 (signedAdd (toInt256 (A - B)) rAA.2)
t.lastNAVBB = toUint256 (signedAdd (toInt256 B) rBB.2)
t.priceAA   = if shutdown && N == 0 then 0 else rAA.1
t.priceBB   = rBB.1
```

`_virtualPriceAux_forced_success` already proves the exact `rAA` / `rBB`
formula for a successful helper call with the derived nonzero skip flag and
tranche/caller wiring separation. `_getContractValue_value` proves its
faithful strategy-plus-underlying-minus-fees read. What remains is composing
those summaries through `_forceUpdateAccounting` and eliminating the staged
seed / balance witnesses in the public finalizer; successful checked
arithmetic must continue supplying all bounds. No temporary failed proof is
part of the branch.

`finalizeDefault_harvest` passed standalone Spark Lean: the named latest-harvest slot equals the completed finalizer's block timestamp, using exact zero-rate accrual and proved accounting/APR clock preservation. This projects the final execution clock; it does not separately assert that the original pre-state clock survived all earlier recovery calls. The full combined audit and full-library build are now the final validation step.

Main advanced during final validation to `bb833a0` (M3a part 2, M3b, and M4). It was merged without textual conflicts, preserving both Steps axiom tracks. The newly available M3b accounting summary closes the forced-update helper via `forceAccounting_success`: exact post-state including restored skip flag / shutdown. Standalone Lean passed on the full claims module against the merged main dependencies. The duplicate forced virtual-price formula was removed in favor of main's more general `virtualPrice_value` / `epochUpdateAccounting_success`. Main also provides exact skim and APR-write summaries; the public finalizer composition is being checked again with those summaries. The bounded-fallback section above records the earlier blocking goal, rather than a decision that the newer summaries cannot close it.
