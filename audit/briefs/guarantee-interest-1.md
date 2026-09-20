# Mission brief: INTEREST-1 on the generated model

Goal: prove or falsify INTEREST-1 on the `verity_contract`-generated model
(`ParetoCreditVault/Audit/Verity/Source/`, Verity pin `6cbcbd51`), with one
Spark build of the full `ParetoCreditVault` library (PID/log/exit receipt) and
no `sorry`/`admit`/`native_decide`/project axiom. Predecessors: PRICE-1
(`guarantee-price-1.md`) and APR-1 (`guarantee-apr-1.md`); the generated model
is unchanged since `d8789c1`.

## Owner statement (`audit/guarantees.yaml`, INTEREST-1)

> Start, permitted adjustments and stop use specified APR
> scaling/duration/signed adjustments/rounding. Balances, active NAV,
> withdrawal liabilities and fees reconcile without double attribution or
> counting recalled principal as interest. Include expected interest,
> override, close-pool sentinel, cash-funded/minted-interest modes, relevant
> mid-epoch deposits/write-offs and nonzero fees. No separate fee-bounds
> audit. Principal-backed strategy tokens ≠ current cash. Preserve division
> order. Prior start pendingFees + max(calcInterest(NAV)+signedAdjustment,0),
> then clear adjustment: verify current formula AND producers/consumers, not
> isolated arithmetic.

Independent predicate (`Audit/Spec/Predicates.lean`):
`Spec.CorrectEpochInterest pendingFees nav apr epochDuration signedAdjustment
recordedExpectedInterest adjustmentAfter` :=
`recordedExpectedInterest = pendingFees + max(calcInterestWithApr nav apr
epochDuration + signedAdjustment, 0) ∧ adjustmentAfter = 0`, with
`Spec.Units.calcInterestWithApr amount apr d = amount * (apr / 100) * d /
(365 days * 1e18)` (source division order, `apr / 100` truncated first).
This is the START fragment of INTEREST-1; the predicate module says so
itself and the remaining clauses are listed under "Not covered" below.

## Interest surface in the pinned source (idle-tranches `54502d1`, `IdleCDOEpochVariant.sol`)

| item | where | generated model (`Cdo/IdleCDOEpochVariant.lean`) |
|---|---|---|
| APR scaling | `_calcInterestWithApr` L807-809: `_amount * (_apr / 100) * epochDuration / (365 days * ONE_TRANCHE_TOKEN)` | `_calcInterestWithApr` (lines 296-304): `divPanic _apr 100`, `mulPanic`, `getStorage epochDuration`, `mulPanic`, `mulPanic 31536000 ONE_TRANCHE_TOKEN`, `divPanic` in the same order |
| APR input | `_calcInterest` L800-802 → `_getStrategyApr` → strategy `getApr` (slot 206) | `_calcInterest` (lines 307-311): view hop into the generated strategy (Gate-1 lemmas 1/2, APR-1 brief) |
| start formula | `startEpoch` L260-263: `adjustedActiveInterest = int256(_calcInterest(getContractValue())) + interestForOverUnderPerformance; if < 0 then 0; expectedEpochInterest = pendingWithdrawFees + uint256(adjustedActiveInterest); interestForOverUnderPerformance = 0` | `startEpoch` (lines 669-751): `toInt256 activeInterest`, Int256 `addPanic`, clamp, `toUint256`, Uint256 `addPanic` with `pendingWithdrawFees` (slot 294), `setStorage expectedEpochInterest` (slot 289), `setStorage interestForOverUnderPerformance (toInt256 0)` (slot 300) |
| producers of the adjustment | `requestWithdraw` L773-784 (`_calcInterestWithdrawRequest` diff, `interestForOverUnderPerformance += diff`, `pendingWithdrawFees += totalFees`), `writeOffDeposit` L946-962 (`expectedEpochInterest -= interest` while running) | same call graph (`requestWithdraw` lines 1122-1184, `writeOffDeposit` 1201-1225) |
| consumers of `expectedEpochInterest` | `_stopEpoch` L362-388 through `prepareStopEpochWithApr0(_interest)` (override `_interest > 1`, close-pool sentinel `_interest == 1`), `depositDuringEpoch` L699-728 (`expectedEpochInterest += interest`), `finalizeDefault` L215 | `_stopEpoch` (lines 761-997) through the `linked_externals` call (G14), `depositDuringEpoch` (1039-1120), `finalizeDefault` (638-667) |
| tail of `startEpoch` after the write | L266-303: end date, deadline, `sendInterestAndDeposits`, `collectInstantWithdrawFunds`, `try sendFundsToBorrower ... catch _handleBorrowerDefault` | same; `_handleBorrowerDefault` (lines 421-438) writes `defaulted`, `isEpochRunning`, the two request flags only, never slot 289/300 |

Replaying the owner's "prior start formula" on the pinned source: L260-263
is exactly `pendingWithdrawFees + max(calcInterest(NAV) + signed
adjustment, 0)` followed by the clear (confirmed on the pin; the generated
body follows the same statement order).

## Result 1: APR scaling / duration / rounding, symbolic (`Source/Interest1.lean`)

| name | statement |
|---|---|
| `divPanic_run_of_ne`, `mulPanic_run_of_le` | success paths of the generated checked division/multiplication (`requireSomeUint`/`safeDiv`/`safeMul`) |
| `calcInterestWithApr_faithful` | for EVERY state `s` and inputs `amount`, `apr` whose two intermediate products fit in a word, `_calcInterestWithApr amount apr s = success (ofNat (Spec.Units.calcInterestWithApr amount apr (epochDuration s))) s`: the generated body computes exactly the independent formula, truncating `apr / 100` first and dividing last (division order preserved) |
| `child_getStrategyApr` | lemma 2 restated on the epoch variant's own re-elaborated `_getStrategyApr` (view hop into the generated strategy's `getApr`) |
| `calcInterest_faithful` | for every state with a distinct strategy address: `_calcInterest amount s = success (ofNat (Spec.Units.calcInterestWithApr amount lastApr (epochDuration s))) {s with returndata := []}` where `lastApr` is the strategy's namespaced slot-206 word |
| `calc_witness`, `calc_witness_truncation` | kernel evaluations: `2e12 * 10% * 30 days = 16438356164` and the same with `apr + 99` (the `/ 100` truncation is applied before the multiplications); dividing before the duration multiplication would give `16435872000`, so the witness distinguishes the division order |

## Result 2: independent-domain start formula (`Spec.CorrectEpochInterest`)

The pinned start formula is `pendingFees + max(calcInterest(NAV) +
signedAdjustment, 0)` with the adjustment then cleared. The numbers below
are the same as the intended generated-model witnesses W1-W3 of predecessor
commit `1c91d1c` (NAV `2e12`, APR `10e18`, 30-day epoch, fees 777).

| name | statement |
|---|---|
| `start_formula_positive_adjustment` | `CorrectEpochInterest 777 2e12 10e18 2592000 12345 16438369286 0` |
| `start_formula_clamped_negative` | `CorrectEpochInterest 777 2e12 10e18 2592000 (-1e11) 777 0` (clamp; pending fees still due) |
| `start_formula_small_negative` | `CorrectEpochInterest 777 2e12 10e18 2592000 (-1000) 16438355941 0` |

Kernel evaluation of the FULL generated `startEpoch` (source L233-304,
including strategy hops, ERC-20 hops and the borrower `try`/`catch`) is NOT
in this module. Spark job `6c91944e` (mission 5bbe0652, label
`15-lib-interest1-1c91d1c-r2`) on `1c91d1c` spent >34 min / ~21 GiB RSS
inside `by decide` of that body, was SIGTERM'd at the durable-job deadline
with no `exit` file, and never produced an olean. That kernel path is
recorded as an OPEN obligation, not as a theorem.

## Not covered (OPEN obligations on top of the start fragment)

Kernel evaluation of the full generated `startEpoch` (producers/consumers on
the generated body, not isolated arithmetic). Stop-side reconciliation
(`_stopEpoch`: override, close-pool sentinel, cash-funded vs minted fee
split, `netInterest`, `lastEpochInterest`), `depositDuringEpoch` /
`writeOffDeposit` mid-epoch adjustments of `expectedEpochInterest`,
`requestWithdraw`'s production of the signed adjustment and pending fees,
and the "recalled principal ≠ interest" clause. These need the
`linked_externals` two-value strategy call (`prepareStopEpochWithApr0`, G14)
and the APR0 bucket machinery; next slice. No counterexample was found on
the arithmetic core: `_calcInterestWithApr` is faithful for all inputs.

## Status

INTEREST-1: OPEN. Start fragment machine-checked on the generated model:
THEOREM `calcInterestWithApr_faithful` / `calcInterest_faithful` (all states,
APR scaling/duration/rounding/division order) plus kernel-evaluated
witnesses `calc_witness` / `calc_witness_truncation` of the arithmetic core
and independent-domain instantiations `start_formula_positive_adjustment` /
`start_formula_clamped_negative` / `start_formula_small_negative` of
`Spec.CorrectEpochInterest`. No CE. Full generated `startEpoch` kernel
evaluation, stop-side and mid-epoch clauses remain OPEN (above).
Machine-checked: Spark build 17 on the clean tree `d5ae666` (job
`7164a369`, exit 0, receipt `audit/receipts/dgx-source-lib-build-d5ae666.json`).

## Build table

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| 15 | `ParetoCreditVault` (full library incl. `Source/Interest1` of `1c91d1c`, kernel `startEpoch` `decide`) | `1c91d1c` | `6c91944e` | none (durable job SIGTERM at 17:40Z deadline; lean RSS ~21 GiB for 38 min on `Interest1.lean`; no olean, no `exit` file; predecessor 5bbe0652 TurnComplete with no new SHA) | none |
| 16 | `ParetoCreditVault` (full library; `Interest1` without full-`startEpoch` kernel `decide`) | `5bbc01f` | `2bbe59e2` | 1 (6 s; `Interest1.lean:285/294/302`: `failed to synthesize Decidable (Spec.CorrectEpochInterest ...)`; every other module and 17/17 `#check_contract` replayed; dirty=1 from untracked `.paloma`) | `dgx-source-lib-build-5bbc01f-failed.json` |
| 17 | `ParetoCreditVault` (same; `CorrectEpochInterest` via `expected_w*` `decide` on `startEpochExpectedInterest` plus `rfl` on the cleared adjustment) | `d5ae666` | `7164a369` | 0 (5 s replay, 17:44:59Z-17:45:04Z; 1254 jobs; `Source/Interest1` 1.9 s; `Source/Axioms` 1.7 s; 17/17 `#check_contract`; Interest1 faithful theorems on `propext` only, start-formula theorems axiom-free; no error; clean tree `dirty=0`; launched by mission beee9c9c, durable job 7164a369, runner pid 405653; `pid`/`meta`/`log`/`exit` under `.paloma/17-lib-interest1-d5ae666`) | `dgx-source-lib-build-d5ae666.json` |
