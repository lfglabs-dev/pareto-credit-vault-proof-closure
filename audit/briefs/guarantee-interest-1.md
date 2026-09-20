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

## Result 2: the start formula on the generated `startEpoch` (kernel-evaluated witnesses)

The full generated `startEpoch` (owner/manager check, buffer check, skim,
pause, `getContractValue`, `_calcInterest` through the strategy hop, the
Int256 adjustment, the write, end date/deadline, the two strategy hops,
instant-withdraw collection and the borrower branch) is run by the kernel on
concrete pre-states and compared with `Spec.CorrectEpochInterest`
instantiated with the model's OWN pre-state readings (`getContractValue`,
`_getStrategyApr`, slots 294/287/300) and the post-state slots 289/300.

| witness | pre-state | expected |
|---|---|---|
| W1 `w1_meets_spec` | adjustment `+12345`, pending fees 777, APR 10%, 30-day epoch, NAV 2e12 | `777 + (16438356164 + 12345)` and slot 300 cleared |
| W2 `w2_meets_spec` | adjustment `-1e11` (two's complement word), same otherwise | interest clamped to 0, `777` (pending fees remain due), slot 300 cleared |
| W3 `w3_meets_spec` | adjustment `-1000` | `777 + 16438356164 - 1000`, slot 300 cleared |
| W4 `w4_meets_spec` | W1 with underlying balance 1000 kept through the skim (fee receiver = the CDO) so that the borrower branch (`collectInstantWithdrawFunds`, `try sendFundsToBorrower`) runs | same as W1; the tail does not touch slots 289/300 |

`start_records_expected_interest_on_witnesses` packages the four as
`∃ s', startEpoch.run w = success () s' ∧ Spec.CorrectEpochInterest ...`.
Each witness also checks `isEpochRunning = 1` and `epochEndDate = now +
epochDuration` after the run.

Model artifacts that shape the witnesses (all recorded, none assumed away):
the CDO's `_erc20BalanceOf` (`IERC20Upgradeable`, unbound) is the
deterministic oracle stub `name.length + args`, so `getContractValue` reads
`2 * (27 + thisAddress) - unclaimedFees`; the witnesses fix `thisAddress =
1e12`, `unclaimedFees = 54`, hence NAV `2e12`; `IIdleCreditVaultState`
getters are stubs (`totEpochDeposits = 38`, `pendingInstantWithdraws = 45`,
`pendingWithdraws = 38`, `borrower = 30`); the strategy's own ERC-20 calls
are stubs (no `linked_contracts` in the strategy), so `sendInterestAndDeposits`
does not move the CDO's underlying balance and `startEpoch` takes the
"more instant requests than underlyings" branch (L286-289) unless underlyings
survive the skim (W4); G24: the strategy's `idleCDO` address (slot 205)
aliases the CDO's `weth` address slot, which the witnesses set to the CDO
address so that `_onlyIdleCDO` passes inside the hops.

## Not covered (OPEN obligations on top of the start fragment)

Stop-side reconciliation (`_stopEpoch`: override, close-pool sentinel,
cash-funded vs minted fee split, `netInterest`, `lastEpochInterest`),
`depositDuringEpoch` / `writeOffDeposit` mid-epoch adjustments of
`expectedEpochInterest`, `requestWithdraw`'s production of the signed
adjustment and pending fees, and the "recalled principal ≠ interest" clause.
These need the `linked_externals` two-value strategy call
(`prepareStopEpochWithApr0`, G14) and the APR0 bucket machinery; next slice.
No counterexample was found on the start fragment: the generated `startEpoch`
records exactly the pinned formula on every witness and the arithmetic core
is faithful for all inputs.

## Status

INTEREST-1: OPEN. Start fragment machine-checked on the generated model:
THEOREM `calcInterestWithApr_faithful` / `calcInterest_faithful` (all states,
APR scaling/duration/rounding/division order) plus kernel-evaluated witnesses
W1-W4 of `Spec.CorrectEpochInterest` on the full generated `startEpoch`
(positive adjustment, clamped negative adjustment with pending fees still due,
small negative adjustment, borrower-funding branch). No CE. Stop-side and
mid-epoch clauses remain OPEN (above).

## Build table

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| 15 | `ParetoCreditVault` (full library incl. `Source/Interest1`) | (this commit) | pending | pending | pending |
