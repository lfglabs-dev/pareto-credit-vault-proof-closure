# Forge replay artifacts (CE-APR-1, CLAIM-1)

Differential replay, on the **pinned Solidity** (`reference/solidity`, idle-tranches
`54502d1` / `54502d16`), of two findings established in Lean on the
`verity_contract`-generated model.

Closure branch: `assessment/source-faithful-accounting` @ `6687e584cd37c5912212e35e948195da5641b0c5`.

## Running

```
forge test -vv                                       # all 27 tests
forge test --match-path tests/solidity/Apr1Counterexample.t.sol -vv
forge test --match-path tests/solidity/Claim1Invariants.t.sol -vv
```

No config change is required: the pinned `foundry.toml` already points `test` at
`tests/solidity`. Verified with `forge 1.8.3`, `solc 0.8.10`, `evm_version = london`.

## Files

| file | replays |
|---|---|
| `fixtures/ParetoVaultFixture.sol` | deployment fixture: `MockERC20`, `TestProxy`, AA-only vault wiring, dependency-free assertions |
| `Apr1Counterexample.t.sol` | CE-APR-1 (`audit/briefs/guarantee-apr-1.md`, Result 1) |
| `Claim1Invariants.t.sol` | CLAIM-1 reserve-conservation and payout-distribution invariants (`audit/briefs/guarantee-claim-1.md`) |
| `forge-test-run.log` | captured `forge test --root . --match-path 'tests/solidity/*.t.sol' -vvv` output with its exit code (27/27 pass, exit 0; forge 1.8.1, clean clone of `7fa848d`) |
| `PriceInvariants.t.sol` | PRICE-1 invariant fuzzing (A-P1/A-P2/A-P3) and CE-4 under bounded fuzzing (`audit/briefs/guarantee-price-1.md`, "Fuzz coverage") |
| `Price1DepositDuringEpoch.t.sol` | CE-4 concrete replays (rounding variant and 1-10 bp junior-adjustment variant) |
| `Price1FeeAccrual.t.sol` | CE-1 replay |
| `Interest2Override.t.sol` | CE-INTEREST-2 replay |

### No forge-std

The pinned `foundry.toml` sets `libs = []` and an explicit `remappings` list. To replay
against exactly that configuration, these artifacts declare the cheatcode interface they
use locally (`Vm` in `fixtures/ParetoVaultFixture.sol`) and assert via `require`, instead
of adding a `forge-std` dependency and a remapping. Nothing outside `tests/` is touched.

### Why a proxy

`IdleCreditVault` and `IdleCDOCreditVault` both set `token = address(1)` in their
constructor to block initialization of the implementation, so the pinned contracts can
only be exercised behind a delegatecall proxy (`TestProxy`).

## CE-APR-1 — 6 tests

The pinned `IdleCreditVault.setApr` (L225-235) checks only the caller and the `maxApr`
cap; it never reads the CDO's `isEpochRunning`. The Lean counterexample
(`manager_can_move_apr_while_epoch_runs`, `apr1_stability_refuted`) therefore transfers
verbatim:

* `managerMovesAprWhileEpochRunning` — manager `setApr` succeeds mid-epoch; `getApr` and
  the CDO-side reader (`_getStrategyApr`, L610-612) both move.
* `setAprsAlsoMovesAprWhileEpochRunning` — same through `setAprs` (L206-210).
* `onlyTheRunningEpochGuardIsMissing` — control: the caller check and the `maxApr` cap
  *do* revert, so the mid-epoch write is not a no-op guard.
* `midEpochAprChangesDepositDuringEpochInterest` — the interest `depositDuringEpoch`
  (L691-697) credits matches the **new** APR under the exact source formula, and does
  not match the start-of-epoch APR.
* `midEpochAprChangesWithdrawRequestInterest` — `_calcInterestWithdrawRequest`
  (L865/L875), surfaced through `maxWithdrawable`, moves in both directions mid-epoch.
* `cachedExpectedInterestDivergesFromLiveApr` — `expectedEpochInterest` keeps the
  start-of-epoch APR while the live readers move, so the two are computed with different
  APRs inside one running epoch.

## CLAIM-1 — 6 tests

Domain: primary AA-only vaults (client answers 3/4). Episode built by
`_buildDefaultedEpisode()`:

```
epoch 0  alice requests a withdraw           -> OLD FUNDED receipt once epoch 1 settles
epoch 1  bob requests a withdraw             -> DEFAULT-EPOCH receipt (haircut at finalization)
epoch 2  startEpoch cannot fund the borrower -> reserveDefaultRecovery + _handleBorrowerDefault
         finalizeDefault(500e18, source)     -> initialRecoveryReserve / defaultRecoveryPrice
         carol (active LP) requests          -> POST-DEFAULT receipt (already haircut, paid 1:1)
```

Borrower default is reached through the source's own `catch` branch in `startEpoch`
(the underlying token rejects the transfer to the borrower), not by poking state.

* `recoveryReserveConservationAcrossSequence` — `Spec.RecoveryReserveConservation`
  (`remainingReserve + cumulativeRecoveryPayouts == initialRecoveryReserve` and
  `strategyUnderlyingBalance >= remainingReserve`) checked at the finalization checkpoint
  and after each of the three claims. `cumulativeRecoveryPayouts` is accumulated from
  observed recipient balance deltas, and each recovery payout is independently predicted
  from the source formula.
* `postDefaultRequestsAreNotHaircutTwice` — post-default receipts pay 1:1 and are *not*
  multiplied by `defaultRecoveryPrice` again (the episode finalizes strictly below par,
  so a second haircut would be visible).
* `repeatedClaimsNeverRepayTheSameEntitlement` — `Spec.SingleUseClaims`: second claims on
  the defaulted, post-default and funded paths all return 0 and leave the reserve untouched.
* `zeroPayoutClearingSpendsNothing` — an empty entitlement clears without moving underlyings.
* `recoveryOverdrawReverts` — replays the Lean kernel witness: `_transferDefaultRecovery`
  subtracts before the ERC-20 hop, so an overdraw raises `Panic(0x11)` and rolls the whole
  transaction back. The reserve is forced below the pending payout via storage slot 222
  (verified against the compiled storage layout and `slots_of_claim_surface`), because no
  permitted call sequence can reach that state — which is what conservation asserts.
* `fundedClaimsCannotSpendTheRecoveryReserve` — an old funded receipt is paid at par while
  the reserve is non-zero and stays untouched (`_transferFundedClaim` guard, L897-907).

## PRICE-1 fuzzing — 3 invariant campaigns + 5 tests

`PriceInvariants.t.sol` drives the pinned vault through random action sequences
(1000 runs x 500 calls per campaign) with a `try/catch` handler, so sequences the
source rejects are skipped rather than reported. Full rationale and the bound
derivation are in `audit/briefs/guarantee-price-1.md`, section "Fuzz coverage".

* `PriceInvariantsTest` — eight actions, the mid-epoch-deposit action disabled.
  `invariant_AP1_withoutMidEpochDeposit` (checkpoint coherence, AA and BB),
  `invariant_AP2_noUnregisteredNavDrop`, `invariant_AP3_feeBound`.
  `test_handlerNonVacuous` exercises every action successfully;
  `test_midEpochDepositIsOffInThisVariant` shows the disabled action is reached by
  the driver and never executes, so the A-P1 domain above is a real restriction.
* `PriceMidEpochInvariantsTest` — all nine actions, mid-epoch deposits enabled.
  A-P2 and A-P3 (inherited) still hold; A-P1 is absent because CE-4 refutes it.
  The campaign's `depositDuringEpoch` counter (55662 calls, 0 reverts, 0
  discards in `forge-test-run.log`) counts handler invocations — attempted
  calls — not successful deposits; per-run execution of the action is
  guaranteed only by the dedicated non-vacuity campaign below (`afterInvariant`
  guard).
  `test_handlerExecutesDepositDuringEpoch` executes the action on both tranches and
  records that on this vault (10% performance fee, no junior withdraw request) the
  dilution stays inside A-P1's one-price-unit rounding tolerance.
* `PriceMidEpochNonVacuityTest` — the three deposit actions inside one running
  epoch. `afterInvariant` is the per-run call-counter guard: every run must have
  executed at least one successful `depositDuringEpoch`, with every source
  precondition holding on every attempt and no admissible attempt reverting.
  `test_ordinaryDepositsAreClosedMidEpoch` shows those executions can only come
  from `depositDuringEpoch`.
* `PriceCE4FuzzTest.test_CE4_fuzzFindsAP1Break(nAA, bbPart, amt, dt)` — CE-4 as a
  bounded search rather than a witness: for every input in the stated ranges the
  mid-epoch deposit breaks A-P1 and the next forced `updateAccounting` lowers
  `priceAA`, with no loss, no default and no fee.

### A-P1 is renamed, not weakened

The relation is unchanged. `invariant_AP1_checkpointCoherence` became
`invariant_AP1_withoutMidEpochDeposit` so the handler domain it holds on is part of
its name, and the refutation on the larger domain is a separate, asserted test.

## Scope / not covered

* Liveness half of CLAIM-1 ("every eligible entitlement has a successful claim path under
  independent token/execution conditions") is not addressed; only the safety half.
* BB-tranche, prefunded and programmable-borrower variants are excluded per the brief's domain.
* Instant-withdraw claim modes (`claimInstantWithdrawRequest`,
  `defaultInstantWithdrawsFinalized` gate), APR0 and `stopEpochWithDuration`
  loss-adjusted receipts are not replayed here.
* These are concrete-state replays, not proofs: they witness the pinned behaviour on one
  episode each; the quantified statements remain with the Lean artefacts.
