# Forge replay artifacts (CE-APR-1, CLAIM-1)

Differential replay, on the **pinned Solidity** (`reference/solidity`, idle-tranches
`2ac4eab34d` on PR #112, updated from `440fe500bf` and `54502d1`), of findings and remediations established in Lean on the
`verity_contract`-generated model.

Closure branch: `assessment/source-faithful-accounting` @ `6687e584cd37c5912212e35e948195da5641b0c5`.

## Running

```
forge test --root . -vvv                             # full suite: 57 tests across 15 suites
forge test --match-path tests/solidity/Apr1Counterexample.t.sol -vv
forge test --match-path tests/solidity/Claim1Invariants.t.sol -vv
```

No config change is required: the pinned `foundry.toml` already points `test` at
`tests/solidity`. Current local working-tree replay on 2026-11-12: **57 passed, 0 failed, 0 skipped across 15 suites; exit 0**, using `forge 1.9.0`, `solc 0.8.10`, `evm_version = london`, optimizer runs 1. This includes uncommitted changes on base HEAD `7c215d9598ed7ba5a289e3e7cd1355621566afd5`, not a clean-checkout or committed-build receipt. Historical 27-test and 12-test results remain historical; they are not results for the current source pin. The historical 34-test log at `fixes/forge-test-run.log` is unchanged.

## Files

| file | replays |
|---|---|
| `fixtures/ParetoVaultFixture.sol` | deployment fixture: `MockERC20`, `TestProxy`, AA-only vault wiring, dependency-free assertions |
| `Apr1Counterexample.t.sol` | `CE-APR-1` & `APR-BUFFER-BYPASS-1` remediations at `2ac4eab34d` (`audit/briefs/guarantee-apr-1.md`) |
| `Claim1Invariants.t.sol` | CLAIM-1 reserve-conservation and payout-distribution invariants (`audit/briefs/guarantee-claim-1.md`) |
| `forge-test-run.log` | current unfiltered `../tools/foundry/forge test --root . -vvv` receipt: 57 passed, 0 failed, 0 skipped across 15 suites; exit 0, forge 1.9.0; local working tree on 2026-11-12, pinned Solidity `2ac4eab34d` |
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

## CE-APR-1 & APR-BUFFER-BYPASS-1 remediations — 6 tests

At `2ac4eab34d` (PR #112), `IdleCreditVault._setApr` (L224-236) is `internal` and checks `if (_cdo != address(0) && msg.sender != _cdo && IIdleCDOEpochVariant(_cdo).isEpochRunning()) revert NotAllowed()`. The former public 1-arg `setApr(uint256)` selector is removed, so external APR updates must go through paired `setAprs` or `setAprsWithBuffer`, both of which update `unscaledApr` before calling `_setApr` (`Apr1.ce_manager_setApr_reverts_while_running`, `Apr1.internal_setApr_buffer_witness`). The suite verifies:

* `test_APR_BUFFER_BYPASS_1_removedSelectorsRejectDuringRunningEpoch` — low-level calls to `setApr(uint256)` and `_setApr(uint256)` fail during a running epoch and leave both APR slots untouched.
* `test_CE_APR_1_remediated_setAprsAndSetAprsWithBufferRevertWhileEpochRunning` — `setAprs` and `setAprsWithBuffer` revert with `NotAllowed()` mid-epoch and roll back `unscaledApr`.
* `test_CE_APR_1_remediated_callerCapAndEpochGuardsAllActive` — unauthorized callers, over-cap values, and mid-epoch manager calls all revert; `stopEpoch` closes the epoch before updating the next epoch's APR.
* `test_CE_APR_1_remediated_midEpochDepositUsesStartOfEpochApr` — mid-epoch `depositDuringEpoch` interest remains locked to the start-of-epoch APR.
* `test_CE_APR_1_remediated_withdrawQuoteAndCachedInterestStayAligned` — `maxWithdrawable` and `expectedEpochInterest` remain locked to the start-of-epoch APR.
* `test_APR_BUFFER_BYPASS_1_removedSelectorsRejectInBufferAndPairedUpdatesWork` — during the buffer (`!isEpochRunning`), low-level `setApr(uint256)` and `_setApr(uint256)` calls are rejected while paired `setAprs` and `setAprsWithBuffer` update both `unscaledApr` and `lastApr`.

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
  The current campaign's `depositDuringEpoch` counter (55492 calls, 0 reverts, 0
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
