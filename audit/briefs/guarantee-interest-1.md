# INTEREST-1: generated start, adjustments, and stop

> Controller review correction: the prior start/trace/stop compositions had
> no timestamp transition and were vacuous for a positive-duration epoch.
> Their settlement/spec claims below are withdrawn pending the corrected
> trace, independent adjustment specification, and kernel epoch witness.
> The passing prior build establishes kernel checking, not non-vacuity.

M5 branch `m5/interest-stop`, based on merged `main` `b1a52f7` (PR #15).
Source: Idle-Labs/idle-tranches `54502d1`; Verity pin
`600014d5be3ece57be639d8ec617b9c4736d02cd`. Primary scope is AA-only;
BB is modeled by the shared mid-epoch summaries. Prefunded and programmable
borrower variants are excluded. The original owner statement in
`audit/guarantees.yaml` is unchanged. INTEREST-1 remains **OPEN** for the
combined paths, fidelity/review obligations below; fixed-APR override
protection is **refuted** by CE-INTEREST-2.

## Proved clauses

All new declarations below are in `Source/Interest1Stop.lean`, namespace
`ParetoCreditVault.Audit.Verity.Source.Interest1Stop`. Every new theorem is
listed in `Source/AxiomsTrack/Interest.lean` (40 entries). The targeted Spark
build succeeds with only `propext`, `Classical.choice`, `Quot.sound`.

| Clause | Kernel-checked evidence | Scope/result |
|---|---|---|
| APR/scaling/rounding | existing `Interest1.calcInterestWithApr_faithful`, `calcInterest_faithful` | Source division order: APR `/100` first, duration multiplication before final division |
| Start commitment | existing `Interest1Start.startEpoch_expectedEpochInterest` | Every successful generated start: prior pending fees + clamped calculated NAV interest plus signed adjustment; clear adjustment |
| Mid-epoch deposit | `interestStep_sound`, merged `Steps.depositDuringEpoch_expectedEpochInterest` | Adds `ddInterest` at the observed remaining duration; retains generated word arithmetic and tranche/accounting effects |
| L936 write-off | `writeOffDeposit_interest`, `writeoff_step` | Exact natural reconciliation: post expected + write-off interest = pre expected; signed addition, cast, full-period/buffer scaling and division order retained |
| Withdrawal request | `interestStep_sound`, merged `Steps.cdo_requestWithdraw_expectedEpochInterest`, `cdo_requestWithdraw_adjustment`, request fee summaries | Current expected interest is preserved. Normal requests produce pending fees and the next-start adjustment; instant requests preserve these channels. G28 applies |
| Finite adjustment sequences | `interestTrace_sound`, `start_trace_correctEpochInterest` | Stop pre-state expected = start expected + certified signed sum of mid-epoch changes |
| Normal cash/minted start-to-stop | `start_trace_cash_settlement`, `start_trace_minted_settlement` | Actual generated start, adjustment trace and stop; `Spec.CorrectEpochInterest` on reconstructed start commitment AND exact fee-adjusted `lastEpochInterest` |
| Cash net interest | `stopEpoch_cash_interest` | Generated gross commitment less pending fees and capped accounting fees, clamped at zero |
| Minted net interest | `stopEpoch_minted_interest` | Gross strategy interest minted; pending fees paid in cash; accounting fees paid in AA shares; net is gross less accounting fees, clamped at zero |
| Fee split | `cash_fee_split`, `minted_fee_split` | Receiver share = fee × split / FULL_ALLOC; owner gets remainder. Minted mode converts the two value shares separately at the generated current price, preserving share rounding |
| Recalled principal / close sentinel | `closeGross_excludes_principal`, `stopEpoch_close_interest`, `stopEpoch_close_sentinel` | Recalled strategy principal enters the pull and is canceled from gross interest. Sentinel 1 settles in cash, even with minted configuration; clears expected, duration/end date, disables instant withdrawals |
| APR0 principal | `stopEpoch_apr0_cash_interest`, `stopEpoch_apr0_minted_interest` | Uses merged preparation's allocated active-interest component and adjusted pending fees; APR0 principal/rate bucket writes remain in the exact step summary |
| Loss paths | `stopEpoch_loss_cash_interest`, `stopEpoch_loss_minted_interest` | Pending/active principal losses are separate from gross interest; final forced accounting preserves the recorded net-interest slot |
| Override counterexample | `interest2_override_refuted`, `interest2Check_true` | Complete generated fixed-APR cash stop settles committed 1,000,000 interest for override 2 without default |

`Spec.CorrectEpochInterest` is explicitly the **start fragment**. It is not
silently redefined as a settlement predicate. For a trace with signed sum
`delta`, the composition instantiates it with
`(stopPre.expectedEpochInterest.val - delta).toNat` and the adjustment
immediately after start. `interestTrace_sound` proves that this reconstructed
value equals the recorded start commitment. The same theorem also gives the
actual stop's exact net credit. Requests contribute zero to the current
commitment; their produced signed adjustment is for the next start. A request
may change pending fees used by settlement, so the stop net formula reads
pending fees from the stop pre-state, not the original start state.

`InterestStep.writeoff` carries observations and reconciliation obtained by
`writeOffDeposit_interest`; `writeoff_step` constructs that certificate for
**every** successful generated write-off under the listed wiring. These are
proved execution outputs, not a new assumed write-off law. Deposit deltas are
signed differences of the merged word-arithmetic result; write-off deltas are
the negated natural write-off amount. This does not assert a new Solidity
signed-request theorem across G28.

## Hypotheses and accounting fidelity

Stop value corollaries consume only merged `Steps/Stop*.lean` summaries,
including `stopEpoch_segments` / `stopEpoch_frame`. No generated stop body is
re-derived. Exact `Jrnl` summaries retain the full balance, NAV, fee, strategy
supply and withdrawal-liability world; the new projections identify the
interest channel in those states. The `cashNet`, `mintNet`, `closeNet`, and
loss net definitions name the merged accounting expressions, not replacement
programs. A scalar credit formula does not mean principal-backed strategy
tokens are cash.

The inherited facts are `RefinesPareto`, `StopInv`, distinct/wired addresses,
strategyToken = strategy, strategy's idleCDO/underlying wiring, the APR0
principal and cash/minted branch selectors, actual generated success, and
non-default borrower-pull readiness. Readiness is registered as
A-M3b2-1/2 (normal), -3 (close), -4 (cash override), -7/8 (APR0), -9/10
(loss); A-M3b2-6 selects the APR0 allocation branch. It is not implied by
success of a stop that catches borrower default. Mid-epoch actions carry
`CdoWired`, refinement and (deposit/request) keyring = zeroAddress, as in M3a.
Start carries the existing distinct-address, strategy wiring and
non-programmable scope facts. No new environmental assumption was added.

G28 (`audit/VERITY-GAPS.md`) remains: requestWithdraw L784 uses unsigned
checked `addPanic` in the generated model for a Solidity signed compound
assignment. The request summaries and trace are sound on successful generated
runs; they cover fewer negative-diff executions than the source. The signed
write-off addition is modeled with checked Int256 addition and is proved
separately. No transcription or fixed pin was changed.

## CE-INTEREST-2

`interest2State` has 1,000,000 principal, nonzero scaled/unscaled fixed APR,
1,000,000 expected interest satisfying the independent start formula, zero
fees, and a funded/approved borrower. Kernel reduction of the **complete
generated** `_stopEpoch ctx 0 2 0` and its faithful links succeeds and records
`lastEpochInterest = 2 < 1,000,000`, `defaulted = 0`. The pre-state commitment
is instantiated with `Spec.CorrectEpochInterest`; this concrete witness does
not replay its preceding start call. The prior symbolic start/trace compositions do not establish a non-vacuous
general start connection; that claim is withdrawn pending correction. Existing Forge replay and proposed
patch are documented in `audit/FINDINGS.md`; this mission does not validate
the patched Solidity.

## Explicitly open

- Combined loss+override, APR0+override, APR0+close, and loss+APR0: no merged
  per-path summaries; no value closure is claimed.
- Borrower-default-catching stop values: selected non-default paths use the
  named readiness assumptions. Default-catching calls can return success.
- Full on-chain signed request adjustment coverage across G28.
- Arbitrary intervening entrypoints outside the certified deposit/request/
  write-off trace, and automatic preservation of wiring/scope throughout an
  arbitrary episode. Each trace step carries its own established wiring.
- Independent exact-commit source/spec review and broader differential
  acceptance. The original fixed-APR override protection is false, retained
  as CE-INTEREST-2 rather than weakened into an assumption.

## M5 build

Targeted Spark builds: `lake build
ParetoCreditVault.Audit.Verity.Source.AxiomsTrack.Interest`, exit 0, 1336 jobs.
Full-library gate: clean Spark checkout `0437e02`, `lake exe cache get &&
lake build ParetoCreditVault`, exit 0, 1431 jobs, 8.466 seconds with the warm
M3b2 cache. Receipt: `audit/receipts/mission-M5-0437e02-build.json`; log SHA256
`99b3c1615a7832963c6e9337a1ab23f106eb0b22e8d796aa8c1372d339380f49`. No sorry warnings or error lines;
all 40 new theorem axiom entries are foundational only. Historical
builds below concern the earlier arithmetic/start slice; they do not substitute
for the M5 full-library gate.

## Build table

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| 15 | `ParetoCreditVault` (full library incl. `Source/Interest1` of `1c91d1c`, kernel `startEpoch` `decide`) | `1c91d1c` | `6c91944e` | none (durable job SIGTERM at 17:40Z deadline; lean RSS ~21 GiB for 38 min on `Interest1.lean`; no olean, no `exit` file; predecessor 5bbe0652 TurnComplete with no new SHA) | none |
| 16 | `ParetoCreditVault` (full library; `Interest1` without full-`startEpoch` kernel `decide`) | `5bbc01f` | `2bbe59e2` | 1 (6 s; `Interest1.lean:285/294/302`: `failed to synthesize Decidable (Spec.CorrectEpochInterest ...)`; every other module and 17/17 `#check_contract` replayed; dirty=1 from untracked `.paloma`) | `dgx-source-lib-build-5bbc01f-failed.json` |
| 17 | `ParetoCreditVault` (same; `CorrectEpochInterest` via `expected_w*` `decide` on `startEpochExpectedInterest` plus `rfl` on the cleared adjustment) | `d5ae666` | `7164a369` | 0 (5 s replay, 17:44:59Z-17:45:04Z; 1254 jobs; `Source/Interest1` 1.9 s; `Source/Axioms` 1.7 s; 17/17 `#check_contract`; Interest1 faithful theorems on `propext` only, start-formula theorems axiom-free; no error; clean tree `dirty=0`; launched by mission beee9c9c, durable job 7164a369, runner pid 405653; `pid`/`meta`/`log`/`exit` under `.paloma/17-lib-interest1-d5ae666`) | `dgx-source-lib-build-d5ae666.json` |
