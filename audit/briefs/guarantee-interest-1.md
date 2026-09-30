# INTEREST-1: generated start, adjustments, and stop

M5 branch `m5/interest-stop`, including merged `origin/main` `9674a31`.
Source Idle-Labs/idle-tranches `54502d1`; Verity pin
`600014d5be3ece57be639d8ec617b9c4736d02cd` unchanged. AA-only is primary;
BB is secondary; prefunded and programmable borrowers are excluded.
The original guarantee remains unchanged and **OPEN** for the paths and
fidelity obligations below. Fixed-APR override protection is refuted.

## Controller review replacement

The replacement declarations and all 67 theorem axiom entries pass the
targeted Spark build. The full-library build also passes from a clean checkout;
its receipt is `audit/receipts/mission-M5-9af2bf4-build.json`.

The old fixed-time compositions were vacuous and were withdrawn in ec196e4.
The replacement uses `tickState`: timestamp and sender change, storage and
all other fields remain unchanged; ticks are monotone. Each generated call
carries its own executable context and its pre-state sender. `InterestStep.preserve`
admits other entry points through a proved Hoare frame for expected interest.
It does not assume all entry points preserve the commitment.

| Clause | Evidence in `Interest1Stop` | Result |
|---|---|---|
| Start | existing Interest1Start.startEpoch_expectedEpochInterest | Generated start records independent spec(start) and clears signed adjustment |
| Deposit | calcValue_spec, ddInterest_spec | Independent Interest1StopSpec.depositEpochInterest: full-period amount × truncated APR interest, then remaining-plus-buffer scaling; both floors retained |
| Write-off | withdraw_sum_cancel, writeOffInterest_spec, writeOffDeposit_spec, writeoff_step | Independent Interest1StopSpec.writeOffEpochInterest at the actual post-skim saved-price conversion; split adjustment cancels, then source full-period scaling; reconciliation derived from generated success |
| Request | interestStep_sound, merged request summaries | Delta zero for current commitment; next-start signed adjustment remains subject to G28 |
| Finite trace | interestTrace_sound, start_trace_correctEpochInterest | Stop pre-state commitment = spec(start) + sum of spec-deltas |
| Cash/minted stop | start_trace_cash_settlement, start_trace_minted_settlement |  Interest1StopSpec.CorrectEpochSettlement on actual stop lastEpochInterest: spec(start) + sum of spec-deltas − charged fees, clamped at zero |
| Non-vacuity | Episode.start_success, deposit_success, stop_success, trace, cash_composition, values | Complete generated start → tick → depositDuringEpoch → tick → stop; every cash composition hypothesis discharged; commitment 1,000,000 → 1,500,000 and credit 1,500,000, no default |
| Fees | cash_fee_split, minted_fee_split, cashNet_spec, mintNet_spec | Rounded receiver share and owner remainder; cash/minted charged fees retain mode-specific accounting |
| Principal / sentinel | closeGross_excludes_principal, stopEpoch_close_interest, stopEpoch_close_sentinel | Recalled principal canceled from interest; sentinel cash settlement clears expected, duration/end date and disables instant withdrawals |
| APR0 / loss | stopEpoch_apr0_cash_interest, stopEpoch_apr0_minted_interest, stopEpoch_loss_cash_interest, stopEpoch_loss_minted_interest | Merged path summaries keep principal/loss allocation separate from interest |
| Override finding | interest2_override_refuted, interest2_stopInv, interest2_pull_ready | Generated getContractValue supplies NAV; independent commitment, StopInv, pareto_refines and A-M3b2-4 readiness; complete stop credits 2 below 1,000,000 without default |

The shared `Audit/Spec/Predicates.lean` is byte-for-byte identical to
`origin/main`. `Spec.CorrectEpochInterest` keeps its original start-only
definition and seven arguments. New formulas live in the M5-owned
`Source/Interest1StopSpec.lean`, which imports only independent predicates
and units. Its `CorrectEpochSettlement` requires the original predicate on
the actual recorded start commitment AND the independent formula on the
actual stop credit. No phase parameter or reconstructed start argument is
added to the shared predicate. No direct stop-credit interpretation of the
start-only shared predicate is claimed.

## Hypotheses and limits

The statements retain generated success, RefinesPareto, StopInv, distinct and
wired addresses, strategyToken=strategy, strategy idleCDO/underlying wiring,
non-programmable start scope, and each path selector. Borrower-pull readiness
is A-M3b2-1/2 (normal), -3 (close), -4 (cash override), -7/8 (APR0), -9/10
(loss); A-M3b2-6 selects APR0 allocation. Deposit/request use CdoWired and
keyring=zeroAddress. Each step establishes its own wiring; no episode-wide
preservation is assumed. A-M5-1 registers transparent natural arithmetic
bounds in DepositMath/WriteoffMath. Episode proves all its numeric bounds.
Generic preserving steps require a proved frame certificate. Write-off steps
assume no reconciliation certificate: writeOffDeposit_spec derives it from
generated success, with input/checkpoint arithmetic bounds. pull_okB_withJ
proves journal independence so the concrete readiness check is closed.

Stop corollaries consume merged Stop summaries and full Jrnl accounting worlds;
no generated stop body is re-derived. The write-off summary covers generated
L936, which was not supplied by the merged summaries.

G28 remains OPEN: generated requestWithdraw uses unsigned checked addition for
a Solidity signed compound assignment. Requests have current delta zero;
full next-start signed adjustment coverage is not claimed.

CE-INTEREST-2 obtains NAV from generated getContractValue on the actual closing
pre-state and proves its independent commitment and all named stop-domain
facts. It does not replay its own preceding start. The separate Episode replay
establishes non-vacuity of normal cash composition, not a historical start for
this override witness. Existing Forge evidence and patch are in FINDINGS.md;
this mission does not validate patched Solidity.

Explicitly OPEN: combined loss+override, APR0+override, APR0+close, loss+APR0;
borrower-default-catching values; full signed-request coverage across G28;
automatic wiring/scope preservation through arbitrary episodes; derivation of
A-M5-1 for every successful source adjustment; independent exact-commit
source/spec/proof review and broader differential acceptance. General minted
composition is conditional; the concrete non-vacuity replay is cash.

## M5 build

Targeted clean-checkout build in ~/work/m5-2-sol:
`lake build ParetoCreditVault.Audit.Verity.Source.AxiomsTrack.Interest`,
exit 0, 1337 jobs. All 67 axiom entries are foundational-only.
Full-library clean Spark build at
`9af2bf413e31ad1b821bba284e95a480cc3bd606`: exit 0, 1456 jobs, 405.801 s.
Zero sorry warnings/error lines; all 67 Interest track entries use only
propext, Classical.choice and Quot.sound. Receipt:
`audit/receipts/mission-M5-9af2bf4-build.json`. Log SHA256:
`d6bb1b403c3f24a79341667ad9acef77728965ba7865b080ed75a638d677a106`.
The receipt/documentation follow-up has identical Lean source and dependency pins.
Historical receipt `mission-M5-8f11705-build.json` certifies the superseded
version that extended the shared predicate; it does not certify this correction.

## Build table

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| 15 | `ParetoCreditVault` (full library incl. `Source/Interest1` of `1c91d1c`, kernel `startEpoch` `decide`) | `1c91d1c` | `6c91944e` | none (durable job SIGTERM at 17:40Z deadline; lean RSS ~21 GiB for 38 min on `Interest1.lean`; no olean, no `exit` file; predecessor 5bbe0652 TurnComplete with no new SHA) | none |
| 16 | `ParetoCreditVault` (full library; `Interest1` without full-`startEpoch` kernel `decide`) | `5bbc01f` | `2bbe59e2` | 1 (6 s; `Interest1.lean:285/294/302`: `failed to synthesize Decidable (Spec.CorrectEpochInterest ...)`; every other module and 17/17 `#check_contract` replayed; dirty=1 from untracked `.paloma`) | `dgx-source-lib-build-5bbc01f-failed.json` |
| 17 | `ParetoCreditVault` (same; `CorrectEpochInterest` via `expected_w*` `decide` on `startEpochExpectedInterest` plus `rfl` on the cleared adjustment) | `d5ae666` | `7164a369` | 0 (5 s replay, 17:44:59Z-17:45:04Z; 1254 jobs; `Source/Interest1` 1.9 s; `Source/Axioms` 1.7 s; 17/17 `#check_contract`; Interest1 faithful theorems on `propext` only, start-formula theorems axiom-free; no error; clean tree `dirty=0`; launched by mission beee9c9c, durable job 7164a369, runner pid 405653; `pid`/`meta`/`log`/`exit` under `.paloma/17-lib-interest1-d5ae666`) | `dgx-source-lib-build-d5ae666.json` |
