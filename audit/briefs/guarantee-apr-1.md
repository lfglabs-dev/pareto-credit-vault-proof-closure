# Mission brief: APR-1 on the generated model

Goal: a labeled APR-1 counterexample on the `verity_contract`-generated model
(`ParetoCreditVault/Audit/Verity/Source/`, Verity pin `6cbcbd51`) plus a
theorem under assumption A7, with one Spark build (PID/log/exit receipt) and
no `sorry`/`admit`/`native_decide`/project axiom. Delivery plan fixed by the
client (answer 7, 2026-09-18, `audit/guarantees.yaml`): counterexample on
the pinned source (primary; the strategy setters lack a running-epoch guard)
plus a theorem under A7 (no strategy APR setter call while an epoch runs);
the client intends to add the guard in a future upgrade.

## Owner statement (`audit/guarantees.yaml`, APR-1)

> Once epoch starts, APR inputs USED for calculations stay fixed; next-epoch
> updates cannot alter running-epoch interest. Include all relevant strategy
> setters/readers, not only cached expected interest. Prior pin setters
> lacked running-epoch guard: recheck and replay FIRST. Do not assume
> managers refrain from permitted calls then claim enforced lock. Any
> no-in-epoch-update assumption visible, original counterexample retained.

Independent predicate: `Spec.CurrentEpochAprStability step epochRunning
aprUsedForCalculations` (`Audit/Spec/Predicates.lean`).

## APR surface in the pinned source (idle-tranches `54502d1`)

| item | where | generated model |
|---|---|---|
| APR word | `IdleCreditVault.lastApr` (slot 206) | `Strategy.IdleCreditVault.lastApr` |
| live reader | `IdleCreditVault.getApr` L179-181 | Gate-1 lemma 1: returns slot 206 |
| CDO reader | `IdleCDOCreditVault._getStrategyApr` L610-612 | Gate-1 lemma 2: `hopCallView strategy getApr`, reads the strategy's namespaced slot 206 |
| calculations | `IdleCDOEpochVariant._calcInterest` L800-802 (through `_getStrategyApr`), used by `startEpoch` L260-263 (`expectedEpochInterest`), `depositDuringEpoch` L691-697 (mid-epoch interest, adds to `expectedEpochInterest`), `_calcInterestWithdrawRequest` L865/L875 (withdraw-request interest) | same call graph in `Cdo/IdleCDOEpochVariant.lean` |
| setters (only writers of slot 206) | `setApr` L225-235 (`msg.sender ∈ {idleCDO, manager}` when the CDO is set; cap check; NO `isEpochRunning` check), `setAprs` L206-210 and `setAprsWithBuffer` L217-220 (both end in `setApr`) | `setStorage lastApr` appears once in `Strategy/IdleCreditVault.lean` (inside `setApr`); `setAprs`/`setAprsWithBuffer` call `setApr` |
| cap setter | `setMaxApr` L198-200 (`onlyOwner`), writes slot 221 only | `owner_setMaxApr_run` |
| CDO-side setter | `_setScaledApr` L544-546 → `setAprsWithBuffer` as `idleCDO`; called from `_stopEpoch` L469-471, `stopEpochWithDuration`, `finalizeDefault` L224 — never while an epoch runs | `Cdo/IdleCDOEpochVariant.lean` lines 414-418, 959, 1009, 666 |
| cached input | `expectedEpochInterest` (slot 289), set at `startEpoch` and consumed at `_stopEpoch` | not the only input: `depositDuringEpoch` and `_calcInterestWithdrawRequest` read the live APR mid-epoch |

The strategy can read the CDO's running flag (`_cdoIsEpochRunning`, an
`IIdleCDOEpochVariant` view) but none of the setters does. Replaying the
prior finding on the pinned source: `setApr`/`setAprs`/`setAprsWithBuffer`
have no running-epoch guard (confirmed, L225-235).

## Result 1: primary counterexample (`Source/Apr1.lean`)

Observations: `epochRunning s` := the CDO's `isEpochRunning` word (slot
286) read from the strategy's world through the CDO's namespaced
`contractSlot` channel at the `idleCDO` address is nonzero;
`aprUsed s` := the strategy's `lastApr` word (justified by lemmas 1 and 2
and the `_calcInterest` call graph above). Step: the generated `setApr`
(successful runs).

| name | statement |
|---|---|
| `manager_setApr_writes_lastApr` | symbolic: for every state with the CDO set, the manager as caller and the cap disabled, `(setApr apr).run s = success () (s.writeSlot 206 apr)` |
| `manager_can_move_apr_while_epoch_runs` | symbolic: under the same hypotheses and `epochRunning s`, there is a successor state with a different `aprUsed` |
| `ce_epoch_running`, `ce_manager_setApr_moves_apr`, `ce_exists_move` | concrete state (`ceState`: CDO at 7 with `isEpochRunning = 1`, manager 9 calling, `lastApr = 1000`, `maxApr = 0`): `setApr 5000` succeeds and `aprUsed` moves 1000 → 5000 (kernel `decide`) |
| `apr1_stability_refuted` | `¬ Spec.CurrentEpochAprStability stepSetApr epochRunning aprUsed` |

The counterexample transfers to the pinned Solidity verbatim (L225-235 has
no `isEpochRunning` read). Consequence on the running epoch: a manager
`setApr`/`setAprs` after `startEpoch` changes the interest computed by
`depositDuringEpoch` (L691-697) and `_calcInterestWithdrawRequest`
(L865/L875) for the rest of the epoch, while `expectedEpochInterest` keeps
the start-of-epoch value; the two are therefore computed with different APRs.

## Result 2: theorem under A7

`A7Step` (inductive) lists the strategy transitions on the APR surface that
A7 leaves possible while an epoch runs:

| constructor | transition | frame fact used |
|---|---|---|
| `setAprByOther` | `setApr` by a caller that is neither the CDO nor the manager | Gate-1 lemma 4 (`Contract.run` restores the state) |
| `setAprsByOther` | `setAprs` by such a caller | Gate-1 lemma 7 |
| `getAprView` | the live reader | Gate-1 lemma 1 |
| `setMaxAprByOwner` | `setMaxApr` by the owner | `owner_setMaxApr_run`: writes slot 221 only |
| `setManagerByOwner` | `setManager` by the owner | `owner_setManager_run`: writes the `manager` address slot only |
| `setCanTransferByManager` | `setCanTransfer(false)` by the manager | `manager_setCanTransfer_run`: writes slot 214 only |

`apr_used_stable_under_A7 : Spec.CurrentEpochAprStability A7Step
epochRunning aprUsed`. The theorem is a named-assumption result: A7 is
encoded as the absence of the four setter calls by their authorized callers
from the step relation; the `setMaxApr` clause of A7 is shown unnecessary for
the reader-side statement (the cap write cannot move `lastApr`). Not in
`A7Step` (next slice): `setAprsWithBuffer` by an unauthorized caller (no
Gate-1 rollback lemma yet), the CDO-initiated strategy calls of a running
epoch (`requestWithdraw`, `requestInstantWithdraw`, `claimWithdrawRequest`,
`claimInstantWithdrawRequest`, `mintStrategyTokens`, `deposit`, ...), whose
frame lemmas need the hop and mapping-write machinery, and a write-set
theorem on the generated compilation model (`IdleCreditVault.spec`).

## Result 3 (Verity PR #2441 pin `d16df159`, 2026-09-23): A7 theorem extended

Client direction (2026-09-23): "initially prove the APR stays fixed assuming
no APR setter is called during a running epoch". Two of the next-slice items
above are delivered in `Source/Apr1.lean`:

- `setAprsWithBuffer_rejected_caller_rolls_back` (T1, all states): a
  `setAprsWithBuffer` by a caller that is neither the CDO nor the manager
  reverts on every path (zero duration: inner `setApr` rejects; nonzero
  duration: a checked-arithmetic panic or the inner rejection), so
  `Contract.run` restores the pre-state, including the preceding
  `unscaledApr` write. `A7Step` gains the constructor
  `setAprsWithBufferByOther` and `apr_used_stable_under_A7` covers it.
- Writer surface of `lastApr` (T4, build-time `#guard` over the generated
  `IdleCreditVault.spec`, the compilation model the macro elaborates from
  the same source as the executable bodies): the only bodies that write the
  `lastApr` field are `setApr` / `internal_setApr`
  (`stmtListWrittenFields`, nested bodies and `unsafeYul` write sets
  included); the only bodies that name `setApr` are `setAprs`,
  `setAprsWithBuffer` and their internal twins; no body writes a computed
  storage word (`setStorageWord`) or contains raw Yul. So every strategy
  entry point other than the three setters, including the CDO-initiated
  calls of a running epoch, leaves the APR used for calculations unchanged.

Reading: under A7 (no APR setter called during a running epoch) the APR used
for calculations is fixed for the epoch: T1 for the listed `A7Step`
transitions, T4 (structural, not a kernel theorem over execution) for the
rest of the strategy surface. The counterexample CE-APR-1 stays primary.
Still open: a kernel theorem over the execution of every entry point (the
T4 write-set fact lifted through the compilation-model bridge).

## Status

APR-1: OPEN, delivered as planned: machine-checked primary COUNTEREXAMPLE on
the generated model (the manager's `setApr` moves the APR used for
calculations during a running epoch; the pinned setters have no
running-epoch guard) plus a machine-checked THEOREM under A7 over the
explicit `A7Step` surface. The no-in-epoch-update assumption is visible as
A7 in `audit/assumptions.yaml` and as the definition of `A7Step`.
Machine-checked: Spark build 14 on the clean tree `0555927` (job `91f4ab9f`,
exit 0, receipt `audit/receipts/dgx-source-lib-build-0555927.json`) builds
the full library with `Source/Apr1` and prints the axiom lines of
`manager_setApr_writes_lastApr`, `manager_can_move_apr_while_epoch_runs`,
`ce_epoch_running`, `ce_manager_setApr_moves_apr`, `ce_exists_move`,
`apr1_stability_refuted`, `owner_setMaxApr_run`, `owner_setManager_run`,
`manager_setCanTransfer_run` and `apr_used_stable_under_A7` as `propext` /
`propext, Quot.sound` only (no `sorryAx`, no `Lean.ofReduceBool`, no project
axiom).

## Solidity replay (`tests/solidity/`, head `6fc5bd2`)

CE-APR-1 is replayed on the **pinned Solidity** (`reference/solidity`,
idle-tranches `54502d16`) behind the `TestProxy` deployment fixture, with the
pinned build profile (forge 1.8.3, solc 0.8.10, evm `london`, optimizer
runs 1):

| test (`Apr1Counterexample.t.sol`) | clause replayed |
|---|---|
| `test_CE_APR_1_managerMovesAprWhileEpochRunning` | the manager's `setApr` moves `lastApr` while `isEpochRunning = 1` |
| `test_CE_APR_1_setAprsAlsoMovesAprWhileEpochRunning` | same through `setAprs` |
| `test_CE_APR_1_onlyTheRunningEpochGuardIsMissing` | the other setter guards hold; only the running-epoch guard is absent |
| `test_CE_APR_1_midEpochAprChangesDepositDuringEpochInterest` | the moved APR changes `depositDuringEpoch` interest |
| `test_CE_APR_1_midEpochAprChangesWithdrawRequestInterest` | the moved APR changes withdraw-request interest |
| `test_CE_APR_1_cachedExpectedInterestDivergesFromLiveApr` | cached expected interest diverges from the live APR |

Run at `6fc5bd2`: `forge test --root . --match-path 'tests/solidity/*.t.sol' -vvv`
— 12/12 pass (6 here, 6 for CLAIM-1), 0 failed, exit 0; log
`tests/solidity/forge-test-run.log`, receipt
`audit/receipts/local-forge-replay-6fc5bd2.json`, recorded in
`audit/artifacts.lock.json` (`solidity_test_replay`).

The replay corroborates the counterexample on the real source; it does not
extend `A7Step` and discharges no OPEN obligation.

## Build table

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| 12 | `ParetoCreditVault` (full library incl. `Source/Apr1`) | `b1f469a` | `223fbba9` | 1 (34 min; `Source/Apr1.lean:221-244`: the six `cases` alternatives of `apr_used_stable_under_A7` named one binder too many, the pre-state `s` being an index of `A7Step` that `cases` unifies away; the counterexample section and the three frame lemmas elaborated; every other module green) | `dgx-source-lib-build-b1f469a-failed.json` |
| 13 | `ParetoCreditVault` (same; `s` made a parameter of `A7Step`, case bodies rewritten through `aprUsed_after_of_run`) | `2de8d5f` | `a036ac5a` | 1 (34 min; `Source/Apr1.lean:191`/`:199`: a binder named `slot`, a token of the contract DSL, does not parse, leaving `aprUsed_writeSlot_other`/`aprUsed_writeAddrSlot` undefined at lines 257/260/264; every other module and 17/17 `#check_contract` green) | `dgx-source-lib-build-2de8d5f-failed.json` |
| 14 | `ParetoCreditVault` (same; binder renamed `n`) | `0555927` | `91f4ab9f` | 0 (34 min, 08:13Z-08:47Z; 1260 jobs; CDO 236 s, strategy 441 s, epoch variant 1090 s; `Source/Apr1` 1.2 s; 17/17 `#check_contract`; 38 axiom lines, `propext`/`Quot.sound`/`Classical.choice` only, the ten `Apr1` declarations on `propext` or `propext, Quot.sound`; no error, only unused-simp-arg linter warnings; clean tree `dirty=0`; launched by mission 501c5af0, durable job bb9e8117, runner pid 77058; `pid`/`meta`/`log`/`exit` under `output/builds/14-lib-apr1-0555927` of missions 501c5af0 and e0c519ad) | `dgx-source-lib-build-0555927.json` |
| 30 | `ParetoCreditVault` (full library at Verity PR #2441 head `220fefea` (Lean tree of `b51e5b72`); revised PRICE-1 / extended APR-1, `HopWitness`) | branch `verity-pin/pr2441-hop-fidelity` | manual Spark run `~/work/pareto-pr2441-b51e5b72` | 0 (2086 s, 1267 jobs, 17/17 `#check_contract`, 0 `sorry`; incremental rebuild after the `HopWitness` axiom lines exit 0; 67 axiom lines, `propext`/`Quot.sound`/`Classical.choice` only) | `spark-pr2441-b51e5b72-build.json` |
| 31 | `ParetoCreditVault` (clean clone, Verity main merge `3e08b8dc`) | `decf48a` | manual Spark run `~/work/pareto-main-3e08b8dc-decf48a`, runner pid 2672147, lake pid 2672781 | 0 (2088 s, 1267 jobs, 17/17 `#check_contract`, 0 `sorry`, 67 axiom lines `propext`/`Quot.sound`/`Classical.choice` only) | `spark-main-3e08b8dc-build.json` |
