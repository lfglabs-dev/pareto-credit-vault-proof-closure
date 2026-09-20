# Mission brief: Gate-1 parity on the generated model

Goal: the 16 Gate-1 infrastructure lemmas of the closure are machine-checked
against the `verity_contract`-generated model only, the hand-written Verity
world is deleted, and one Spark build with a persisted PID/log/exit receipt
validates the tree without it. This is an infrastructure track: no lemma
claims any of the seven properties, which stay OPEN. Predecessor briefs:
`audit/briefs/closure-source-model.md` (translation),
`audit/briefs/closure-source-model-builds.md` (build route, pin policy,
build table).

## What the hand-written world was

`ParetoCreditVault/Audit/Verity/{World,Tokens,Strategy,CreditVault,EpochVariant,Gate1}.lean`
(1290 lines): a hand-written Verity world (`enter`/`commit` call adapter,
`tryExternal`, hand-laid slots such as `strategyLastAprSlot`), hand-written
bodies of the APR setters, the finalize/claim slices and the caught self-call
of `startEpoch`, and the 16 Gate-1 lemmas over those bodies (`audit/GATE1.md`,
Spark receipt `dgx-gate1-verity-modules-build.json` at `d7b0cdc`). Nothing
outside that chain imported it: `Audit/Common/{Calls,Arithmetic}.lean` (the
call/arithmetic infrastructure lemmas inspected by
`InfrastructureInspection`) and `Audit/Spec/` are kept, and the generated
model under `Audit/Verity/Source/` never imported the hand-written modules.

## Parity table

Each lemma keeps its Gate-1 name and hypothesis shape. Differences are the
generated storage lenses (solc 0.8.10 slots), the executable call context
`ctx` on bodies that make external calls, custom-error strings instead of the
hand-written reason constants, and the macro's lowering of external hops
(`Contract.hopCallView` for the bound strategy, `Contract.tryWith
(Contract.selfCall ..)` for `try this.f()`). Axioms are the
`#print axioms` lines of `Source/Axioms.lean` in the build 08 log
(`output/builds/08-lib-receipt-b59551a/log`, job `f2277b12`, clean tree
`b59551a`); the same lines appear in build 07 (job `654cb38e`).

| # | lemma | hand-written statement (deleted `Gate1.lean`) | generated-model statement (`Source/`) | module | axioms (build 08) |
|---|---|---|---|---|---|
| 1 | `live_getApr_reads_lastApr` | `Strategy.getApr s = success (s.readSlot strategyLastAprSlot) s` (by `rfl`) | `IdleCreditVault.getApr s = success (s.readSlot lastAprSlot) s`, `lastAprSlot = 206` (generated lens) | `Gate1Parity.lean:48` | propext |
| 2 | `live_cdo__getStrategyApr_is_external_getApr` | `CreditVault._getStrategyApr s = success value (commit s after)` given `Strategy.getApr (enter strategy s) = success value after` (hand-written `enter`/`commit` adapter) | `Cdo.IdleCDOCreditVault._getStrategyApr s = success (s.storageWords (.contractSlot strategy.toNat 206)) { s with returndata := [] }` given `s.thisAddress ≠ strategy`, `strategy = s.readAddrSlot 212`; the hop is `Contract.hopCallView` (Verity `6cbcbd51`) | `Gate1ParityCdo.lean:60` | propext |
| 3 | `setApr_rejected_caller` | `Strategy.setApr apr s = revert notAllowed s` with CDO set, sender ≠ CDO, sender ≠ manager | same hypotheses on slots 205/208; reason is the custom error string `"NotAllowed()"` | `Gate1Parity.lean:53` | propext, Quot.sound |
| 4 | `setApr_rejected_caller_rolls_back` | lemma 3 under `Contract.run` | same | `Gate1Parity.lean:62` | propext, Quot.sound |
| 5 | `setApr_above_cap` | `Strategy.setApr apr s = revert notAllowed s` with CDO unset, cap ≠ 0, cap < apr | same hypotheses on slots 205/221; reason `"NotAllowed()"` | `Gate1Parity.lean:70` | propext, Quot.sound |
| 6 | `setApr_above_cap_rolls_back` | lemma 5 under `Contract.run` | same | `Gate1Parity.lean:79` | propext, Quot.sound |
| 7 | `setAprs_auth_failure_rolls_back_unscaled` | `(Strategy.setAprs u a).run s = revert notAllowed s` (the `unscaledApr` write is rolled back) | same; the inner write is `writeSlot 217` | `Gate1Parity.lean:93` | propext, Quot.sound |
| 8 | `setAprsWithBuffer_zero_duration_uses_unscaled` | `(Strategy.setAprsWithBuffer u 0 b).run s = success () ((s.writeSlot unscaledApr u).writeSlot lastApr u)` with CDO unset and cap = 0 | same conclusion with slots 217 then 206 | `Gate1Parity.lean:107` | propext, Quot.sound |
| 9 | `setMaxApr_rejected_caller_rolls_back` | `(Strategy.setMaxApr m).run s = revert ownableUnauthorized s` for sender ≠ owner | same on slot 51; reason `"Ownable: caller is not the owner"` (OZ 4.9 string revert) | `Gate1Parity.lean:125` | propext |
| 10 | `late_transfer_failure_rolls_back_world` | `(bind first k).run s = revert reason s` from `first s = success () middle`, `k () middle = revert reason attempted` (via `Calls.late_failure`) | identical statement, proved directly from `Contract.run`/`bind` | `Gate1Parity.lean:132` | propext |
| 11 | `finalizeDefaultRecovery_late_transfer_rolls_back` | `(Strategy.finalizeDefaultRecovery amt src).run s = revert reason s` from the unrun body reverting | same with the executable call context `ctx` as first argument | `Gate1Parity.lean:143` | propext, Classical.choice, Quot.sound |
| 12 | `finalizeDefault_failure_rolls_back` | `(EpochVariant.finalizeDefault amt src).run s = revert reason s` | same with `ctx` | `Gate1ParityEpoch.lean:35` | propext, Classical.choice, Quot.sound |
| 13 | `claimWithdrawRequest_failure_rolls_back` | `(Strategy.claimWithdrawRequest user).run s = revert reason s` | same with `ctx` | `Gate1Parity.lean:154` | propext, Classical.choice, Quot.sound |
| 14 | `caught_self_call_starts_at_pre_call_snapshot` | `tryExternal this (sendFundsToBorrower amt) onSuccess onFailure s = onFailure reason s` from the hop reverting at `enter this s` | `Contract.tryWith (Contract.selfCall (sendFundsToBorrower ctx amt)) onSuccess onFailure s = onFailure reason s` from the body reverting at `selfEntry s` (sender := this, value 0, returndata []) | `Gate1ParityEpoch.lean:46` | propext, Classical.choice, Quot.sound |
| 15 | `sendFunds_success_body_failure_is_not_caught` | `(tryExternal ... ).run s = revert reason s` from a successful hop and a reverting success body | same over `Contract.tryWith (Contract.selfCall ...)`, success stated on the run self-call | `Gate1ParityEpoch.lean:62` | propext, Classical.choice, Quot.sound |
| 16 | `trySendFundsToBorrower_failed_call_keeps_outer_snapshot_as_catch_start` | `EpochVariant.trySendFundsToBorrower amt onSuccess s = (catch body) s` for the hand-written combinator | the generated inline lowering `Contract.tryWith (Contract.selfCall (sendFundsToBorrower ctx amt)) (then-block) (catch-block) s = (catch-block) s` with the source then/catch blocks spelled out (`_startEpochProgrammableBorrower`; `_transferUnderlyings`, `_strategyReserveDefaultRecovery`, `_handleBorrowerDefault`) | `Gate1ParityEpoch16.lean:33` | propext, Classical.choice, Quot.sound |

The mutation witness `MutationWitness.virtualPriceAux_floor_witness` (M2)
also lists only `propext, Classical.choice, Quot.sound`. No lemma uses
`sorry`, `admit`, `native_decide` or a project axiom
(`grep -rn "sorry\|admit\|native_decide\|axiom" ParetoCreditVault --include=*.lean`
matches only the `#print axioms` lines of `Source/Axioms.lean` and
`InfrastructureTrust.lean`).

## Deletion

The six hand-written modules are deleted at `a18c942` (Spark build 09,
job `dccf6931`, exit 0, receipt `dgx-source-lib-build-a18c942.json`;
runner pid 68901, `output/builds/09-lib-no-handwritten-a18c942` of mission
501c5af0). `lakefile.lean` is unchanged: the `ParetoCreditVault`
library still globs `.submodules ParetoCreditVault.Audit.Verity`, which now
contains only `Source/`. The doc comments of `Source/Gate1Parity.lean` and
`Source/Gate1ParityEpoch.lean` that described lemma 2 as blocked or pointed at
`Gate1.lean` were rewritten (comment-only edits). `audit/GATE1.md` is kept as
history with a superseded note; `audit/source-map.yaml` and
`scripts/update_source_map.py` drop the "hand-written slice retained until
parity" status.

Caveat carried over, not a blocker for the deletion: G24 (`hopCall`/
`hopCallView` namespace only the `.slot` channel; `.addr`, mapping and
transient channels stay global). Lemma 2 reads the callee's `lastApr` through
the namespaced `.slot` channel and the other 15 lemmas do not cross a hop, so
none of the 16 statements depends on the aliasing; any future combined-world
lemma that reads an address or mapping across a hop must report G24.

## Verity `main` after the pin

Verity #2436 (`58c7354f`, merged 2026-09-20T02:30Z) closes G8 (`if` without
`else`), G10 (mutable monadic binds), G11 (sorry-free view frames) and G14
(tuple destructuring of linked/typed calls). It is not pinned in this slice:
the pin policy bumps one thing per build so a failure has one cause, and this
slice's single build must validate the deletion. The bump is the next
build-track item; after it, the `else pure ()`, `let t ← e; x := t`, dropped
`view` markers and two-value `tryExternalCall` workarounds recorded in
`audit/VERITY-GAPS.md` can be removed one contract at a time.

## Build table

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| 09 | `ParetoCreditVault` (full library, hand-written world deleted) | `a18c942` (clean tree; generated model identical to `d8789c1`) | `dccf6931` | 0 (34 min; 1257 Lake jobs, six fewer than build 08; CDO 236 s, strategy 442 s, epoch variant 1090 s; 17/17 `#check_contract`; 16 lemmas + witness with `propext`/`Quot.sound`/`Classical.choice` only, lemma 2 `propext`; no hand-written module in the log; only the pre-existing `Gate1Parity.lean` unused-simp-arg warnings) | `dgx-source-lib-build-a18c942.json` |
