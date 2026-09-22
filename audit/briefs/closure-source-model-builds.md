# Mission brief: build track for the verity_contract source model

Goal: keep the three Pareto Credit Vault `verity_contract` translations
(`IdleCDOCreditVault`, `IdleCDOEpochVariant`, `IdleCreditVault`; Solidity pin
Idle-Labs/idle-tranches `54502d162e58fef706e7c3dfd24e59c442ae5576`) building on
the DGX Spark against Verity `main`, one Spark Lean build at a time, with a
persisted PID/log/exit for every build and a receipt in `audit/receipts/`.
This is a build track, not a proof track: all seven properties stay OPEN.
Predecessor brief: `audit/briefs/closure-source-model.md` (translation and
Gate-1 parity); gaps: `audit/VERITY-GAPS.md`.

## Build route

- The mission workspace has no local Lean toolchain
  (`SANDBOXED_COMPUTE_POLICY=remote_required`; the `lake` shim exits 127 when
  the real binary is absent). Every Lean build is a `remote-lean-build lake
  build ...` job on the fleet node `dgx-spark`, launched from a private clone
  with a private `.lake` under `/workspaces/mission-<id>/closure`.
- Runner: `output/builds/run.sh <label> build <targets>` in the mission
  workspace, executed as a durable job. Mission workspaces roll over between
  sessions (40e836db → 501c5af0, same container); the runner is recreated
  verbatim in the new workspace and finished build directories (`pid`, `meta`,
  `log`, `exit`, plus an `origin` line) are copied across so every receipt in
  the table stays backed by a persisted PID/log/exit. It refuses to start while another
  build of the mission is live, records `pid`, `meta` (commit, dirty count,
  argv, start/finish, exit) and the full `log`, and writes `exit` last. The
  `remote-lean-build` state file (minus the capability token) is copied to
  `audit/receipts/dgx-source-<label>-<sha>[-failed].json`.
- Source mode is `overlay`: uncommitted `.lean` edits ship on top of `HEAD`
  and the receipt names `HEAD`. Every build in the table below was launched
  from a clean tree (`dirty=0`), so the receipt commit is the built tree.
- Full-library cost with dependencies cached: CDO ~250 s, strategy ~460 s,
  epoch variant ~1090 s, ~30 min end to end. The first job after a Verity pin
  bump also rebuilds Mathlib and Verity (~40 min).

## Verity pin policy

Pin Verity `main` commits only, never a PR head. Bump when a merged fix closes
a gap in `audit/VERITY-GAPS.md`; record commit, tree and the reason in
`audit/artifacts.lock.json` and keep `lakefile.lean` / `lake-manifest.json`
(`rev` and `inputRev`) identical.

| pin | date | why |
|-----|------|-----|
| `8db0749759d5af733550429334c7d8ed2803a896` | 2026-09-19 09:00Z | G3 fix #2425 (`selfCall f(args)`), Int256 sign-bit lemmas without `native_decide` |
| `bfe9fb3497b5552c50cb1eac24315dc5ac96482e` | 2026-09-19 13:55Z | G2 fix #2432 (executable hashed nested/struct mappings, `Contracts.structMemberAt` / `structMember2At` / `mappingChainSlot`); three commits after the previous pin, Verity's own `lake-manifest.json` untouched |
| `6cbcbd515e6500172f4b9832b7f0ff047e2015ff` | 2026-09-19 16:33Z | G1 fix #2430 (`Contract.hopCall` / `hopCallView`: bound `linked_contracts` calls execute the callee body); one commit after the previous pin, Verity's own `lake-manifest.json` untouched. Needs the G23 interface split in the epoch variant; exposes G24 (global `.addr`/mapping channels across hops) |

G1 fix PR #2430 merged 2026-09-19T16:33Z as `6cbcbd51` and pinned; Gate-1
parity lemma 2 is restated on the generated model in `Source/Gate1ParityCdo.lean`.

## Status (build track through 2026-09-21; builds 01-29)

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| prev | `ParetoCreditVault` (full library) | `a83eccc` (pin `8db07497`) | `095592a8` | 0 | `dgx-source-lib-build-a83eccc.json` |
| 01 | `ParetoCreditVault` (full library) | `bbce2e1` (pin `bfe9fb34`) | `65192c17` | 0 (30 min; CDO 252 s, strategy 461 s, epoch variant 1083 s; 17/17 `#check_contract`; axioms clean) | `dgx-source-lib-build-bbce2e1.json` |
| 02 | `ParetoCreditVault` (full library) | `5d6ccfd` (= `64aa846` Lean tree + build 01 receipts; nested receipt maps as `Address → Uint256 → Uint256`) | `821e9fcf` | 0 (30.5 min; CDO 253 s, strategy 462 s, epoch variant 1084 s; 17/17 `#check_contract`; axioms clean; one unused-simp-arg linter warning at `Gate1Parity.lean:59`) | `dgx-source-lib-build-5d6ccfd.json` |
| 03 | `ParetoCreditVault` (full library) | `c9bf107` (build 02 receipt commit; Lean tree identical to `5d6ccfd`) | `2a91c96e` | 0 (33 min incl. a Mathlib/Verity dependency rebuild; CDO 252 s, strategy 462 s, epoch variant 1087 s; 17/17 `#check_contract`; axioms clean; same `Gate1Parity.lean:59` linter warning) | `dgx-source-lib-build-c9bf107.json` |
| 04 | `ParetoCreditVault` (full library) | `c9bf107` (same tree, re-run from mission 24c0f21b's own clone; Verity `main` moved to `6cbcbd51` = G1 fix #2430 on 2026-09-19T16:33Z, not yet pinned) | `2fc2935d` | 0 (34 min incl. the dependency rebuild; CDO 252 s, strategy 462 s, epoch variant 1084 s; 17/17 `#check_contract`; axioms clean; same `Gate1Parity.lean:59` linter warning) | `dgx-source-lib-build-c9bf107-b04.json` |
| 05 | `ParetoCreditVault` (full library) | overlay on `ca6e03a` (dirty=10): Verity pin `6cbcbd51`, G23 interface split, parent `IIdleCDOStrategy` binding, `Gate1ParityCdo.lean`, probes | `d3815de1` | 1 (34 min; all contract modules, the 15 earlier parity lemmas, MutationWitness, Probe and 17/17 `#check_contract` green on the new pin — CDO 236 s, strategy 441 s, epoch variant 1089 s; the only failure is the helper lemma `hopCallView_getApr`, `Gate1ParityCdo.lean:41`, `simp` unfolded `enterHop` before the `getApr` rewrite) | `dgx-source-lib-build-ca6e03a-pin-6cbcbd51-overlay-failed.json` |
| 06 | `ParetoCreditVault.Audit.Verity.Source.Gate1ParityCdo` (targeted) | overlay on `ca6e03a` (dirty=11): build 05 tree with the lemma proof fixed (`rw` the entry-state read first, then `rfl`) and one more probe | `8cfbb0d1` | 0 (16 min; lemma 2 green; two `unreachable tactic` linter warnings from a fallback branch removed before the commit) | `dgx-source-gate1cdo-build-ca6e03a-pin-6cbcbd51-overlay.json` |
| 07 | `ParetoCreditVault` (full library) | `d8789c1` (pin `6cbcbd51`; clean tree = build 06 overlay minus the unreachable fallback tactic) | `654cb38e` | 0 (34 min; CDO 237 s, strategy 441 s, epoch variant 1088 s; 17/17 `#check_contract`; axioms clean incl. lemma 2 (`propext` only); linter warnings only in `Gate1Parity.lean` (unused simp args at lines 59/76/103/121/128, pre-existing)) | `dgx-source-lib-build-d8789c1.json` |
| 08 | `ParetoCreditVault` (full library) | `b59551a` (build 07 receipt commit; Lean tree identical to `d8789c1`, pin `6cbcbd51`) | `f2277b12` | 0 (34 min; CDO 236 s, strategy 442 s, epoch variant 1088 s; 17/17 `#check_contract`; axioms clean incl. lemma 2 (`propext` only); linter warnings only the pre-existing `Gate1Parity.lean` unused simp args) | `dgx-source-lib-build-b59551a.json` |
| 09 | `ParetoCreditVault` (full library) | `a18c942` (hand-written Verity world deleted; generated model identical to `d8789c1`; brief `closure-gate1-parity.md`) | `dccf6931` | 0 (34 min; 1257 jobs; CDO 236 s, strategy 442 s, epoch variant 1090 s; 17/17 `#check_contract`; axioms clean incl. lemma 2) | `dgx-source-lib-build-a18c942.json` |
| 10 | `ParetoCreditVault` (full library incl. `Spec/PriceArithmetic`, `Source/Price1`) | `cfa573e` (PRICE-1) | `2761f67d` | 1 (34 min; parse error `Source/Price1.lean:136`, a `cases` alternative named `revert`) | `dgx-source-lib-build-cfa573e-failed.json` |
| 11 | `ParetoCreditVault` (same, fixed) | `b9344ff` (PRICE-1) | `9ce49f65` | 0 (34 min; 1259 jobs; 17/17 `#check_contract`; 28 axiom lines clean) | `dgx-source-lib-build-b9344ff.json` |
| 12 | `ParetoCreditVault` (full library incl. `Source/Apr1`) | `b1f469a` (APR-1) | `223fbba9` | 1 (34 min; `Source/Apr1.lean:221-244`, `cases` binder count in `apr_used_stable_under_A7`; every other module green) | `dgx-source-lib-build-b1f469a-failed.json` |
| 13 | `ParetoCreditVault` (full library incl. `Source/Apr1`, cases-binder fix) | `2de8d5f` (APR-1) | `a036ac5a` | 1 (34 min; `Source/Apr1.lean:191`/`:199` binder named `slot`, a DSL token) | `dgx-source-lib-build-2de8d5f-failed.json` |
| 14 | `ParetoCreditVault` (full library incl. `Source/Apr1`, binder renamed `n`) | `0555927` (APR-1) | `91f4ab9f` | 0 (34 min, 08:13Z-08:47Z; 1260 jobs; CDO 236 s, strategy 441 s, epoch variant 1090 s; `Source/Apr1` 1.2 s; 17/17 `#check_contract`; 38 axiom lines, `propext`/`Quot.sound`/`Classical.choice` only, the ten `Apr1` declarations on `propext` or `propext, Quot.sound`; no error, only unused-simp-arg linter warnings; clean tree `dirty=0`; launched by mission 501c5af0, durable job bb9e8117, runner pid 77058; `pid`/`meta`/`log`/`exit` under `output/builds/14-lib-apr1-0555927` of missions 501c5af0 and e0c519ad) | `dgx-source-lib-build-0555927.json` |
| 15 | `ParetoCreditVault` (full library incl. `Source/Interest1` of `1c91d1c`, kernel `startEpoch` `decide`) | `1c91d1c` (INTEREST-1) | `6c91944e` | none (durable job SIGTERM at 17:40Z deadline; lean RSS ~21 GiB for 38 min on `Interest1.lean`; no olean, no `exit` file) | none |
| 16 | `ParetoCreditVault` (full library; `Interest1` without full-`startEpoch` kernel `decide`) | `5bbc01f` (INTEREST-1) | `2bbe59e2` | 1 (6 s; `Interest1.lean:285/294/302` Decidable synthesis) | `dgx-source-lib-build-5bbc01f-failed.json` |
| 17 | `ParetoCreditVault` (full library; start-formula via `expected_w*` + `rfl`) | `d5ae666` (INTEREST-1) | `7164a369` | 0 (5 s replay; 1254 jobs; `Source/Interest1` 1.9 s; 17/17 `#check_contract`; Interest1 faithful theorems `propext` only, start-formula axiom-free; clean tree `dirty=0`; mission beee9c9c, durable job 7164a369, runner pid 405653) | `dgx-source-lib-build-d5ae666.json` |
| 18 | `ParetoCreditVault` (full library incl. `Spec/Apr0Arithmetic`, `Source/Apr0`) | `b28dbb9` (APR0-1) | `d364293f` | 1 (2053 s; `Apr0Arithmetic` failed, log_tail truncated) | `dgx-source-lib-build-b28dbb9-failed.json` |
| 19 | `ParetoCreditVault` (same; `Apr0Arithmetic` as `decide` witnesses) | `8a54937` (APR0-1) | `03a7c951` | 1 (2046 s; still `Apr0Arithmetic`) | `dgx-source-lib-build-8a54937-failed.json` |
| 20 | `ParetoCreditVault` (`Apr0Arithmetic` Nat-only; kernel `decide` of `_settleApr0`) | `7477e29` (APR0-1) | `c5c66fac` | 1 (2043 s; `Source/Apr0.lean` `decide` stuck on keccak `structSlot`) | `dgx-source-lib-build-7477e29-failed.json` |
| 21 | `ParetoCreditVault` (drop keccak `decide`; independent-domain + slot layout) | `2f95c0b` (APR0-1) | `6d054d6c` | 0 (2045 s, 01:36Z-02:10Z; 1263 jobs; CDO 235 s, strategy 442 s, epoch variant 1084 s; `Source/Apr0` 1.0 s; 17/17 `#check_contract`; Apr0Arithmetic axiom-free; clean tree `dirty=0`; mission 24e0f106, durable job 22f2a5ff) | `dgx-source-lib-build-2f95c0b.json` |
| 22 | `ParetoCreditVault` (full library incl. `Spec/LossArithmetic`, `Source/Loss1`) | `ce987dd` (LOSS-1) | `2655037d` | 0 (2050 s, 02:56Z-03:30Z; 1265 jobs; CDO 236 s, strategy 442 s, epoch variant 1091 s; `Source/Loss1` 1.3 s; 17/17 `#check_contract`; LossArithmetic axiom-free; kernel witnesses `propext`/`Classical.choice`/`Quot.sound`; clean tree `dirty=0`; mission 948aba97, durable job cc04754e) | `dgx-source-lib-build-ce987dd.json` |
| 23 | `ParetoCreditVault` (RECOVERY-1 first attempt; `Spec/RecoveryArithmetic`, `Source/Recovery1`) | `65f3819` (RECOVERY-1) | `e2cf9946` | 1 (`Spec/RecoveryArithmetic` failed: `one_time_finalization_w1` used `by decide` on the `OneTimeDefaultFinalization` predicate def and `Decidable` synthesis does not unfold it, the INTEREST-1 build-16 class) | `dgx-source-lib-build-65f3819-failed.json` |
| 24 | `ParetoCreditVault` (full library incl. `Spec/RecoveryArithmetic`, `Source/Recovery1`) | `d1bd2ef` (RECOVERY-1) | `0bd63358` | 0 (05:57:56Z-06:38:51Z; 1267 jobs; CDO 236 s, strategy 442 s, epoch variant 1090 s; `Source/Recovery1` 1.0 s; 17/17 `#check_contract`; RecoveryArithmetic axiom-free; kernel witnesses `propext` and, for `finalize_twice_reverts`, `propext`/`Classical.choice`/`Quot.sound`; mission b04d2e08, durable job aedeb7bb, runner pid 2725715) | `dgx-source-lib-build-d1bd2ef.json` |
| 25 | `ParetoCreditVault` (CLAIM-1 first attempt; `Spec/ClaimArithmetic`, `Source/Claim1`) | `a865c3a` (CLAIM-1) | `bbee13da` | 1 (34 min, 08:24:42Z-08:59:01Z; `Spec/ClaimArithmetic` failed: the `SingleUseClaims` lemmas did `cases`/`simp` on `∈`, but `List.Mem` is a recursive def, not an inductive) | `dgx-source-lib-build-a865c3a-failed.json` |
| 26 | `ParetoCreditVault` (same; `List.Mem` unfolded in the single-use lemmas) | `fa45311` (CLAIM-1) | `85f27ce7` | 1 (34 min, 09:19:42Z-09:53:56Z; still `Spec/ClaimArithmetic`) | `dgx-source-lib-build-fa45311-failed.json` |
| 27 | `ParetoCreditVault` (`ClaimArithmetic` Nat-only constructors + `Bool` single-use encoding) | `893bc87` (CLAIM-1) | `b5f68eb3` | 1 (34 min, 09:57:41Z-10:31:56Z; `ClaimArithmetic` green, failure moved to `Source/Claim1`: the `reentrancy_trusted` generated transfers take an `ExecutableCallContext` first argument, so `_transferDefaultRecovery 1` mismatched `Address`/`ExecutableCallContext` and the dependent `decide`s were stuck) | `dgx-source-lib-build-893bc87-failed.json` |
| 28 | `ParetoCreditVault` (full library incl. `Spec/ClaimArithmetic`, `Source/Claim1`; `ExecutableCallContext.stub` passed into the generated transfer witnesses) | `ed1f30f` (CLAIM-1) | `3655cd41` | 0 (2082 s, 14:53:14Z-15:27:56Z; 1269 jobs; CDO 236 s, epoch variant 1084 s; `Source/Axioms` 1.1 s; 17/17 `#check_contract`; `ClaimArithmetic` axiom-free; `Claim1` slot layout and `RecoveryReserveConservation` instantiations axiom-free, `recovery_full_is_1e18` on `propext`, the three kernel transfer witnesses on `propext`/`Classical.choice`/`Quot.sound`; no `sorryAx`/`native_decide`/`ofReduceBool`; clean tree `dirty=0`; mission 311f343b, durable job 5c7430b0, runner pid 3717626 (durable-job wrapper pid 3717623)) | `dgx-source-lib-build-ed1f30f.json` |
| 29 | `ParetoCreditVault` (Gate-4 fresh-checkout reproduction; clean clone of the branch head, no overlay) | `74d9bf9` (CLAIM-1) | `664d96dd` | 0 (2052 s, 15:36:03Z-16:10:16Z; 1269 jobs; 17/17 `#check_contract`; reproduces build 28 exactly — `ClaimArithmetic` 16 axiom-free lines, `Claim1` 6 axiom-free, `recovery_full_is_1e18` on `propext`, the three kernel transfer witnesses on `propext`/`Classical.choice`/`Quot.sound`; no `sorryAx`/`native_decide`/`ofReduceBool`; clean tree `dirty=0`; mission 311f343b, durable job 7ccd85c7, runner pid 3792523) | `dgx-source-lib-build-74d9bf9-freshcheckout.json` |
Probe output in the build 01 log (`Source/Probe.lean`, receipt `log_tail` and
`output/builds/01-lib-bfe9fb34-pin/log` lines 915-944): the generated
`Strategy.IdleCreditVault.structMember` / `structMember2` / `setStructMember2`
unfold to `Contracts.structMemberAt 219 w` / `structMember2At 226 0` /
`setStructMember2At 226 0` (and 228 for the instant map), i.e. the executable
plane now reads and writes the APR-0 bucket and the per-epoch receipts at the
Solidity keccak slots instead of the former `pure default` stubs (G2 closed on
the pin). Build 02 replaces the `MappingStruct2` spelling of the two per-epoch
receipt maps by the nested mapping `Address → Uint256 → Uint256` with
`getMappingN` / `setMappingN` (same physical slot, closer to the Solidity
text).

Build 02 result (job `821e9fcf`, receipt `dgx-source-lib-build-5d6ccfd.json`,
`output/builds/02-lib-nested-maps/log` lines 866-944): the library is green at
`5d6ccfd` with the nested spelling. `Probe.lean` now prints
`withdrawsRequestsByEpoch` / `instantWithdrawsRequestsByEpoch :
StorageSlot (Address → Uint256 → Uint256)` and the generated
`_withdrawClaimAmountsForEpoch` reads them through
`Contracts.getMappingN withdrawsRequestsByEpoch [toWord _user, toWord _claimEpoch]`;
the APR-0 struct accessors still lower to `Contracts.structMemberAt 219 k` /
`setStructMemberAt 219 k`. Gate-1 parity lemmas 1, 3-16 and the mutation
witness re-elaborate unchanged (axioms `propext`, `Quot.sound`,
`Classical.choice` only). The only diagnostic is a `linter.unusedSimpArgs`
warning at `Gate1Parity.lean:59` (`getStorage`, `setStorage` unused in one
`simp` list), no error. Build 02 was launched from a clean tree by the
predecessor mission 40e836db (durable job `534cdea7`, runner pid 59280,
15:03Z-15:34Z); its `pid`/`meta`/`log`/`exit` are archived under
`output/builds/02-lib-nested-maps` of both mission workspaces.

Build 03 result (job `2a91c96e`, receipt `dgx-source-lib-build-c9bf107.json`,
`output/builds/03-lib-receipt-c9bf107/log`): the receipt commit `c9bf107` is
green with the same module timings and the same 17/17 `#check_contract` and
axiom lines as build 02; the node rebuilt the Mathlib/Verity dependencies in
this job (hence 33 min instead of 30). Launched from a clean tree by mission
501c5af0 (durable-job runner pid 60746, 17:42Z-18:15Z). Its remote-build
state file was copied to the receipt by the successor mission 24c0f21b
(mission workspaces roll over: 501c5af0 → 24c0f21b, same container), which
also archived the runner directory with an `origin` line.

Build 04 result (job `2fc2935d`, receipt `dgx-source-lib-build-c9bf107-b04.json`,
`output/builds/04-lib-c9bf107/log`): the same tree rebuilt from mission
24c0f21b's own clean clone (runner pid 3393934, 18:31Z-19:05Z) is green with
the same timings, `#check_contract` and axiom lines as build 03. The node did
not reuse the terminal build 03 job for the identical content; each mission's
submission is a fresh job.

Build 05 result (job `d3815de1`, receipt
`dgx-source-lib-build-ca6e03a-pin-6cbcbd51-overlay-failed.json`,
`output/builds/05-lib-pin-6cbcbd51-overlay/log`): first build on the Verity
pin `6cbcbd51` (G1 fix #2430). The probe output (log lines 910-939) shows the
new lowering: `IdleCDOEpochVariant._strategyReserveDefaultRecovery` is
`Contract.hopCall _s (IdleCreditVault.reserveDefaultRecovery _amount)`,
`IdleCDOCreditVault._strategyGetApr` is
`Contract.hopCallView _strategy IdleCreditVault.getApr` (through the parent's
new `strategyBase : IIdleCDOStrategy` binding), the child's re-elaborated
`_safeTransfer` hops into `Tokens.ERC20.transfer` through the `token`
binding, and `_strategyManager` stays on the oracle stub
(`externalStaticCallContractWordsTo "IIdleCreditVaultState.manager"`, G23).
Every contract module, the 15 earlier parity lemmas, the mutation witness and
`#check_contract` (17/17) are green on the new pin; the single failure is the
`hopCallView_getApr` helper of the new lemma-2 module (unsolved goals at
`Gate1ParityCdo.lean:41`), fixed for build 06.

Build 06 result (job `8cfbb0d1`, targeted
`lake build ParetoCreditVault.Audit.Verity.Source.Gate1ParityCdo`, receipt
`dgx-source-gate1cdo-build-ca6e03a-pin-6cbcbd51-overlay.json`,
`output/builds/06-gate1cdo-pin-6cbcbd51-overlay/log`): lemma 2 is green on the
generated model; the helper `hopCallView_getApr` closes by `rfl` after
rewriting the hop with `Contract.hopCallView_of_ne` and the entry-state read
with `getApr_at_hop_entry`. Build 07 is the full library at the committed
pin-bump tree.

Build 07 result (job `654cb38e`, receipt `dgx-source-lib-build-d8789c1.json`,
`output/builds/07-lib-pin-6cbcbd51-d8789c1/log`): the committed pin-bump tree
`d8789c1` is green from a clean clone (runner pid 3545188, 20:06Z-20:44Z).
`Source/Axioms.lean` lists the 16 parity lemmas and the mutation witness with
`propext`, `Quot.sound` and `Classical.choice` only; lemma 2
(`Gate1ParityCdo.live_cdo__getStrategyApr_is_external_getApr`) depends on
`propext` alone. The probe also shows that the child's re-elaborated
`IdleCDOEpochVariant._strategyGetApr` hops into `IdleCreditVault.getApr`
like the parent's, so the parent binding is inherited. The receipt commit that
records build 07 changes only `audit/` files (Lean tree identical to
`d8789c1`).

Build 08 result (job `f2277b12`, receipt `dgx-source-lib-build-b59551a.json`,
`output/builds/08-lib-receipt-b59551a/log`): the build 07 receipt commit
`b59551a` (the live PR head at launch and at completion) is green from a
clean tree of mission 501c5af0's private worktree (durable job `58391590`,
runner pid 66731, 2026-09-20 00:51Z-01:26Z; 1263 Lake jobs, 2047 s on the
node). Same module timings, the same 17/17 `#check_contract` lines and the
same 17 axiom lines as build 07 (16 parity lemmas and the mutation witness on
`propext` / `Quot.sound` / `Classical.choice` only; lemma 2 on `propext`
alone); no error, and the only closure-side diagnostics are the pre-existing
`linter.unusedSimpArgs` warnings in `Gate1Parity.lean` (lines 59/76/103/121/128).
The receipt commit that records build 08 again changes only `audit/` files,
so its Lean tree is the one validated by builds 07 and 08.

Build 09 result (job `dccf6931`, receipt `dgx-source-lib-build-a18c942.json`,
`output/builds/09-lib-no-handwritten-a18c942/log`): the tree without the
hand-written world (`a18c942`, live PR head at launch and completion) is
green from a clean tree of mission 501c5af0's worktree (durable job
`18064834`, runner pid 68901, 2026-09-20 02:37Z-03:12Z; 1257 Lake jobs, six
fewer than build 08, 2050 s on the node). Same module timings, 17/17
`#check_contract` and the same 17 axiom lines as builds 07/08; no
`Audit.Verity.{World,Tokens,Strategy,CreditVault,EpochVariant,Gate1}` module
appears in the log. Per-lemma parity table: `audit/briefs/closure-gate1-parity.md`.
