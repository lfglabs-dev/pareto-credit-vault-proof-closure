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

Not pinned: G1 fix PR #2430 (`hopCall` execution of bound `linked_contracts`
callees), open. Gate-1 parity lemma 2 stays BLOCKED on it.

## Status (2026-09-19)

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| prev | `ParetoCreditVault` (full library) | `a83eccc` (pin `8db07497`) | `095592a8` | 0 | `dgx-source-lib-build-a83eccc.json` |
| 01 | `ParetoCreditVault` (full library) | `bbce2e1` (pin `bfe9fb34`) | `65192c17` | 0 (30 min; CDO 252 s, strategy 461 s, epoch variant 1083 s; 17/17 `#check_contract`; axioms clean) | `dgx-source-lib-build-bbce2e1.json` |
| 02 | `ParetoCreditVault` (full library) | `5d6ccfd` (= `64aa846` Lean tree + build 01 receipts; nested receipt maps as `Address → Uint256 → Uint256`) | `821e9fcf` | 0 (30.5 min; CDO 253 s, strategy 462 s, epoch variant 1084 s; 17/17 `#check_contract`; axioms clean; one unused-simp-arg linter warning at `Gate1Parity.lean:59`) | `dgx-source-lib-build-5d6ccfd.json` |
| 03 | `ParetoCreditVault` (full library) | build 02 receipt commit (Lean tree identical to `5d6ccfd`) | pending | pending | pending |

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
