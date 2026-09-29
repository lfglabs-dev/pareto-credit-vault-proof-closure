# Mission brief: verity_contract source model (review of Verity #2413 by use)

Goal: Review Verity PR #2413 (merged) and #2414 by USING them: translate the three Pareto Credit Vault contracts into `verity_contract` sources in this repo, keep one draft PR up to date, and file small fix PRs against Verity for every gap the translation exposes. Never merge anything.

## Context

Formal audit of Pareto Credit Vault (Idle Labs), led by Thomas (@th0rgal). Client contact William Bergamo (@bugduino). Engagement: three invariant families (pricing monotonicity, interest/APR correctness, default-loss redistribution) on three contracts, model-level proofs in Verity/Lean.

Repos:
- Solidity target: https://github.com/Idle-Labs/idle-tranches, FROZEN at `54502d162e58fef706e7c3dfd24e59c442ae5576` (confirmed by client). In scope: `contracts/IdleCDOCreditVault.sol`, `contracts/IdleCDOEpochVariant.sol`, `contracts/strategies/idle/IdleCreditVault.sol`. Dependencies to model or summarize: `IdleCDOStorage.sol`, `IdleCDOTranche.sol`, `GuardedLaunchUpgradable.sol`, OpenZeppelin upgradeable Ownable/Pausable/ReentrancyGuard/Initializable/ERC20. Upstream tests: `test/foundry/IdleCreditVault.t.sol` (177 tests) are the reference behaviour.
- Closure repo (private): https://github.com/lfglabs-dev/pareto-credit-vault-proof-closure, work branch `assessment/source-faithful-accounting`. It already vendors the pinned Solidity under `reference/solidity/`, has `audit/guarantees.yaml`, `audit/source-map.yaml`, `audit/PROPERTIES.md`, `audit/IMPLEMENTATION-BRIEF.md`, and a hand-written Gate-1 model under `ParetoCreditVault/Audit/Verity/{World,Calls,Tokens,Strategy,CreditVault,EpochVariant,Gate1}.lean` with 16 rollback lemmas. It pins Verity at `0a64b8ab` in `lakefile.lean` / `lake-manifest.json`.
- Verity: https://github.com/lfglabs-dev/verity. PR #2413 (merged 2026-09-17, commit `c907fef0`) added: checked Int256 (`addPanic/subPanic/mulPanic/divPanic/negPanic/modPanic`, `FieldType.int256`, `slt/sgt/...`), `linked_contracts name : IFace := Callee` modeled-callee calls over `Verity.MultiContract` with `selfCall`, `tryCall (selfCall f) then (do ...) catch (do ...)`, multi-parent `verity_contract C is A, B, C where`. Design note `docs/PARETO_MODEL_SUPPORT.md`; smoke contracts `Contracts/Smoke/{MultiParent,TryCatchSmoke,ModeledCall*,Int256CheckedSmoke}.lean`. PR #2414 (`fix/int256-kernel-lemmas`) removes `native_decide` from four core Int256 lemmas; use its head if not yet merged.

Client answers (2026-09-18) that fix the domain:
1. Source frozen at `54502d1`.
2. Production compiler: solc 0.8.10; optimizer runs 1 for IdleCDOEpochVariant and IdleCDOCreditVault; IdleCreditVault usually 999999 runs. Record in `audit/artifacts.lock.json`; model-level work does not depend on it.
3. All live vaults except Bastion will be upgraded to this code. No live vault has a junior (BB) tranche, but NEW vaults may use BB with the gotchas documented in PR #111. So: AA-only is the PRIMARY domain, and the BB path must still be modeled faithfully and proved as a SECONDARY result, not dropped.
4. Prefunded variant and programmable-borrower vaults are out of scope; state that results do not transfer.
5. `isInterestMinted` can change only from cash to minted, never back. Model that as a named assumption A6 (monotone flag) and check the stop→start cash flow under exactly that transition.
6. `bufferPeriod` is not changed after the first epoch except in extreme scenarios; named assumption, with the code comment as motivation.
7. The manager should NOT change APR mid-epoch on fixed-APR vaults; a running-epoch guard may be added in a future upgrade. So APR-1 is delivered as: counterexample on the pinned source (primary) plus theorem under assumption A7 "no strategy APR setter call while an epoch runs"; note the client's intent to add the guard.
8. `transferToken` rescue on the strategy has never been used and is only for tokens sent by mistake: named assumption A4 (no rescue during the analysed episode).

Standing assumptions to keep: A1 well-formed initialized checkpoint (recovery initialized, AYS off, base variant, epoch not running, saved price ≤ NAV/supply, aggregates equal mapping sums), A2 standard ERC-20 underlying, A3 borrower opaque (only transferFrom success observable), A4 no rescue/upgrade/role change, A5 fees and durations fixed during the episode, A6 interest mode monotone cash→minted, A7 optional APR-timing, A8 monotone time.

## Deliverables

1. **Review of #2413/#2414 by use.** Read the design note and smoke contracts, then translate. Every place where the Pareto code cannot be expressed cleanly (missing feature, unsound semantics, bad ergonomics, proof-hostile lowering) becomes either (a) a small Verity fix PR from a `fix/pareto-*` branch with a test, or (b) a Verity issue with a minimal repro if the fix is large. Do not work around Verity gaps with hand-written Lean in the closure repo unless the gap is filed first and the workaround is marked `-- VERITY-GAP #<issue>`.
2. **Translation** under `ParetoCreditVault/Audit/Verity/Source/` in the closure repo, one file per Solidity contract, in ONE Lean namespace (Verity requires same-namespace inheritance): `IdleCDOStorage`, `OwnableUpgradeable`, `PausableUpgradeable`, `ReentrancyGuardUpgradeable`, `GuardedLaunchUpgradable`, `IdleCDOCreditVault is PausableUpgradeable, GuardedLaunchUpgradable, IdleCDOStorage`, `IdleCDOEpochVariant is IdleCDOCreditVault`, `ERC20Upgradeable`, `IdleCreditVault is OwnableUpgradeable, ERC20Upgradeable, ReentrancyGuardUpgradeable`, `IdleCDOTranche`, and one underlying `ERC20`. Bind vault↔strategy↔tokens with `linked_contracts`. Storage slots must follow the real Solidity layout (OZ gaps included); record layout in `audit/source-map.yaml` per function with Solidity line ranges. Function names, branch order, cached locals, reads/writes and revert conditions must match the Solidity one-to-one; the three `try this.x()` blocks use `tryCall (selfCall ...)`; signed math uses the checked Int256 ops; `_getAARatio`'s function pointer becomes two explicit branches.
3. **Parity gate.** Re-prove the 16 Gate-1 lemmas from `Gate1.lean` against the generated definitions (same statements), then delete the hand-written World/Calls/Tokens/Strategy/CreditVault/EpochVariant bodies once every lemma is green on the new model. Mutation check: flip one branch in `setApr` and one rounding in `_virtualPriceAux` and confirm the corresponding lemma fails. — DONE 2026-09-20: all 16 lemmas green on the generated model (Spark builds 07/08), hand-written modules deleted; see `audit/briefs/closure-gate1-parity.md`.
4. **Bump the closure repo's Verity pin** to the commit that contains #2413 (and #2414 once merged); update `lake-manifest.json`; regenerate anything the manifest drives.
5. **Update `audit/guarantees.yaml`, `audit/assumptions.yaml` (create), `audit/PROPERTIES.md`, `audit/artifacts.lock.json`** with the client answers above. Keep all seven properties OPEN; do not claim any result you have not machine-checked.
6. **Closure PR**: draft PR from `assessment/source-faithful-accounting` (or a child branch `assessment/verity-source-model` if the base is shared) with a living checklist: one checkbox per contract translated, per Gate-1 lemma re-proved, per Verity gap filed. Update on every push with the SHA.

## Constraints
- No `sorry`/`admit`/`native_decide`/new axioms in anything shipped. Run the closure repo's and Verity's axiom checks and paste summaries in the PR.
- Never merge. Never force-push. Never touch `main`/`master` directly. Verity fix PRs must be minimal, tested, and independent of each other.
- Lean builds are heavy: use the DGX Spark offload from the workspace's `dgx-spark` library skill (`spark-build` / `lean-slot`), one build at a time, with PID/log/exit-status artifacts. Verity core files `Verity/Core/{Uint256,Int256}.lean` have no imports and can be kernel-checked standalone with `lean` in seconds; use that for quick checks.
- Other missions may share checkouts: always work in `git worktree`s under `/workspaces/mission-<short-id>/`, with a private `.lake` build dir per worktree. Never repair a shared dependency checkout in place.
- Do not print secrets. Push with the workspace's stored `gh`/git credentials; verify `gh auth status` first.
- If a design choice has two reasonable options, pick the one closer to the Solidity text, note the alternative in the PR, and continue. Do not stop to ask.

## Workflow
1. Clone/fetch both repos; read `audit/IMPLEMENTATION-BRIEF.md`, `audit/PROPERTIES.md`, `audit/GATE1.md`, `docs/PARETO_MODEL_SUPPORT.md`, `docs/MODIFIERS_AND_INHERITANCE.md`, `TRUST_ASSUMPTIONS.md`, and the smoke contracts before writing.
2. Translate bottom-up: storage and OZ parents → CreditVault → EpochVariant → strategy → tokens → bindings. Build after each contract. File Verity gaps as you hit them; if a gap blocks, continue with the next contract and come back.
3. Parity gate, pin bump, audit metadata, PR checklist.
4. Final message every stop: closure PR URL + head SHA, Verity fix PR/issue URLs, per-contract status (translated / builds / lemmas re-proved), Verity review verdict (what #2413 got right, what was missing, what is proof-hostile), open questions for the client.
