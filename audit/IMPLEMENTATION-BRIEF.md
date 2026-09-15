# Pareto Credit Vault — owner implementation brief, 2026-09-15

This brief preserves the owner's mandatory scope and acceptance requirements. Implement the assessment, not just a plan. Lead verification engineer coordinates a small team to build a source-faithful executable Verity accounting model, independently stated specifications, machine-checkable outcomes for all seven properties and a private EIP-8282-style report. ONE canonical executable accounting model; proofs concern actual executions. An abstraction needs a concrete proof benefit and a proved connection. Never change modeled source behavior, weaken requirements or hide a boundary to obtain green results.

## Authority, targets and source pins

Proof repository: https://github.com/lfglabs-dev/pareto-credit-vault-proof-closure (coordinator created PRIVATE with initial README; reuse, do not overwrite). Work in branches and draft PRs; no merge/deploy/publication. Website: https://github.com/lfglabs-dev/lfg_marketing, separate Pareto branch/draft PR; do not touch Lido426 or unrelated EIP report work. If website repo visibility would expose private findings, inspect access before committing sensitive findings; use protected server-side evidence packaging or retain private assessment until a genuinely private publication path is available. A password route does not protect public Git contents.

At execution START resolve latest default branches and freeze FULL SHAs of Solidity https://github.com/Idle-Labs/idle-tranches, framework https://github.com/lfglabs-dev/verity, references https://github.com/lfglabs-dev/lido-srv3-proof-closure and https://github.com/lfglabs-dev/eip-8282-proof-closure, and website. Compare Solidity engagement PR111(default-mgmt) with selected latest default and record relevant changes. Never chase moving branches during assessment. Read AGENTS.md/repo instructions first.

Owner reference checkpoints (NOT mandatory current pins): Pareto54502d162e58fef706e7c3dfd24e59c442ae5576; Verityf6696d21d5b1dd5770884ebd838281f8e036fb70; Lido962a349bb0258ed7b05ce21aca2d12ca11cae54a; EIP3992df2b122bc8100264576255ce7898ca3d7765; websitea8aad2d517a9c440701eac91daeea3121fae7b27. Owner says EIP report427 merged; inspect later relevant PRs rather than assuming reference authority.

Read concrete reference surfaces before implementation:
- Lido audit/guarantees.yaml, audit/assumptions.yaml, source mapping, LidoSRv3/Audit/Guarantees/, representative Audit/Verity/ executables, lakefile.lean, scripts/generate_ux2.py and metadata/trust checks.
- EIP audit/guarantees.yaml, audit/assumptions.yaml, Eip8282/Audit/Integrator/DirectGuarantees.lean, Makefile, artifact locks/reproduction. Study implementation-parameterized predicates, independent input domains, same-predicate mutations.
- Verity current TRUST_ASSUMPTIONS.md, arithmetic/revert-state docs, Verity/Core.lean, signed/unsigned arithmetic, storage/mapping APIs, model-level composition. Read executable definitions, not feature summaries.
- Website apps/verity-website/pages/eip-8282.jsx, pages/eip-8282/source.jsx, components/eip8282/Eip8282Report.jsx and CSS, components/lido/LeanCode, components/lido/LidoReport.module.css, data/eip8282.json and eip8282-sources.json, scripts/eip8282-check.py, auth and sitemap config.
Preserve architecture principles, not scaffolding/duplicate registries/project-specific claims. EIP direct EVM evidence does NOT confer Pareto bytecode verification.

## Exact baseline and exclusions

In scope contracts/IdleCDOCreditVault.sol; contracts/IdleCDOEpochVariant.sol; contracts/strategies/idle/IdleCreditVault.sol. Read inherited storage/tranche-token/dependencies needed for accounting; model or explicitly summarize them, not a conventional full audit.
Excluded: ProgrammableBorrower.sol internals; prefunded/queue variants as additional implementations; separate fee-accounting-bounds guarantee; instant-withdraw fairness; governance/role-configuration review; key management; deployment; upgrades; operational monitoring; ongoing proof maintenance. Still preserve role checks and fee effects. Borrower supplies named interface inputs/outcomes, never assumed solvency or yield accuracy.
Baseline starts at an explicit well-formed initialized accounting CHECKPOINT and covers included epoch/settlement episode, terminal default when applicable and resulting claim lifecycle. Arbitrary finite eligible claim sequences, not one user/call. Full initialization history is NOT required.
Each mandatory property outcome: machine-checked canonical execution result with exact domain; OR machine-checked under additional independently meaningful named assumptions; OR concrete counterexample labeled model-only, injected Solidity state, or replayed Solidity execution from valid setup. Keep OPEN/BLOCKED while unfinished. Unfinished is not conditional. Model-only refutation is not automatically a Solidity bug. Unresolved clauses mean mandatory package incomplete. Original counterexample remains PRIMARY even if a weaker supporting theorem is proved.

## Team and ownership

Lead plus normally <=4 active focused workers, isolated worktrees/branches and explicit file ownership. No seven independently invented models. Lead owns pins/scope/independent specs/shared state-call-arithmetic APIs/registry/integration, sole shared API owner. Lead writes specs before accepting proofs. Roles rotate by phase:
- Epoch/pricing owner: CDO+epoch source translation and mapping.
- Strategy/recovery owner: strategy APR/receipt/loss/recovery/claims and mapping.
- Independent fidelity/test reviewer: imported-source Solidity harness, source/model comparison, adversarial sequences/mutations, assumptions and English/Lean relevance. Cannot certify own implementation/proof; test authorship alone is NOT independent proof review.
- After stable model APIs: price/APR/interest and loss/recovery/claim proof lanes consume same model, submit model corrections to owners instead of changing behavior for proofs.
- After stable export schema: website/evidence agent cannot author statuses or silently edit theorem statements.
Freeze APIs before parallel implementation. Handoffs: exact commit/files/exported definitions/theorems/tests actually run/open obligations. Shared changes need lead review and affected tests/proofs. Short dependency ledger, no repetitive campaign diaries. Use sandboxed MCP workers, GPT6 as requested; no second lead or shared checkout races. Separate PR targets/ownership so leases do not collide. No Lido worker disruption.

## Compact architecture

ParetoCreditVault.lean public facade
ParetoCreditVault/Audit/Common/ units, checked arithmetic, storage views, call adapter
ParetoCreditVault/Audit/Verity/{CreditVault,EpochVariant,Strategy,Transactions}.lean canonical source functions and shared transaction boundary
Audit/Spec/ independent predicates
Audit/Proofs/ exact-state/frame/arithmetic/invariants
Audit/Guarantees/ seven stable public parents
Audit/Math/ optional small helpers/views
Audit/{AllGuarantees,Trust}.lean
ParetoCreditVault/Tests/ mutants/kernel finite witnesses
reference/ pinned Solidity/dependency provenance
 tests/solidity/ source harness/differentials
 audit/{guarantees.yaml,assumptions.yaml,source-map.yaml,artifacts.lock.json,ARCHITECTURE.md,PROPERTIES.md,reviews/,receipts/,export/}
reports/{pre-fix,final}.md
scripts/ Makefile lakefile.lean lake-manifest.json lean-toolchain

Exactly ONE machine-readable guarantee registry; human reports/web derive from it and checked declarations. Do not copy legacy projects wholesale. Production imports exclude tests/mutants/trust inspection/reports/optional work.
Direction Common→Verity and Common→Spec; Verity+Spec→Proofs→Guarantees. Specs share units/primitives/observations, NOT transition bodies or implementation-derived expected answers. Tests consume production, never reverse. Optional math below consuming proofs, never another production implementation.

One combined logical accounting world with Verity primitives and distinct CDO/strategy/tranche/underlying namespaces; shared token balances have ONE authoritative representation. If pinned API needs adapter across ContractStates, choose once and prove commit/rollback BEFORE use. Named typed readers/writers; full address and epoch keys, all struct fields/buckets. Record actual Solidity storage layout but distinguish logical storage from physical EVM slots. No epoch→address truncation or unjustified nonaliasing.
Canonical functions recognizable beside Solidity: meaningful names/branches/order/cached locals/reads/writes/returns, inheritance dispatch and short-circuiting. Pure helpers allowed; omitted behavior needs frame proof or explicit boundary. No expected-poststate substitution, precomputed external reads, or moving calls across guards/arithmetic. Where unspecified sibling-expression order matters, inspect pinned compiler or justify observation abstraction.

Checked Solidity operations, preserving intermediate overflow, signed casts and division order. No bare wrapping Uint256, saturating Nat subtraction, unrestricted Int or divide-zero→zero substitutes. Bounds name exact justified operations.
Calls execute in same evolving world. In-scope CDO/strategy execute modeled bodies, not assumed desired returns. Token summaries specify exact balance/failure effects and explicit callback/reentrancy restrictions.
Distinguish external self-call/internal/self-delegatecall, caller/context/checkpoints:
- Late recovery-transfer failure rolls back entire transaction including CDO/strategy/token prior changes.
- Borrower-funding self-call failure may be caught; earlier outer work can persist with default transition.
- Failure in TRY SUCCESS BODY is not caught by that same catch.
- Reverted writes/transfers/logs are NOT committed observations; attempted-call diagnostics separate.
Contract.run cannot be presumed to restore ledgers outside its state. Adapter must prove rollback. Basic composition is mandatory; general compiled multi-contract theorem is not.
Prefer storage-observation specs and execution lemmas. Small floor allocator/accounting abstraction only when justified with proved canonical connection. Prove failures directly. Do not build abstract vault then checked model then wrapper writing abstract answer. Model-level engagement does not require Yul/EVM pipeline.

## Seven mandatory properties — keep original obligations/IDs stable

PROPERTIES.md defines units, checkpoint domain, prices compared, entrypoints/modes, success/failure clauses, per-clause evidence. Equations express independent reviewed policy; implementation agreement is a result, not definition.

PRICE-1 — Price preservation and permitted reductions.
For initialized nonempty tranches, included epoch/accounting transitions do not reduce tranche prices except manager-registered loss or hard-default finalization. NAV updates, saved prices and virtual observations follow share/NAV and rounding policy. Distinguish saved/virtual, empty/wiped, ordinary/forced accounting, supply changes. Include relevant fees/deposits/write-offs. Derive coherent checkpoint relationship rather than unjustified exact NAV/price equality. Prove useful non-loss lemmas on independent domain, but if other reductions exist reproduce them and retain primary counterexample; weaker lemmas do not establish original exception restriction.

APR-1 — Current-epoch APR stability.
Once epoch starts, APR inputs USED for calculations stay fixed; next-epoch updates cannot alter running-epoch interest. Include all relevant strategy setters/readers, not only cached expected interest. Prior pin setters lacked running-epoch guard: recheck and replay FIRST. Do not assume managers refrain from permitted calls then claim enforced lock. Any no-in-epoch-update assumption visible, original counterexample retained.

INTEREST-1 — Correct epoch interest/settlement.
Start, permitted adjustments and stop use specified APR scaling/duration/signed adjustments/rounding. Balances, active NAV, withdrawal liabilities and fees reconcile without double attribution or counting recalled principal as interest. Include expected interest, override, close-pool sentinel, cash-funded/minted-interest modes, relevant mid-epoch deposits/write-offs and nonzero fees. No separate fee-bounds audit. Principal-backed strategy tokens ≠ current cash. Preserve division order. Prior start pendingFees + max(calcInterest(NAV)+signedAdjustment,0), then clear adjustment: verify current formula AND producers/consumers, not isolated arithmetic.

APR0-1 — APR-zero principal/interest once.
Request retains principal once, receives only request epoch's realized-interest share. Repeated settlement/later requests/later epochs cannot credit twice. Rounded individual interest sums <= bucket allocation; identify residue. Separate request epochs, open/settled principal, stored rate and per-user rounding. APR0 can have positive realized interest. Claim basis distinct from receipt burn when interest never minted as receipts.

LOSS-1 — Explicit-loss allocation.
Successful registered-loss stop: pending+active loss=L. Pending allocation floor(L*Q/(A+Q)) for actual eligible active A and pending Q; remainder active, BB first. Old funded receipts not charged again. Establish actual computed bases/updates, not free helper inputs. Preserve zero-basis, rejected-loss and zero-price cases.

RECOVERY-1 — One-time backed default finalization.
Requires default, cannot finalize twice. Counts each eligible contribution/basis once, establishes reserve/common multiplier, updates active NAV/prices. Include active gross backing, applicable interest, current normal/APR0 receipts, applicable instant receipts, already reserved eligible funds, partially funded instant claims. Exclude old funded claims from recovery basis while preserving backing. r=floor(R0*10^18/T), T>0. Actual AA/BB basis and rounding/remainder assignment, not independently rounding both. Zero/subprecision/par/above-par recovery and waived fees. Equal ratio means shared multiplier over defined bases, not identical original-deposit percentages.

CLAIM-1 — Complete single-use claims/reserve protection.
From settlement/finalization every eligible included entitlement has successful claim path under INDEPENDENT token/execution conditions. Payment consumes correct receipt at most once and preserves others' entitlement/backing. Cover old funded,current normal/APR0,applicable instant,loss-adjusted,post-default,mixed old/current where permitted,zero-payout clearing. Post-default requests already haircut; no second haircut. Repeated claims may revert/return0, never repay same entitlement.
For arbitrary finite eligible recovery sequences:
 remainingReserve + cumulativeRecoveryPayouts = initialRecoveryReserve
 strategyUnderlyingBalance >= remainingReserve
plus sufficient backing for other remaining eligible liabilities. Derive solvency from finalization/allocation, never assume all future claims funded. Old funded cannot spend recovery reserve; recovery cannot exhaust cash for other accounted funded liabilities. Dust need not be distributable; no inclusion/token-availability promise.
Arbitrary finite participant sets and ghost sums TIED to real mappings; consistency at initial checkpoint preserved through episode, never re-assumed per step. No silent one-address/mode/epoch restriction where overlapping source states possible: model, counterexample or disclosed restriction.

## Specification and trust discipline

Implementation/runner-parameterized predicates where practical, same for canonical/mutants. Domains independent of success and conclusions. Exact-state/result/frame lemmas compose into seven public canonical transaction results. Promised success derived from eligibility/numeric/environment conditions, never hSuccess. No unexplained ValidState excluding hard cases.
Every premise classified: source guard/type bound, checkpoint invariant, external interface, numeric, operational or correspondence boundary; explain producer or why assumed. Rename/structure ≠ discharge. Material assumptions independently reviewed before conditional completion.
Inventory ALL writers to protected quantities: setters,rescue,inherited hooks,externally dependent getters,outside-episode methods. Each modeled/frame-proved irrelevant/explicitly excluded from quantified environment. Rescue removing underlying incompatible with unrestricted reserve claim. Keep authorization guards despite excluded role-config review.
Correctness parents: standard foundational axioms only. NO sorry/admit/custom axioms/unsafe escape/oracle-backed result/native receipt for public universal results. Inspect actual transitive dependencies of ALL parents and published supports in Lean, not text scans. native_decide/native engines only SEPARATED diagnostics; kernel finite witnesses preferred. Lido's scoped native exceptions DO NOT carry to Pareto. Correspondence assumptions disclosed, not equality axioms. Logical storage ≠ physical slots; build ≠ source or deployment proof.

## Gates

0. Freeze source/framework/toolchain/compiler/deps/settings; BUILD actual pinned Solidity with correct compiler. Concise call/write graph, branch/receipt matrix, seven specs and assumptions; property-relevant public→helper paths. Resolve facts from source/tests; real client policy decisions recorded, don't block unrelated work/fabricate approval.
1. BEFORE bulk: APR setter/scaling vertical slice with real writes, success, cap/auth rejection, rollback, source comparison, small Lean result. Then combined-world recovery/claim smoke and late transfer-failure rollback. Infrastructure, not finished guarantees. Freeze shared APIs ONLY after. Start independent source harness now, then two model lanes.
2. Complete canonical selected slices/caller composition; compare state/cash/receipts; independent fidelity reviewer maps every property-relevant branch to code/summary/visible gap. No model-complete if needed behavior omitted.
3. Proofs + counterexample search against unchanged originals. Reproduce before Solidity-bug claim. Model corrections follow source; proposed Solidity fix separate. Each family has nontrivial successful executions/boundaries/attempted violations. Always-revert proofs insufficient.
4. Fresh checkout full checks and independent exact-candidate review, then evidence export/report freeze. No web upgrade from status/branch narrative/stale receipt.
5. ONE post-fix cycle ONLY actual client fix exists: preserve pre-fix source/model/findings, separately pin fix, affected translations/specs justified, all mandatory checks rerun, original counterexample outcome recorded. No fix → deliver pre-fix, cycle NOT PERFORMED. No invented patch or completed cycle.

## Validation that detects wrong models

Execute actual pinned Solidity through minimal harness/valid setup AND canonical Verity on equivalent inputs, NOT handwritten Solidity formula clone. Compare relevant pre/post state, returns/failure class, cash,mint/burn,ordered COMMITTED interactions. Normalized errors allowed where exact ABI not modeled. Instrumentation separated.
Cases: in-epoch APR setters; signed negative adjustment; APR0 positive realized; cash/minted; principal recall; nonzero fees; one/both/empty/wiped tranches; partial/full loss/reject bounds; all recovery magnitudes; partial instant funding; mixed old/current; repeat/zero claims; request/claim order; donations; early/late funding failure. At least one multi-user full episode. Distinguish valid setups/deployed local traces vs injected state.
Same-predicate mutations: APR scaling; missing negative clamp; duplicate APR0 accrual; AA-first loss; duplicate/omit reserve contribution; second finalize; double haircut; missing receipt clear; wrong reserve spend. Compile error ≠ mutant kill. Original false property keeps counterexample primary; repaired/conditional support distinct.
Commands: make prove accepted parents+prod deps; make test source differentials/regression/mutations/finite witnesses; make audit-check pins/clause coverage/source mapping/imports/trust/artifacts; make export checked registry/declarations→evidence; make check fail-closed reproducibility; make release-check additionally reject any unresolved mandatory clause/missing independent acceptance. Development can be open, cannot masquerade release. Optional research excluded. Missing tools/failed command stay failures.

## Private report implementation

Create /pareto-credit-vault in website with existing EIP typography/spacing/nav/card-details/English-Math-Lean/conditions/auditor notes/implementation details/boundaries/reproduction. Shared CSS/components reused without broad refactor.
Three families, seven separately identifiable results; neutral explicit text, no blanket verified badges. Header explicitly source-mapped executable Verity ACCOUNTING MODEL, NOT deployed bytecode/full audit. Primary counterexamples and conditional restrictions visible at claims.
Small accounting diagram deposit/request→epoch start→successful stop OR default→finalization→distinct claims. External/unverified components/assumptions marked. No EIP flows/addresses/gas/deployment scripts/both-runtimes/contributor approvals/signatures copied.
Export each property: ID/family/original statement/exact predicate+ALL material definitions/domains/result/per-clause scope/theorems-counterexamples/source-model spans/assumption IDs/open fidelity/tests-mutations/full pins/commands. Checked Lean type/source displayed and verified, no manually shortened theorem. Family not complete from one lemma.
Machine facts generated from proof; prose in one reviewed location with checked IDs. Checker compares statements/defs/source/classifications/receipt hashes to immutable Git objects. No unnecessary historical exceptions.
Suggested paths under apps/verity-website/: pages/pareto-credit-vault.jsx; pages/pareto-credit-vault/source.jsx; pages/api/pareto-credit-vault-auth.js; components/pareto/ParetoCreditVaultReport.jsx and .module.css; lib/paretoCreditVaultAuth.js; data/pareto-credit-vault.json and pareto-credit-vault-sources.json; scripts/pareto-credit-vault-check.py.
Auth: server-side checks report/source, separate HttpOnly session cookie, env PARETO_CREDIT_VAULT_REPORT_PASSWORD, private/no-store, noindex/sitemap exclusion, fail closed if unset. No secrets commit/copy cookie/evidence in public/unauthenticated JSON/routes/client bundles. Allowlist source files, escape source. Prepared private page not permission to deploy/publish findings. Test unauthorized including Next data, authorized report/source, all7 details/tabs, wide/narrow, focus/Escape/math/source anchors + existing Lido/EIP regressions. Frozen proof branch links, never merge to make links work.
Receipt actual checked tree/deps/toolchain/command/exit/logs. Later receipt commit does NOT become built source identity; avoid circular claims.

## Handoff/restraint

Deliver private proof repo/branch+draftPR; website draftPR; seven-row outcomes; commands; pre-fix/current report; precise assumptions/counterexamples; independent review; unperformed/blocked items. Fidelity boundary cannot hide necessary claimed behavior. Say actual executed/built work.
Only local Solidity scenarios, NO production transactions. No upstream Solidity/Verity modifications without separately reviewable justified patch. No merge/deploy/private findings publication/client signoff. Do not expand to full Solidity importer, general compiler correctness, full EVM/proxy, deployment identity.
Optional backlog ONLY ROUNDING-1 tight lifecycle real-number errors; HISTORY-1 deriving initialized checkpoint; CALL-1 stronger independently executed multicontract correspondence. Never distract from mandatory7; local rounding, within-episode invariants and correct baseline rollback already mandatory.
Start with source/spec map and BOTH small vertical slices. Small coherent independently reviewed model and honest counterexamples beat disconnected green theorems.

## Execution routing and collision prevention

Requested model GPT6: use codex gpt-6-astra for lead/workers. Coordinator provisions isolated workspace; DGX Spark is registered remote build node, not a vendor CLI on host. All heavy Lean/Forge through registered DGX jobs, REMOTE_BUILD_NODE_ID=dgx-spark, with receipts; queue cooperatively with Lido, no unbounded parallel compiles, no core-host heavy fallback. Verify toolchain/private-repo access on actual build route. Source bundles privately transported must retain digest/source identity. No credentials printed/copied into source. One initial lead, only parallelize after vertical-slice API acceptance, normally <=4 workers in separate worktrees/workspaces.
