# Gate 0: source assessment

Gate 0 remains Fable CLEAN at `6293be49e66c278435d1edfa785ef995791171fb`
(job `1212a583-d3c1-48f8-9edb-5a2bb31c17d2` compiled spec/infrastructure
modules at `ae04814`, exit 0). That is not a Gate-1 model build. No shared
model API is frozen.

Gate 1 later compiled APR/finalize-claim modules on `dgx-spark` as job
`17d90751-d4c5-40d3-b837-46470de03b8b` at SHA
`d7b0cdcf0ff79aae2ed378fec048ca892cd8768a`, exit 0. Receipt:
`audit/receipts/dgx-gate1-verity-modules-build.json`. All seven properties
remain OPEN.

## Gate 0 advance: declared independent predicates (2026-09-16)

Independent formal predicates now exist for all seven mandatory properties in
`ParetoCreditVault/Audit/Spec/{Units,Predicates}.lean`. They import only
source-pinned constants (never implementation transition bodies) and are
DECLARED ONLY: no theorem claims any of them for any implementation, all
seven registry entries remain OPEN, and no model completeness is claimed.
`audit/guarantees.yaml` records the predicate declaration for each property.

`audit/source-map.yaml` dispositions for the APR setter/live-reader slice
(strategy `setApr`/`setAprs`/`setAprsWithBuffer`/`setMaxApr`, live `getApr`
readers, CDO `_getStrategyApr`, epoch `_setScaledApr` and the
`_calcInterest*` family, tranche price readers) and the combined
finalizeDefault/claim slice (CDO `finalizeDefault`, strategy
`finalizeDefaultRecovery` and its basis helpers, all claim buckets, APR0
settlement and loss-allocation paths) are now `SPEC_DECLARED` pointing at the
corresponding predicate (46 dispositions). The remaining 128 dispositions
stay UNMAPPED and every property remains OPEN.

Lean infrastructure scaffolding (lakefile, pinned manifest, `Audit/Common`
call adapter and checked arithmetic) is now committed; the predecessor's
overlay-only `Calls.lean` structure-update syntax errors are fixed. As of
commit `62f8383ae1963cf1a4ee7165f2f80254387b0910` there was NO recorded
receipt certifying compilation of `Predicates.lean`, `Units.lean`, the
rewritten `Calls.lean`, or `lakefile.lean`: the five receipts under
`audit/receipts/` bind only commits `5b5d94ff` and `5f6d8d45` (toolchain
preflights and `Verity.Core`/infrastructure attempts from that earlier
tree). A DGX Spark build of these modules at commit
`ae04814c00cf7a92cc60311a2175f6395f4019e1` has now completed: job
`1212a583-d3c1-48f8-9edb-5a2bb31c17d2` on node `dgx-spark`, command
`lake build ParetoCreditVault.Audit.Spec.Predicates ParetoCreditVault.Audit.Spec.Units ParetoCreditVault.Audit.Common.Calls`,
exit 0 (succeeded, 64 s). Its terminal receipt, bound to that exact commit,
is stored at `audit/receipts/dgx-spec-modules-build.json`. It certifies
compilation of the infrastructure and spec modules only, not any proof.
(A duplicate submission of the identical immutable request, job
`c19d1907-6610-43b0-9879-3c497954b769`, failed during dependency cloning
with a git credential transport error before any compilation; it is a
submission flake, not a compile result, and is superseded by the succeeded
receipt above.)

## Frozen inputs

`artifacts.lock.json` records default-branch commits resolved at execution start.
The proof repository began at `5b5d94ff8ebc904be628e5a999f1b0532079cb0f`
with only README.md. Both proof and website repositories were private when checked.
Reference repositories are detached private local checkouts; no upstream changes.

The owner brief was read completely and matches its expected SHA256. PR111
head is `69fd37942352b9d5ccd1754e2d2efb63db4c6209`, merge
`c719a24cafbe87522537e42b898c7899f2a14a34`. Comparing the merge to the
frozen Solidity default commit changes only `tasks/cdo-factory.js`.
There is no change to the three selected contracts in that comparison.

The three selected source contracts, IdleCDOStorage, IdleCDOTranche and
GuardedLaunchUpgradable have been read. Third-party dependency bodies and
the complete prescribed reference surfaces remain to be read before model
implementation. `source-map.yaml` is a declaration inventory, not a completed
call/write graph. Of its 174 dispositions, 46 are `SPEC_DECLARED` (the two
slices above, pointing at declared-but-unproved predicates) and 128 remain
explicitly UNMAPPED.

Website PR427 is merged. The frozen default also contains PR438's authenticated
EIP report rendering fix and PR430's shared review-auth work. Those later
changes must be included when studying the EIP reference. PR426 remains open
and is outside this work.

## Slice 1: APR writes and live reads

Source: `contracts/strategies/idle/IdleCreditVault.sol`.

| Entry | Ordered behavior | Required branches |
| --- | --- | --- |
| setApr | read idleCDO; if nonzero require caller CDO or manager; read maxApr; enforce nonzero cap; write lastApr | CDO unset, CDO caller, manager caller, rejected caller, disabled cap, at cap, above cap |
| setAprs | write unscaledApr; internal setApr with original caller | both writes commit on success; first write rolls back on authorization/cap failure |
| setAprsWithBuffer | write unscaledApr; choose duration-zero branch or checked `unscaledApr * (duration + buffer) / duration`; internal setApr | zero duration skips arithmetic; sum overflow; product overflow; truncation; later authorization/cap rollback |
| setMaxApr | onlyOwner; write maxApr | owner, rejected caller, zero cap |
| getApr | return lastApr | current storage observation |

No running-epoch guard appears in these setters. Do not add one to the model.
The CDO `_setScaledApr` makes an external call to `setAprsWithBuffer`, so the
strategy sees the CDO as caller; direct manager setters retain manager context.
An owner of the CDO is not automatically an authorized direct strategy setter.

Relevant CDO paths:

- startEpoch -> `_calcInterest` -> `_getStrategyApr` -> strategy.getApr;
  checked signed adjustment plus clamp; add pending fees; clear adjustment.
- depositDuringEpoch -> `_calcInterest` -> live strategy.getApr; scaled interest
  contributes to both new shares and expectedEpochInterest.
- writeOffDeposit -> `_calcInterestWithdrawRequest` -> `_calcInterest` -> live
  strategy.getApr; subtract calculated interest from expectedEpochInterest.
- requestWithdraw -> `_calcInterestWithdrawRequest` and strategy.unscaledApr;
  request interest and normal/APR0 mode can depend on live setter writes.
- stop paths read unscaledApr for lastEpochApr and change both APR fields for
  the next epoch via `_setScaledApr`.

APR-1 is OPEN. The missing guard and live readers are a source observation,
not yet a valid-setup Solidity replay or checked model counterexample.

## Slice 2: combined recovery and claims

CDO.finalizeDefault:

1. Check owner/manager, skim raw CDO underlying to feeReceiver.
2. Execute strategy.finalizeDefaultRecovery in the same evolving world.
3. Waive performance/management/accrued fees and checkpoint timestamp.
4. Write BB returned NAV, AA as strategy balance minus BB; force accounting.
5. Clear expected interest/pending fees; open included claims/normal requests,
   disable new instant requests, close duration/end date, call scaled APR zero.

Strategy.finalizeDefaultRecovery:

1. Check CDO caller; perform recovery-initialization path; reject repeated
   finalization, non-default CDO, or nonzero recovery with zero recovery source.
2. Read active gross strategy-token balance and active interest from current CDO
   getters. Compute BB basis using saved NAV and APR split. Add current pending
   claim basis; reject zero total basis.
3. Add partial instant prefunding and already-reserved underlying exactly once
   to the external recovery amount. Compute checked `reserve * 1e18 / basis`.
4. Write finalization flags, reserve, multiplier and full epoch key. Rebalance
   CDO strategy tokens to active final NAV; compute BB's floored final NAV.
5. Pull external recovered underlying last. Failure must restore the entire
   transaction, including the earlier CDO donation skim and all token changes.

| Claim bucket | Payment path | Receipt/basis distinction |
| --- | --- | --- |
| post-default normal | postDefaultRequests, par reserve payment | already haircutted at request; no second multiplier |
| current default normal/APR0 | clear exact user/epoch, burn, reserve payment | APR0 claim interest has no receipt to burn |
| explicit-loss receipt | clear last request epoch, loss multiplier, funded payment | uses funded cash outside recovery reserve |
| old funded normal/APR0 | epoch eligibility, settle APR0, clear aggregate, funded payment | preserve separately funded liabilities |
| current applicable default instant | clear exact epoch; burn; reserve payment | full claim basis versus unfunded remainder |
| older funded instant | clear aggregate; burn; funded payment | may follow default instant payout in same call |

Zero-payout paths must still clear eligible receipts. Failed late payments must
restore every earlier clear/burn/payment in the transaction. The initial smoke
does not discharge arbitrary finite participant/claim-sequence obligations.

## Exception boundaries

`startEpoch` catches only failure of its external self-call
`sendFundsToBorrower`; earlier outer changes may persist after the catch handles
default. An exception in `_startEpochProgrammableBorrower` in the try success
body bubbles. The analogous stop success-body failures are not caught by the
catch for `getFundsFromBorrower`. Internal calls keep caller context; external
self-calls replace caller with CDO. Committed token/event observations must be
separate from attempted-call diagnostics.

## Additional protected writers to map

Include fee setters/accrual, management-fee timestamps, inherited rescue,
strategy rescue, strategy ERC20 transfer/transferFrom hooks, tranche mint/burn,
APR/cap/manager/borrower/CDO setters, epoch parameters/mode toggles, emergency
and restore paths, deposits, requests, settlements, defaults, finalization,
write-offs, allowances and wallet checks. Governance configuration review is
excluded but its executable authorization and accounting effects are not erased.
Unrestricted underlying rescue is incompatible with unconditional claim backing.

## Compute evidence

The mission reports compute policy `remote_required`; commands explicitly select
`REMOTE_BUILD_NODE_ID=dgx-spark` because the injected default is `auto`.
The stateless helper is installed. A private-source `lean --version` request was
accepted as job `81ccab1c-2faa-4e3f-bbed-c2069bcf170f`. It verified and unpacked
the private source archive, then failed (exit 1): no default Lean toolchain.
Archive SHA256 was
`797cab9b5634a910dfe61f087297b041cb3d21cbfec5165b4c4ef1584ef78a96` (987 bytes).
Its source identity is the README-only commit, not this later metadata commit.
The framework-pinned `lean-toolchain` file was then added for a new preflight;
the retry succeeded as job `cc429199-0692-4766-ad3a-2357ee279a16`, exit 0:
Lean 4.31.0, aarch64-unknown-linux-gnu, Lean commit
`68218e876d2a38b1985b8590fff244a83c321783`.
The exact receipt is `receipts/dgx-pinned-toolchain-preflight.json`. Its source is
the README-only base plus the one-file toolchain overlay, not a model build.

The committed Lean modules were then compiled on `dgx-spark` at commit
`ae04814c00cf7a92cc60311a2175f6395f4019e1`: job
`1212a583-d3c1-48f8-9edb-5a2bb31c17d2`, command
`lake build ParetoCreditVault.Audit.Spec.Predicates ParetoCreditVault.Audit.Spec.Units ParetoCreditVault.Audit.Common.Calls`,
exit 0. Receipt: `receipts/dgx-spec-modules-build.json`. This certifies that
`Units.lean`, `Predicates.lean` and `Calls.lean` (and, transitively,
`Verity.Core`) compile under the pinned toolchain; it is not a proof
artifact and certifies no guarantee. `Common/Arithmetic` and
`InfrastructureTrust` were not targets of this job and remain uncompiled by
any recorded job.

Both `bash` and `forge --version` preflights were rejected before acceptance:
HTTP 422, node allows only lake/lean entrypoints. An authorized Forge entrypoint
is needed. No heavy local fallback or SSH execution was used.

Solidity files require exactly 0.8.10. The repository's default Foundry config
requests Cancun, which must be reconciled with that compiler's supported EVM
targets using recorded actual-source build settings. No build has run yet.

## Next gate obligations

Finish prescribed reference/dependency reads; choose and record compiler settings;
complete source/spec/write/branch map and independent formal predicates; run
the actual-source build; execute both vertical slices and prove world rollback.
Only after those are accepted may the shared API and two model lanes start.

Reference reads completed so far: root/app AGENTS for website, EIP AGENTS,
Verity TRUST_ASSUMPTIONS, ARITHMETIC_PROFILE, REVERT_STATE_MODEL and Int256;
EIP Makefile and Lido lakefile. Core.lean has been partially read (including
storage lenses at lines 330–650), not completely. Remaining prescribed reference
files must still be read in full. No model worker has been started.

The pinned Int256 helper file contains native-backed simp facts and range
support. Imported definitions alone are not a trust failure, but proofs must
avoid acquiring those native facts as transitive dependencies. Reprove needed
facts with foundational-only proofs and inspect actual declarations; a text scan
or broad library claim cannot certify this boundary.
