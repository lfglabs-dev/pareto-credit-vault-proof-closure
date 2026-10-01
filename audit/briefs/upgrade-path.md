# MU — upgraded legacy proxies

The generated lazy migration and all three successful strategy entry points
establish DeployState from the conditional legacy boundary. This establishes
deployment wiring, token consistency, initialized recovery and approvals;
it does not establish Inv' or economic claim backing.

## Storage boundary

Upstream Idle-Labs/idle-tranches history shows append-only storage in the legacy range
`33420548..03b99a01`. FalconX strategy `0x17e9ab2992dfecbe779a06a92a6cdb9fe6aeeef3`
answers `apr0RateByEpoch`, `apr0TotalPrincipal` and `maxApr`, but reverts on
`defaultRecoveryReserve`, `withdrawsRequestsByEpoch`, `postDefaultRequests`,
`lossRecoveryPriceByEpoch` and `defaultRecoveryInitialized`. The live implementation
therefore lies between those upstream revisions. APR0 rate slot 220 exists since
`14752f63`; it is retained. The zeroed fields (222–225, 1225001, 226–231) first appear
at `03b99a01` or later. **A-UPG-LAYOUT** remains only for live-bytecode identity (CQ-3),
rather than missing upstream layout history.

`Upgrade.LegacyUpgradeState` records wiring, both full-domain A-TOK-1 predicates,
approvals and NewWordsZero. APR0 user data, rates, maxApr, unscaledApr and legacy
aggregates remain arbitrary. Generated keys are symbolic, not physical packed Solidity
slots. Migration does not reconstruct unrecorded historical interest.

## Source-level scenario classification

All three strategy entry points requestWithdraw, requestInstantWithdraw and
finalizeDefaultRecovery reach `_ensureDefaultRecoveryInitialized` after
their caller gate. A later failure rolls the whole transaction back: an
internal migration success alone does not mean the external call succeeds.

| Scenario | Behavior | Review classification |
|---|---|---|
| (a) Both pending totals zero | Migration passes in any phase; successful complete entries establish DeployState | Proved; receipt backing remains separate |
| (b) Running, pending normal > 0 | Requests, partial funding and positive-loss allocation revert; exact full funding is possible | Operational precondition (high) |
| (c) Closed, not defaulted, pending normal/APR0 > 0, instant = 0 | Reset preserves principal/shares; backed claim pays | Reachable; “breaks Inv'” is an artifact of current Inv', requiring PR #22 closed-pool clause |
| (d) Pending instant > 0 | Migration reverts until authorized full instant funding | Operational precondition |
| (e) Defaulted, pending normal > 0 | Migration/default finalization permanently blocked | Operational precondition; finding-level if a live vault is already defaulted |
| (e′) Zero pending, current-stamp APR0 | Harness finalizes then claim underflows despite backing | Storage-only artifact, unreachable from known legacy code |

Scenario (e′) is a storage-only artifact, unreachable from known upstream legacy code.
The harness `markApr0FundedWithoutEpochAdvance` creates a current-stamp APR0 receipt
after zeroing pending/APR0 aggregates. In legacy code, pendingWithdraws decreases only
through collectWithdrawFunds in a successful stopEpoch, whose deposit advances
epochNumber; the default catch path clears apr0TotalPrincipal but leaves
pendingWithdraws >= principal. The generated witness still proves finalization followed
by claim underflow despite backing, but does not establish a reachable protocol finding.

Legacy-default trap: once defaulted with pendingWithdraws != 0, migration reverts
forever: no path clears pendingWithdraws without a running epoch, so
finalizeDefaultRecovery can never succeed. In the reviewed FalconX snapshot (epoch
running, 31.1M pending), borrower default after upgrade and before full funding
permanently blocks default recovery.

`collectWithdrawFunds` L416 forbids partial legacy funding; exact full funding
is permitted at L427–431. `previewLossAdjustedWithdrawFunds` L453 rejects
positive-loss allocation to nonzero pending legacy receipts while
uninitialized (zero-loss and zero-pending branches precede this guard).
Consequently a mid-epoch upgrade can block the loss
stop/default recovery route precisely when the borrower cannot repay in full.
This is an operational liveness risk, not evidence that migration confiscates
recorded user principal.

## Receipts, APR0 and backing

Migration writes four scalar fields only (L924–935). In particular it does
not delete withdrawsRequests, instantWithdrawsRequests, lastWithdrawRequest,
apr0Users, or user strategy-token balances. The existing generated
`Invariant.LegacyReset` succeeds with pending normal/APR0 principal 200 and
retains the user principal. `_claimFundedWithdrawRequest` L320–349 explicitly
adds still-open APR0 principal even when settlement skips the current epoch,
and burns the corresponding shares. A closed pool bypasses the epoch wait.
These facts establish that aggregate reset is not itself receipt deletion.
An actual successful payout additionally needs strategy shares, enough
underlying, and no conflicting reserve. A-TOK-1 constrains balance sums
against token supply; it does not constrain strategy cash against receipts.

## Client operational precondition

Execute the funded legacy `stopEpoch` and `upgradeTo` in a single multisig batch,
asserting `pendingWithdraws()==0 && pendingInstantWithdraws()==0` at the swap. Validate
cash/share backing of retained receipts and verify a successful authorized migrating
call with defaultRecoveryInitialized = true and canTransfer = false before resuming. A
closed flag alone does not certify funding. Do not use the closed reset to resolve an
unfunded default.

## Machine-checked closure and limits

`Upgrade.successful_migration_deployState` proves establishment by every
successful generated helper execution from LegacyUpgradeState. The full
strategy calls are covered universally by
`first_requestWithdraw_deployState`, `first_requestInstantWithdraw_deployState`
and `first_finalizeDefaultRecovery_deployState`, in the linked generated
execution context. Success is a premise, not a liveness guarantee. These
results exit the strategy hop and establish the complete parent DeployState.
`migration_preserves_nonaggregate` proves that only the four migration
scalar keys can change; user normal/instant/APR0 data is preserved.

`Scenarios.closed_legacy` discharges both full-domain A-TOK-1 components,
wiring, approvals and NewWordsZero for the closed APR0 counter-scenario.
The existing `LegacyReset.before_inv'` holds before migration;
`Scenarios.closed_reset_not_inv'` proves current Inv' fails afterward because
aggregate zero differs from retained current-epoch principal 200.
`closed_reset_keeps_principal`, `closed_claim_pays_principal` and
`unbacked_closed_claim_reverts` distinguish preservation, backed payout and
lack of backing. `funded_legacy_normal_claim_pays` and
`funded_legacy_instant_claim_pays` execute generated legacy claims.

`Scenarios.defaultedFundedApr0_legacy` also discharges the whole legacy
boundary, including both A-TOK-1 sums over Fin (2^160), for the storage-only e′ funded default
artifact. `defaulted_funded_apr0_finalize_succeeds`,
`defaulted_funded_current_apr0_claim_reverts` and
`defaulted_funded_current_apr0_backing_remains` prove successful generated
finalization, later claim rejection, and retained cash/shares/principal.
A-TOK-1 does not exclude either counter-scenario.

All 48 track theorems are listed in `Source/AxiomsTrack/Upgrade.lean`; the
single MU [full-build receipt](../receipts/mission-MU-c1df8f9-build.json)
and [axiom transcript](../receipts/mission-MU-c1df8f9-axioms.txt) record a
successful full library build with no errors or sorry warnings.
No edits are made to Invariant.lean or Source/Axioms.lean. Live-bytecode identity (CQ-3), unrecorded historical interest and the full post-upgrade Inv' checkpoint remain open. Upstream append-only layout is established by history; it is no longer a missing-source condition. The e′ witness is unreachable from known legacy code. PR #22 is not merged here: `closed_reset_not_inv'` must be adapted when its Inv' rename and closed-pool clause land. Success establishes DeployState, not a blanket Inv' checkpoint.

## Solidity replay

`forge test --match-contract UpgradePathTest -vv` passed all eight tests on
Spark (Solc 0.8.10). `tests/solidity/UpgradePath.t.sol` inherits the audited
strategy unchanged and seeds the conditional legacy storage projection; it
does not claim to execute a historical proxy swap. The tests replay all six
scenario classes, the running full-funding escape, normal/instant/APR0
claimability with backing, rollback of an unbacked APR0 claim, and the
storage-only e′ defaulted zero-pending/current-stamp APR0 artifact.
