# MU — upgraded legacy proxies

The generated lazy migration and all three successful strategy entry points
establish DeployState from the conditional legacy boundary. This establishes
deployment wiring, token consistency, initialized recovery and approvals;
it does not establish Inv' or economic claim backing.

## Storage boundary

The repository vendors only the audited IdleCreditVault implementation,
not the previous implementations of the live proxies. There is no old/new
source diff from which to prove their storage layout. **A-UPG-LAYOUT** is a
conditional assumption: a compatible implementation swap preserves legacy
wiring, token worlds, approvals, receipts and aggregates, and initializes
the added recovery/epoch-ownership storage to zero. Actual deployment
bytecode and the previous storage layout must be checked separately.

`Upgrade.LegacyUpgradeState` records deployment wiring, both A-TOK-1 token
predicates and deployment approvals, without assuming the recovery flag.
`NewWordsZero` records the hypothesized new fields: defaultRecoveryReserve,
defaultRecoveryPrice, defaultRecoveryEpoch, defaultRecoveryFinalized,
defaultInstantWithdrawsFinalized, defaultRecoveryInitialized,
withdrawsRequestsByEpoch, postDefaultRequests,
instantWithdrawsRequestsByEpoch, instantWithdrawClaimsByEpoch,
lossRecoveryPriceByEpoch and apr0RateByEpoch. These names are visible in
the audited declaration block (strategy L74–113); their presence here does
**not** prove they were all absent in every historical implementation.
APR0 user principal/settled amounts and apr0TotalPrincipal are retained,
so the closed-vault LegacyReset case is representable. A historical version
without APR0 support is the special case where those retained words are zero.
maxApr and unscaledApr are also retained; their historical classification
requires the missing old source. Generated model keys are symbolic and must
not be mistaken for the physical Solidity packed layout.

The source evidence for this boundary is the deprecated `canTransfer`
storage-compatibility notice at L65, the legacy per-epoch-ownership comment
at L416, and the lazy-initialization compatibility comment at L920–923.
They justify retaining legacy aggregate/user storage and isolating the
uninitialized recovery path. They do not identify the exact introduction
commit of every APR0/recovery field. A-UPG-LAYOUT supplies that missing
classification conditionally for each proxy's historical version.
Preservation of already stored APR0 interest is distinct from proving that
an old implementation recorded all interest owed: historical APR0 rates and
settlement semantics are not reconstructed by this migration proof.

## Source-level scenario classification

All three strategy entry points requestWithdraw, requestInstantWithdraw and
finalizeDefaultRecovery reach `_ensureDefaultRecoveryInitialized` after
their caller gate. A later failure rolls the whole transaction back: an
internal migration success alone does not mean the external call succeeds.

| Scenario | Reverting entries / migration behavior | DeployState established? | User value at risk |
|---|---|---|---|
| (a) Both pending totals zero | Migration passes in any phase; the complete public call can still fail a later guard | Yes after any successful requestWithdraw, requestInstantWithdraw or finalizeDefaultRecovery; not after a reverted call | Retained receipts still need cash/share backing and correct APR0 epoch classification |
| (b) Running epoch, pending normal > 0 | Both request entries revert at migration; partial normal funding and positive-loss allocation also revert. Exact full funding remains possible | No through the reverted entries | Withdrawal/loss/default processing can stall when full repayment is unavailable |
| (c) Closed, not defaulted, pending normal/APR0 > 0, instant = 0 | Migration clears pendingWithdraws and apr0TotalPrincipal; the generated zero-amount request succeeds in the witness. Backed APR0 claim pays; unbacked claim reverts | Yes after a successful migrating public call; current Inv' fails in LegacyReset after reset | APR0 principal and shares remain recorded; closure supplies no cash. No demonstrated deletion |
| (d) Pending instant > 0 | Migration and entries reaching it revert even when closed. Authorized collectInstantWithdrawFunds can fully fund the total without migration | No until a subsequent successful migrating public call | Instant receipts/later migration can stall; zero new epoch buckets do not reconstruct historical ownership |
| (e) Defaulted legacy state | Nonzero pending normal blocks migration/finalization. With both pending totals zero migration passes; funded current-stamp APR0 witness finalizes, then its claim reverts at L778 | No in the pending veto; yes after successful zero-pending finalization, including the funded APR0 witness | Default/loss processing can stall; retained APR0 principal 200 is unclaimable in the conditional witness despite cash/shares 200 |

Zero pending totals are sufficient to pass the migration guard, but do not
alone guarantee claimability. The eighth Solidity test constructs a funded
APR0 receipt with current-epoch stamp and zero pending/APR0 aggregates.
Default finalization succeeds, then `_claimDefaultedWithdrawRequest` L778
subtracts the retained principal from pendingWithdraws = 0 and reverts with
Panic(0x11). Strategy cash and user shares remain 200, but the funded claim
is routed through the default-epoch path and cannot reach its funded payout.
This is a conditional storage-state counter-scenario; reachability from a
particular historical implementation is not proved. It is precisely why the
client must verify APR0 epoch classification instead of treating zero
aggregate counters as a full legacy checkpoint.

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

Upgrade only after the old implementation successfully stops the epoch and
fully funds all pending normal and instant requests. At the swap require
pendingWithdraws = pendingInstantWithdraws = 0, no unresolved default or
loss, and validate cash backing and strategy shares for all surviving
receipts, including APR0 principal and interest. Execute and verify a
successful authorized migrating call before resuming operations, checking
defaultRecoveryInitialized = true and canTransfer = false. Merely observing
epochEndDate = 0 does not certify funding. Do not rely on the closed-vault
aggregate reset to resolve an unfunded default.

For transfer to the stronger PR #22 invariant, also verify that APR0 request
stamps are within range and that a nondefaulted closed vault has no
current-epoch APR0 principal. A stopped old vault whose aggregate is zero
but whose current principal sum is nonzero needs separate remediation or
an explicitly weaker checkpoint; the aggregate counter alone is inadequate.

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
boundary, including both A-TOK-1 sums over Fin (2^160), for the funded default
counter-scenario. `defaulted_funded_apr0_finalize_succeeds`,
`defaulted_funded_current_apr0_claim_reverts` and
`defaulted_funded_current_apr0_backing_remains` prove successful generated
finalization, later claim rejection, and retained cash/shares/principal.
A-TOK-1 does not exclude either counter-scenario.

All 47 new theorems are listed in `Source/AxiomsTrack/Upgrade.lean`; the
single MU [full-build receipt](../receipts/mission-MU-c1df8f9-build.json)
and [axiom transcript](../receipts/mission-MU-c1df8f9-axioms.txt) record a
successful 1472-job library build with no errors or sorry warnings.
No edits are made to Invariant.lean or Source/Axioms.lean. Historic layout,
live-bytecode identity, old-history reachability, unrecorded historical
interest and the full post-upgrade Inv' checkpoint remain conditional/open.
PR #22's stronger clauses need the checks below rather than an unconditional
upgrade-establishment claim.

The PR #22 branch was inspected separately without changing this track's
base. Its `APR0StampRange` requires inherited stamps no later than the
strategy epoch and a zero stamp when principal is zero; migration changes
neither stamp, so compatible layout alone does not establish it.
`PhaseAPR0Accounting` still requires exact open-bucket equality when not
defaulted: clearing the aggregate while retaining current-epoch principal
does not satisfy that arm. `ClosedPoolAPR0` additionally requires a zero
current-principal sum after nondefaulted closure; migration does not advance
the strategy epoch, so the same LegacyReset fixture needs a reachability
exclusion or a different closed-legacy boundary. A successful old stop must
be checked for its epoch advance and APR0 settlement, not just funding.
`CollectedInstantReserveBacking` requires pending instant funding no greater
than the epoch bucket. A legacy pending instant total with zero new bucket
fails that prerequisite. At this legacy boundary, pending instant zero together with zero new
bucket/reserve makes it vacuous; it does not prove backing of old
funded-unclaimed instant receipts. In the inspected
PR head this last predicate is defined for closure obligations, rather than
being a field of the final Inv' declaration.

## Solidity replay

`forge test --match-contract UpgradePathTest -vv` passed all eight tests on
Spark (Solc 0.8.10). `tests/solidity/UpgradePath.t.sol` inherits the audited
strategy unchanged and seeds the conditional legacy storage projection; it
does not claim to execute a historical proxy swap. The tests replay all five
scenario classes, the running full-funding escape, normal/instant/APR0
claimability with backing, rollback of an unbacked APR0 claim, and the
defaulted zero-pending/current-stamp APR0 claim veto despite cash backing.
