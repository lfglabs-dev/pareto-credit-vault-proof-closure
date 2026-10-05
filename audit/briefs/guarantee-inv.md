# INV-1: deployment and inductive invariant

Status: OPEN. [M4-9 plan](../missions/M4-9-plan.md) is binding.
`InvD = DeployState ∧ Inv'` now strengthens the ten-clause `Phase4Inv'` with
`RunningPaused`: `isEpochRunning != 0 -> _paused != 0`, and distinct AA/BB
tranche addresses. The ten-clause domain
and its historical laws are explicitly named `Phase4InvD`.

Both new fields are established from fresh generated deployment. Slot 286 is
added to the existing initialization scalar frame; `Deployment.run_runningPaused`
and `run_initialInvD` use that checked frame without an extra phase premise.
`Deployment.Witness.after_InvD` applies the universal theorem to the existing
kernel-checked complete deployment and every distinctness hypothesis.
`run_fresh_distinct` derives `aa != bb` from its existing Pairwise premise and concludes
strengthened InvD. `run_initialInvD` takes `aa != bb` where its individual wiring
premises do not imply it, and derives post-initialization distinctness using `run_aa_field`
and `run_bb_field`. `DeployState` itself is unchanged; distinctness is a
proved/transported field of `Inv'`, not an implicit new A-DEPLOY-1 assumption.

| Entry / obligation | Status on strengthened InvD | Evidence / exact remaining goal |
| --- | --- | --- |
| Fresh deployment | PROVED | `Deployment.run_initialInvD`, `run_runningPaused`, `Witness.after_InvD` |
| Strategy mint / burn | PROVED | `mintStrategyTokens_preserves_InvD`, `burnStrategyTokens_preserves_InvD`; `strengthenedMint_nonvacuous`, `strengthenedBurn_nonvacuous` check nonzero success with all entry hypotheses |
| CreditDepositRunningCE / EpochDepositRunningCE | EXCLUDED | `excluded_runningPaused`, `excluded_InvD`; running = 1 and paused = 0 in the actual historical pre-states |
| Epoch depositAA / BB | MISSING price checkpoints; PROVED all nonprice clauses | `epoch_depositAA_not_running`, `epoch_depositBB_not_running`, corresponding `*_preserves_runningPaused`; merged success/frame summaries and pre-InvD, faithful context, zero keyring, actual success. Distinct-tranche establishment and all four deposit/mint/burn frame transports are proved; AA and BB price-checkpoint composition remains open |
| Base credit depositAA / BB | MISSING price checkpoints; PROVED all nonprice clauses | `credit_deposit*_not_running`, `*_preserves_runningPaused`, `*_preserves_distinctTranches`; the generated successful whenNotPaused gate supplies unpaused = 0. Full AA and BB price-checkpoint composition remains open |
| depositDuringEpoch | PROVED all strengthened nonprice clauses; EXCLUDED price (CE-4) | `depositDuringEpoch_preserves_nonprice_keyring`: arbitrary allowed/revert oracles, faithful base context, strengthened pre-InvD and actual generated success. Live-keyring nonzero witness covers every premise; `depositDuringEpoch_price_counterexample_InvD` checks paused CE-4 on strengthened InvD |
| Pause / unpause / emergency shutdown | PROVED running clause; MISSING full InvD | `InvariantRunningControls`: before-unpause forces not running; pause and both shutdown branches force paused; actual unpause preserves not running. Kernel witnesses cover all hypotheses and both shutdown flags / prior-pause branches |
| Strategy funding, normal/instant requests and instant claims | PROVED | `InvariantRunningEntries` lifts both collections, both strategy requests, strategy instant claim and CDO instant claim to full strengthened InvD; all-hypothesis kernel witnesses check nonzero collection/request amounts and actual claims |
| Strategy/CDO normal claims | MISSING full closure; arbitrary-state domain obstruction | DefaultedClosedClaimCE pre-state is unreachable: finalized implies defaultRecoveryEpoch = epochNumber. Loss-price/default-phase establishment and full composition remain open. |
| CDO requestWithdraw | MISSING | B3 both dispatches, requester stamp and full composition under A-CDO-SELF-1 |
| stopEpoch / duration | MISSING | B4 every non-default, loss, minted and borrower-default branch |
| finalizeDefault / recovery | REFUTED on current domain; MISSING repair | B5 actual recovery inflow and self-allowance domain; A-INV-COLLECTED-1 remains explicit |
| startEpoch / first deposit / episodes | MISSING | B6 universal closure and A-P1/A-P3 composition; PRICE-1 unchanged |
| Oracle-aware counterparts | PROVED eight gate/frame laws; MISSING six ledger/reserve/nonprice laws | `InvariantRunningKeyring`: arbitrary allowed/revert oracles, strengthened pre-InvD, faithful base context and successful generated keyring entry; two live-keyring witnesses. Exact residuals in A-M3a-1 |

`DepositAliasCE.depositAA_breaks_RunningInvD` preserves the kernel-checked
obstruction on the intermediate running-paused domain. AA and BB both point
to address 1; the generated epoch depositAA succeeds with the faithful context
and zero keyring, then the shared supply increase defeats BB's checkpoint.
`DepositAliasCE.excluded_InvD` proves that this pre-state fails the new
tranche-distinctness field. No deployment reachability or Solidity exploit is
asserted. Full ordinary-deposit preservation on the strengthened domain remains
unproved; its exact remaining price/APR0/receipt/reserve obligations are above.
`InvariantRunningControls` checks the actual generated before-unpause, pause,
unpause and emergency-shutdown bodies. The public control laws prove only the
running/paused clause; they do not assert full invariant preservation. Every
new law has an actual-success kernel witness; shutdown covers both values of
its allow flag and both prior-pause branches. These universal control-clause
laws need no deployment/context hypotheses, and their support witnesses do
not assert deployment reachability.
`InvariantRunningEntries` composes the checked historical laws with the actual
caller-slot and address frames. All six public laws preserve full strengthened
`InvD`. Every law has a concrete generated-entry success witness, including
faithful context for normal requests and the non-self recipient facts.
The collection witnesses use amount 1, normal requests 1,000,000, instant
requests 1,000,000,000 and instant claims the existing 200-share receipt.
`invD_pause_repair` constructs support states with paused = 1 and preserves
all historical fields; no deployment reachability is asserted for these states.
`InvariantOrdinaryPrice` proves `credit_accounting_preserves_checkpoints` and
`epoch_accounting_preserves_checkpoints` on the actual generated accounting
bodies, under faithful context, existing CDO wiring, tranche distinctness and
pre-checkpoints. It also proves checked virtual-price flooring and selected
mint checkpoint arithmetic. The internal mint law explicitly requires the
saved selected price to equal the observed mint price; this holds in its
nonempty witness and is not asserted as a public deposit premise. Empty-tranche
accounting/shutdown and the remaining transfer/mint/tail composition are still
MISSING for full deposit closure. The two accounting non-vacuity witnesses
check every hypothesis and both post-checkpoints; support witnesses check all
scope, observation, arithmetic and actual-success hypotheses of the new helpers.
`InvariantOrdinaryReserve` proves `*_preserves_reserve` and
`*_preserves_nonprice` for all four entries. These laws include every current
`Inv'` clause except the two price checkpoints. Actual successful ERC20
transfer bounds and token consistency prevent receiver addition wrap; tranche
mint cash monotonicity also covers tranche/underlying aliasing.
All four `*_nonprice_nonvacuous` witnesses include all entry hypotheses and
the complete post-nonprice conjunction at amount 1,000,000.
`ordinary_cash_support_nonvacuous` checks all scope/context predicates of the
internal cash helpers and actual generated helper successes.

`InvariantOrdinaryDeposit` proves `*_preserves_epochNumber` and
`*_preserves_ledger` for all four base-credit/epoch AA/BB entries. The ledger
laws include deployment, fee, phase APR0, no orphan receipts, instant epoch
totals, CDO receipt exclusion, stamp range and closed pool.
`*_ledger_nonvacuous` witnesses include every entry hypothesis and the complete
post-ledger conjunction; `ordinary_deposit_transport_support_nonvacuous` checks
every scope/phase hypothesis of the model transport helpers.
The four `*_strengthened_nonvacuous` deposit witnesses check all public-entry
hypotheses, nonzero successful amounts, pre-running = 0, and both new post-clauses.
`RequestNonvacuity.normal_repaired_nonvacuous` now checks `RefinesPareto`
in addition to every other historical normal-request entry hypothesis.

The distinct-tranche increment passed targeted Spark build of `AxiomsTrack.Inv`
and `Upgrade` (1396 jobs, exit 0), including `InvariantRunning`, the alias
witness and `Deployment`. New axiom reports use only
`propext`, `Classical.choice`, and `Quot.sound`. This is a targeted incremental
check; the inherited Phase A receipt does not validate the new Phase B code.
A full build and sole M4 receipt are required on the final Phase B head.

Historical Phase 4 coverage (PR #22): OPEN. The laws below are on `Phase4InvD`; they are a proof foundation, not full preservation on the strengthened domain.
`Phase4InvD` now combines `DeployState` with the repaired ten-clause `Phase4Inv'`.
The historical equality-only predicate is named `CandidateInvD`.
PRICE-1/A-P1 remains open and CE-4 is retained.

The repaired domain includes `APR0StampRange` (every stamp is bounded by the
strategy epoch and zero principal has zero stamp), `PhaseAPR0Accounting`
(equality before default, an upper bound after default), and `ClosedPoolAPR0`
(zero aggregate and open principal when closed without default). Full sums
range over `Fin (2^160)`. `Deployment.run_initialPhase4InvD`, `run_initialPhase4Inv'` and
`run_fresh_distinct` establish these clauses from fresh generated deployment.
Deployment also establishes `CollectedInstantReserveBacking`; its induction
is separate and remains A-INV-COLLECTED-1, linked to RECOVERY-1/LOSS-1.
The source helper `_defaultPrefundedInstantReserve` is base IdleCreditVault
logic, in scope for AA-only vaults.

| Coverage | Status | Evidence and limits |
| --- | --- | --- |
| Fresh deployment | PROVED | `Deployment.run_initialPhase4InvD`, `run_fresh_distinct`; fresh storage and reviewed address distinctness |
| Strategy mint/burn | PROVED | `mintStrategyTokens_preserves_Phase4InvD`, `burnStrategyTokens_preserves_Phase4InvD` |
| Strategy normal/instant fund collection | PROVED | `CollectionClosure.strategy_collectWithdrawFunds_preserves_Phase4InvD`, `strategy_collectInstantWithdrawFunds_preserves_Phase4InvD`; all successful amounts |
| Strategy instant request | PROVED | `InstantRequestClosure.strategy_requestInstantWithdraw_preserves_Phase4InvD`; receipt user distinct from CDO |
| Strategy normal request | PROVED | `NormalRequestClosure.strategy_requestWithdraw_preserves_Phase4InvD`; faithful linked context and receipt user distinct from CDO; recipient addition bound derived from actual success |
| Strategy and CDO instant claims | PROVED | `InstantClaimClosure.strategy_claimInstantWithdrawRequest_preserves_Phase4InvD`, `cdo_claimInstantWithdrawRequest_preserves_Phase4InvD`; all successful branches |
| Strategy and CDO normal claims | PROVED components / MISSING full closure | `NormalClaimClosure.*_preserves_reserve` and `*_preserves_stamp`, `*_preserves_instant_epochs` and `*_preserves_closedPool` cover every payout branch; APR0 phase accounting and full composition remain open |
| depositDuringEpoch | PROVED all nonprice clauses / EXCLUDED price checkpoint | `DepositClosure.depositDuringEpoch_preserves_nonprice` combines the ledger and reserve laws; deployment, fee, phase APR0, no orphan receipts, instant epoch totals, reserve, CDO receipt exclusion, stamp range and closed pool; faithful context, zero keyring, pre-Phase4InvD and actual success; CE-4 retains the price exception |
| First deposit and episode composition | MISSING | Universal first-deposit establishment and A-P1/A-P3 episode discharge |
| CDO requestWithdraw (normal and instant dispatch) | PROVED components; MISSING full Phase4InvD | `CdoRequestClosure.cdo_requestWithdraw_preserves_cdoNoReceipts` under A-CDO-SELF-1 and `cdo_requestWithdraw_preserves_foreign_stampRange` for every user distinct from the requester. Faithful linked context, zero keyring, pre-Phase4InvD and actual success. `cdo_requestWithdraw_receipt_nonvacuous` checks a nonzero success under all context hypotheses. Requester stamp update and full repaired invariant composition remain open |
| CDO base credit depositAA/BB | MISSING | Running-state epoch transition exposes an insufficient domain; `CreditDepositRunningCE` |
| Epoch depositAA/BB | MISSING / checked domain obstruction | `EpochDepositRunningCE.epoch_depositAA_breaks_Phase4InvD` and `epoch_depositBB_breaks_Phase4InvD` execute both generated epoch overrides from repaired Phase4InvD while running with APR0 total 200, epoch/stamp 0. Both succeed and advance epoch to 1 without clearing total or stamps. Full preservation is false on the current arbitrary-state domain; public-entry phase/gate relations and their induction remain open |
| stopEpoch / stopEpochWithDuration | MISSING | All normal, loss, minted and default branch preservation and wrapper composition |
| finalizeDefault / finalizeDefaultRecovery | MISSING | Full collected/funded cash ledger and actual recovery inflow obligations; named backing alone is insufficient on arbitrary Phase4InvD |

The deposit reserve law composes the existing generated CDO Hoare proof with a
monotone cash relation. Successful transfers derive recipient non-wrapping
from full token consistency. The zero reverse allowance forces a strategy
source to transfer zero. Checked tranche mints preserve cash even when the
tranche aliases the underlying token or liquidity-sink address. No extra
cash, borrower, fee-receiver or receipt-user separation premise is added.
`DepositClosure.depositDuringEpoch_nonprice_nonvacuous` checks amount 1,000,000
with the faithful context and zero keyring.

Every full preservation law above has a kernel-checked nonzero success from
repaired `Phase4InvD`: the `*_repaired_nonvacuous` theorems in
`StrategyShareNonvacuity`, `FundingNonvacuity`, `RequestNonvacuity` and
`ClaimNonvacuity`. Repaired success witnesses also cover CDO requests, all four
ordinary deposits, depositDuringEpoch and both finalization entries.
`FundedTranchesNonvacuity.stop_nonvacuous` starts with AA and BB supplies 50,
real underlying supply 1,000 and active strategy shares 100.
`FundedStopNonvacuity.stop_repaired_nonvacuous` and
`FundedDurationNonvacuity.duration_repaired_nonvacuous` validate the funded
normal stop and duration successes. A successful example is not a universal
preservation law.

| Historical witness | Classification and checked treatment |
| --- | --- |
| ClaimPhaseCE (a) | EXCLUDED by `excluded_closedPool` / `excluded_Phase4InvD` |
| StopPhaseCE (b) | Expected reachable borrower-default accounting; `before_Phase4InvD`, `after_phaseAPR0` and `phase_nonvacuous` establish the repaired inequality; not an exclusion or finding |
| FutureAprRequestCE (c), FutureCdoRequestCE (e) | EXCLUDED by `excluded_stampRange` / `excluded_Phase4InvD` |
| FinalizeReserveCE (d) | EXCLUDED from Phase4InvD plus A-INV-COLLECTED-1 by `excluded_finalization_domain`; not excluded by Phase4InvD alone |
| AprPrepareCE, EpochAdvanceCE, SendReserveCE, ReserveDefaultCE | Internal-call-boundary accounting facts, not public-entry invariant refutations |

Earlier `ReserveCE`, `TokenOverflowCE` and `RequestResetCE` pre-states also fail
`DeployState`, as their `before_not_deployState` lemmas show. They do not refute
preservation on the current deployment domain.

Four additional witnesses delimit the current arbitrary-state domain. They
are generated-model successes with full repaired pre-Phase4InvD and failed post-Phase4InvD;
none asserts deployment reachability or a protocol exploit:

- `CreditDepositRunningCE.credit_depositAA_breaks_Phase4InvD` and
  `credit_depositBB_breaks_Phase4InvD`: base credit entry advances epoch 0 to 1 while
  APR0 total 200 and user stamp 0 remain, leaving current open principal zero.
- `EpochDepositRunningCE.epoch_depositAA_breaks_Phase4InvD` and
  `epoch_depositBB_breaks_Phase4InvD`: both epoch overrides also succeed on the running
  APR0 state and produce the same total-200 / epoch-1 / current-principal-zero
  failure. The epoch wallet and donation prelude does not exclude this witness.
  The public-entry phase and ordinary-deposit gating domain is unproved.
- `CurrentLossClaimCE.cdo_claimWithdrawRequest_breaks_Phase4InvD`: running epoch 1,
  defaulted 0 and current-epoch lossRecoveryPrice 1e18 allow a successful loss
  claim that clears current user principal but leaves total 200. The required
  relation between recovery-price epochs and APR0 phases is unproved.
- `FinalizeSelfRecoveryCE.cdo_finalizeDefault_breaks_collected_domain`: pre-Phase4InvD plus
  collected backing permits strategy self-recovery with self-allowance 1;
  actual cash remains 1 while recorded reserve increases to 2. The deployed
  allowance/cash-inflow domain obligation is unproved. No new exclusion is
  assumed to bypass this witness.

The final receipt records a complete Spark `ParetoCreditVault` build and all
printed axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
PR #22 is a partial increment; INV-1 remains OPEN.

M4-8 integration with KR2: `config_Phase4InvD` transports the historical ten-clause domain;
`config_InvD` additionally transports running/paused and distinct tranches. Live-keyring CE-4
and request witnesses are explicitly Phase4InvD witnesses. `InvariantRunningKeyring`
adds arbitrary-oracle AA/BB not-running, running/paused, distinct-tranche and strategy
epoch-number laws with live-keyring, nonzero-amount witnesses covering all hypotheses.
Six strengthened ledger/reserve/nonprice obligations remain on the legacy zero-keyring
model, as listed in A-M3a-1. INV-1 remains OPEN.

M4-8 live-domain audit: `CurrentLossClaimPausedCE.cdo_claimWithdrawRequest_breaks_InvD`
starts in current InvD with paused = 1 and breaks phase APR0 accounting.
`FinalizeSelfRecoveryPausedCE.cdo_finalizeDefault_breaks_collected_domain` starts in
current InvD and satisfies collected-instant backing, but declares a recovery inflow
from the strategy itself and breaks reserve coverage. Both execute the generated
entry bodies and remain live counterexamples until loss-price epoch and allowance
clauses exclude them. Pausing does not repair these obstructions. They are arbitrary
state domain findings; deployment reachability is not asserted.

M4-8 clause (vi) candidate: `LossPriceEpochs` requires every nonzero strategy
lossRecoveryPriceByEpoch word (slot 230) to have epoch strictly below epochNumber
(slot 216), with no default disjunct. `LossPriceInvD = InvD ∧ LossPriceEpochs`
remains an explicitly separate candidate: full fresh establishment, mint/burn
preservation, normal-claim frame preservation, and exclusion of both current-loss
witnesses are checked. Its global adoption and full stop/duration preservation
remain missing. The collection prefix writes the current loss-price epoch; the
surrounding successful stop advances it before returning.

`DefaultedClosedClaimCE.cdo_claimWithdrawRequest_breaks_lossPriceInvD` records an arbitrary-state domain obstruction to full
normal-claim closure on this candidate. Every loss price is zero. The
pre-state satisfies InvD with defaulted=1, epochEndDate=0, strategy epoch/principal
stamp=1, principal/APR0 total=200, recovery finalized=1, defaultRecoveryEpoch=0.
The generated normal claim succeeds and clears current principal while retaining
total=200, violating the defaulted APR0 bound. This is an arbitrary-state domain
obstruction; the pre-state is unreachable in the reference source: finalization sets
`defaultRecoveryEpoch = epochNumber`, and finalized recovery blocks subsequent
strategy deposits/requests that could advance the epoch (IdleCreditVault.sol
L247, L303, L690-L693). Here finalized = 1 but recovery epoch = 0 and epochNumber = 1. Required repair: an
appropriate defaulted/closed APR0 phase clause, its establishment/preservation,
and then full normal-claim composition. Adding the strict loss-price clause alone
cannot close that theorem.

| Candidate clause / entry | Coverage | Remaining goal |
| --- | --- | --- |
| Fresh deployment of loss-price clause | PROVED | Full generated run and all-hypothesis witness |
| Strategy mint / burn on LossPriceInvD | PROVED | Nonzero kernel witnesses |
| Normal strategy/CDO claim loss-price clause | PROVED | Generated frames; full InvD remains MISSING; unreachable arbitrary-state obstruction |
| CurrentLossClaimCE and paused variant on LossPriceInvD | EXCLUDED | Current price epoch equals epochNumber |
| Defaulted/closed normal claim on LossPriceInvD | MISSING | DefaultedClosedClaimCE is an arbitrary-state domain obstruction with unreachable pre-state (finalized implies equal recovery/current epochs); phase repair required |
| Full stop / duration and global adoption | MISSING | Complete transaction boundary, including loss branch |

The salvaged `a652955` price file supplies `EmptyMintPriceBound`, generated
accounting establishment and `mint_observation_bound`, with the controller's
empty/nonempty tactic fixes. `InvariantDepositPrice` now composes the generated accounting, transfer, actual
checked mint and tail into full current InvD for ordinary credit AA/BB deposits
and legacy zero-keyring epoch AA/BB deposits. All four have nonzero-amount kernel
witnesses covering every hypothesis. Selected and unselected checkpoints,
internal generated core/tail fragments and surrounding frame helpers have checked
support witnesses. The six strengthened arbitrary-oracle ledger/reserve/nonprice
sites listed in A-M3a-1 remain open. Credit entries require no keyring-zero premise.

| Current ordinary deposit entry | Coverage | Domain |
| --- | --- | --- |
| Credit depositAA / depositBB | PROVED full InvD | RefinesPareto, pre-InvD, actual generated success |
| Epoch depositAA / depositBB | PROVED full InvD | RefinesPareto, pre-InvD, keyring = 0, actual generated success |
| Arbitrary-oracle epoch depositAA / depositBB | PARTIAL | Eight gate/frame laws; six ledger/reserve/nonprice compositions pending |

M4-9 item 2 support: `InvariantTrancheConsistency` defines the separate candidate
`TrancheInvD = InvD ∧ TrancheConsistency`, with complete-address-domain
TokenConsistency for AA and BB at OZ slots 0/2. `Deployment.run_trancheConsistency`
establishes it through the full generated deployment;
`Witness.tranche_deployment_nonvacuous` includes fresh storage and actual complete
deployment success. The active tranche `transfer`, `transferFrom` and `approve`
laws preserve TokenConsistency through the inherited generated bodies. Their
nonzero kernel witnesses include every hypothesis. Mint/burn witnesses apply the
merged active-consistency laws; the mint witness covers the initial
MIN_LIQUIDITY mint and user remainder. Full InvD preservation for tranche public
entries, historical-law lifts and global clause adoption remain MISSING.
The controller's unpushed requestWithdraw underflow probe is being rebuilt; no
unchecked probe or native evaluation is registered as theorem evidence.

M4-9 tranche-candidate strategy lifts: `mintStrategyTokens_preserves_TrancheInvD`
and `burnStrategyTokens_preserves_TrancheInvD` transport both tranche budgets
through merged CdoShareFrame summaries while preserving every current InvD
clause. Nonzero all-hypothesis witnesses use the coherent ordinary-deposit
support state; its AA balance is 1,000,000,000 under supply 10^21, BB balances
are zero. `tranche_frame_nonvacuous` checks every transport premise.
Targeted Spark Inv axiom-track verification passed (1428 jobs); all new reports
contain only the permitted axioms. These candidate laws do not assert global
adoption or the remaining public-entry lifts.

M4-9 exact malformed-tranche support: `TrancheBurnUnderflowCE.before` reproduces
the controller's unpushed pre-state (AA supply 10^27, user balance 10^27+1,
saved AA price 1, paused 1, strategy words 217 and 206 zero).
`unchecked_burn_obstruction` checks the actual generated tranche burn,
authorized by its CDO minter, and post-supply 2^256-1.
`excluded_trancheConsistency` proves this pre-state violates the proposed clause.
`tranche_burn_amount_le_supply` derives the nonwrapping supply budget from every
successful generated burn and active TokenConsistency, with an all-hypothesis
nonzero witness. Reference IdleCDOTranche.sol L38-L41 only permits the minter
to burn; vendored OZ ERC20.sol L272-L294 checks the account balance and uses
unchecked supply subtraction. Fresh deployment and the merged mint/burn plus
new inherited transfer/approval budget laws prevent this malformed balance
world. There is no deployment-reachability or Solidity exploit claim.
The surrounding CDO requestWithdraw success remains MISSING as a kernel
composition; direct full-body reduction exceeded 110 GB on Spark and was
stopped. Neither native evaluation nor an internal success is used as evidence
for that missing public-entry theorem.

The exhaustive explicit-generated-public-entry inventory is
[M4-9 coverage](../missions/M4-9-coverage.md); it records full current InvD
coverage separately from proposed-clause support. INV-1 stays OPEN.

M4-9 tranche-candidate request lifts: `InvariantTrancheRequests` checks own OZ
slots 0/2 plus parked worlds and wiring through both generated strategy
request bodies. `strategy_requestWithdraw_preserves_TrancheInvD` and
`strategy_requestInstantWithdraw_preserves_TrancheInvD` retain every current
InvD field and both tranche budgets, including tranche/strategy aliasing.
No extra address-separation premise is assumed. The normal-request witness
includes faithful RefinesPareto context, user != CDO, pre-TrancheInvD and actual
nonzero success; the instant-request witness includes all its hypotheses and
a 1,000,000,000-share success. Both witnesses also establish the new frames.
`request_transport_nonvacuous` checks every hypothesis of the frame transport.


M4-9 building increment: candidate `TrancheInvD` lifts now also cover strategy
`collectWithdrawFunds`, `collectInstantWithdrawFunds`, and strategy/CDO
`claimInstantWithdrawRequest`. `trancheConsistency_of_strategyTokenFrame` handles
tranches aliasing the underlying token using the post-state underlying budget,
and tranches aliasing the strategy using unchanged OZ slots 0/2. No address
separation hypothesis was added. Collection witnesses transfer one unit;
instant claim witnesses execute a 200-unit receipt. All hypotheses and actual
successes are included in kernel witnesses. Historical deposit lifts and global
tranche user entry laws remain pending; items 3–7 remain open.


M4-9 historical kernel domain obstruction (superseded by M4-12 freshness):
`TrancheAliasApproveCE.deployment_success` still executes a generated deployment
with AA = underlying; `approve_success` and `broken_allowance` still check the
actual generated approval and broken mandatory allowance. M4-12 strengthens
`DeploymentWiring` with the source CREATE freshness fact A-DEPLOY-FRESH-ADDR.
`before_excluded`, `obstruction`, and `alias_excluded` now show the probe is
outside the admitted invariant domain. Solidity `_deployTranche` creates a new
`IdleCDOTranche` (`reference/solidity/contracts/IdleCDOCreditVault.sol:435`),
so this is an exclusion, with no reachable Solidity exploit asserted.

M4-9 DefaultPhase increment: `DefaultPhase` records low-byte finalization,
finalized recovery epoch equality and default status, stopped default epochs,
and an open end date for unfinalized defaults. `Deployment.run_defaultPhase`
establishes it universally from globally fresh generated deployment;
`defaultPhase_deployment_nonvacuous` includes every premise and actual success.
`DefaultedClosedClaimCE.excluded_DefaultPhase` excludes the earlier unreachable
closed/default claim pre-state by its finalized recovery epoch mismatch.
`DefaultPhase.transport` has a full-frame kernel support witness. The separate
`InvariantDefaultPhaseZero` initialization frame protects both default flags;
this does not edit the generated model or other tracks' initialization proofs.
Transport across public entries and global adoption remain pending. Open APR0
stamp ordering has not been added: no necessity has yet been established.


M4-9 request closure: `ClosureInvD` is exactly current InvD plus
LossPriceEpochs, TrancheConsistency and DefaultPhase. Both strategy request
entries preserve it, with nonzero all-hypothesis kernel witnesses.
`PhaseRequestFrame` protects epoch216/recoveryEpoch224/finalized225 and the
loss-price map230 as well as the parked worlds and wiring. No scope hypothesis
was added. Global naming/adoption, historical deposit lifts, and remaining
public-entry transports are still pending.


M4-9 share closure: strategy mintStrategyTokens/burnStrategyTokens now preserve
exact `ClosureInvD`, with one-unit all-hypothesis kernel witnesses.
`closureInvD_of_cdoShareFrame` and its full-frame witness transport all four
clauses through share-only changes. This remains an explicit candidate while
deposit and remaining entry lifts are completed; no global adoption is claimed.


M4-9 instant closure: strategy/CDO claimInstantWithdrawRequest and strategy
collectInstantWithdrawFunds preserve exact `ClosureInvD`. Kernel witnesses
execute the 200-unit instant receipt and one-unit collection from pre-states
satisfying every clause and premise. Normal loss collection is still a separate
transaction-boundary issue; no full strategy normal collection claim is made.


M4-9 global tranche budgets: both parked-world TokenConsistency clauses are
preserved by actual generated CDO-to-tranche mint/burn/transfer/transferFrom/
approve hops. The laws retain existing distinct-tranche wiring and add no
tranche/strategy/token separation premise. All-hypothesis kernel witnesses
execute the first-mint MIN_LIQUIDITY split (1000 sink, 1000 CDO), one-unit burn
and transfer, one-unit approval, and allowance-spending transferFrom.
`budgetFrame_nonvacuous` includes the generic transport's Hoare/budget premises,
actual inner generated mint success, frame, root hop success and post budgets.
These are budget-clause laws, not claims of full InvD preservation by arbitrary
tranche hops (the approve allowance obstruction remains recorded).


M4-9 loss collection boundary obstruction: `LossCollectionBoundaryCE.obstruction`
starts from full exact `ClosureInvD` and executes generated strategy
collectWithdrawFunds with amount 1 and pending basis 2. It records a nonzero
loss price at current epoch 0, hence the post-state fails LossPriceEpochs.
Every pre-state clause and the actual success are kernel checked. This refutes
unrestricted standalone strategy loss-collection preservation of the new
transaction-boundary clause; it does not refute enclosing CDO stop closure.
The CDO stop must advance the strategy epoch before returning, as item 6
requires. Reachability: this witness adjusts a pending word in a checked
funding state; no complete deployment-to-pre-state execution is proved and no
reachable Solidity exploit is claimed. No invariant clause was weakened.

## Part 8: public request underflow exclusion

`TrancheRequestUnderflowCE.obstruction` executes the actual generated public
CDO `requestWithdraw` on the reconstructed balance = supply+1 pre-state and
proves that the tranche supply becomes MAX_UINT256. The pre-state is
kernel-excluded by TrancheConsistency; this is an arbitrary malformed state,
not evidence of a reachable Solidity exploit. The witness is not a preservation
law and adds no assumption. Spark Inv axiom track: 1440 jobs, success, only
permitted axioms. Full AA/BB ClosureInvD request preservation remains open.

## Part 8: complete control closure and deployment

`Deployment.run_initialClosureInvD` establishes the exact four-clause candidate
after generated fresh deployment with the initial-InvD wiring hypotheses.
M4-12 adds source CREATE freshness as A-DEPLOY-FRESH-ADDR. The replacement
`Deployment.Witness.deployment_closure_nonvacuous` includes every hypothesis
and an actual successful distinct-address deployment. The old alias
`before_ClosureInvD` / `closure_obstruction` statements are superseded by
`TrancheAliasApproveCE.before_excluded` and `alias_excluded`. Control support
witnesses now use the distinct-address deployment, preserving their successful
execution and full pre-invariant requirements.

`epoch_pause_preserves_ClosureInvD`, `epoch_unpause_preserves_ClosureInvD`,
`epoch_emergencyShutdown_preserves_ClosureInvD`, and
`epoch_restoreOperations_preserves_ClosureInvD` quantify over every full
ClosureInvD pre-state and every successful generated public execution. They
add no scope or semantic assumptions. Successful kernel witnesses include
the entire pre-invariant; frame support witnesses include all their premises.
The common control frame permits only paused, skipDefaultCheck and AA/BB
withdraw permission root writes. It protects all price/accounting/phase
observations and parked token worlds; running/paused preservation follows
from each actual generated path. Inv track: 1443 jobs, permitted axioms only.
INV-1 remains OPEN; start/funding/finalization and items 2/4/5/6 remain pending.


## M4-12 items 0–2: CREATE freshness and direct tranche callers

Main is merged. `DeploymentWiring.tranche_fresh` records AA/BB distinctness
from the underlying token and strategy; CDO separation already follows from
CdoWired. A-DEPLOY-FRESH-ADDR names the source CREATE scope fact: the generated
initialization context supplies constructor addresses, so it cannot derive
freshness. `run_deploymentWiring` / `run_initialClosureInvD` establish the
strengthened domain under explicit freshness hypotheses; `run_fresh_distinct`
derives them from its existing pairwise premise. Every concrete and universal
wiring witness has been repaired without weakening any accounting clause.

`tranche_approve_preserves_TrancheInvD` and its generated-hop version preserve
the entire candidate, including deployed MAX/MAX/zero allowances. The old
AA/token alias is excluded, rather than a reachable public-entry refutation.
`tranche_approve_preserves_ClosureInvD`, `tranche_transfer_preserves_ClosureInvD`,
and `tranche_transferFrom_preserves_ClosureInvD` quantify over every full
ClosureInvD pre-state and every successful generated body. `trancheEntryState`
loads the tranche world while assigning the actual public caller as sender;
no CDO-sender restriction is imposed. Nonzero user approval/transfer witnesses
have user != CDO; transferFrom uses a distinct external spender and an actual
preceding generated approval. The common frame permits tranche balance and
allowance writes and proves that every CDO/strategy/underlying accounting,
price, phase and supply observation is retained. All support-premise witnesses
and all 23 new theorems are registered in the Inv axiom track.

Warm Spark full-library increment: 1526 jobs, exit 0, no error/sorry lines;
all Inv axiom reports use only propext/Classical.choice/Quot.sound. Verity pin
and Predicates.lean are unchanged. INV-1 remains OPEN; ordered items 3–6 and
all remaining MISSING/OBSTRUCTED public entries still require closure. Final
single receipt will be recorded on the time-boxed final head.

## M4-12 item 3: running end-date clause and salvaged probe

`InvariantEpochEnd` introduces the separate `EpochClosureInvD := ClosureInvD ∧
RunningEndDate`, where running implies a nonzero end date. Fresh generated
initialization establishes it. `startEpoch_nonzero_endDate` proves the actual
complete generated start result has a nonzero end date: the checked addition
uses the guarded nonzero duration, writes before the borrower try, and both
normal and catch tails preserve it. Tranche entries and control frames transport
the clause. Kernel witnesses include every establishment/transport hypothesis.

The bd063d9 salvage was not a checked public counterexample: its funding state
had pending instant withdrawals and the stop guard reverted. The repaired
`StopZeroEndCE` uses the checked ordinary-deposit state, pauses it, sets only the
owner execution sender and the running/zero-end words, and executes a successful
public stop with nonzero requested interest. Its result breaks DefaultPhase.
This remains an arbitrary-state kernel obstruction, not REFUTED source closure.
`excluded_RunningEndDate` and `excluded_EpochClosureInvD` exclude its pre-state;
`not_after_start` rules out reaching it as an immediate successful start result.

Source assessment: start is the only reference writer of running=1 and writes a
checked positive end date before its borrower try (L266). Stop clears running
before its close-date reset; finalization requires default, and write-off does
not write the running or end-date words. Thus the
probe is not an intended lifecycle state. Formal induction over *every* public
entry is still pending: the full stop/duration branches and remaining public entries must preserve
the new clause before claiming a complete deployment-to-entry reachability
exclusion. Item 3 is partial; items 4–6 remain pending in the ordered plan.

### M4-12 epoch-boundary follow-up (item 3 remains partial)

`InvariantEpochStopBoundary` proves RunningEndDate at a full successful normal
cash public stop under its existing StopInv/refinement/borrower-readiness scope,
with every hypothesis witnessed on the actual start/deposit/stop episode. It
proves write-off protects running/end date and hence preserves RunningEndDate;
a nonzero actual generated write-off witnesses all hypotheses. These are clause
results, not full ClosureInvD preservation laws.

Full CDO finalization preserves RunningEndDate from DeploymentWiring and
DefaultPhase under RefinesPareto. `finalizeDefault_requires_default` derives the
pre-default flag from the actual linked strategy guard; it is not assumed in the
public clause law. A nonzero recovery witness has defaulted=1 before and after,
is unfinalized before and finalized after, and satisfies DefaultPhase in both
states. This witness does not prove universal DefaultPhase or full accounting
closure for finalization.

The generated default handler clears running on every successful path. In the
nonprogrammable domain it also preserves end date and protected world keys,
sets defaulted=1, and preserves DefaultPhase when the pre-end date is nonzero.
Every helper premise has a simultaneous actual-call witness after start.
Full start/stop catch composition remains pending.

Exact next ordered goal: full stop/duration RunningEndDate preservation on every
branch, then complete the remaining public-entry lifecycle induction. Full
transaction LossPriceEpochs/DefaultPhase, universal finalization DefaultPhase,
CDO request/normal claims/deposit lifts and global adoption (items 4–6) remain
OPEN. The strict transaction-boundary LossPriceEpochs clause is unchanged.

### M4-12 previous time-boxed handoff

Final source `106db3f` passes `lake exe cache get && lake build ParetoCreditVault`
on Spark with a warm cache: exit 0, 1,529 jobs, 10.119 seconds, no sorry/errors.
Explicit Inv/Keyring checks both exit 0. All 5,195 full-build reports and 3,180
explicit reports use only propext/Classical.choice/Quot.sound or no axioms.
The receipt at that handoff was `audit/receipts/mission-M4-106db3f-build.json`.
It identifies the verified source commit and complete proof-tree hash; receipt
and documentation are attached afterward without changing that tree.

Items 0–2 are complete; item 3 remains partial as specified above. Ordered
items 4–6 and all remaining MISSING public-entry obligations remain OPEN.
The PR is ready for review of the building increment, not a claim of complete
INV-1 closure or global candidate adoption.

### M4-12 full stop running/end-date composition

`InvariantEpochStopFull` composes a successful-postcondition proof over the
checked generated stop segments. The final segment clears running and keeps
that scalar through close flags, strategy burn and accounting. Prefix frames
carry StopInv through fees, collection, minting and the self-call attempt;
the catch continuation invokes the generated handler which also stops.
Nonprogrammable scope is inherited from DeploymentWiring and StopInv. Both
full public stop and duration wrapper establish RunningEndDate with no
pre-running/end-date assumption. DeploymentWiring derives the complete stop
scope; actual public executions witness every hypothesis of both wrappers.

This closes the all-branch stop/duration RunningEndDate composition in item 3.
Remaining public-entry lifecycle induction is still required before calling
the salvaged state's source reachability formally excluded. Strict full-stop
LossPriceEpochs and transaction DefaultPhase remain open, as do items 5–6.

### M4-12 scalar and claim lifecycle support

`InvariantEpochScalarEntries` covers 21 generated public setter/view bodies:
limit, epoch/instant/keyring parameters, deposit/minted/programmable/BB/AYS
flags, guardian/minimum APR split, ownership transfer/renunciation, owner,
paused, tranche price, contract value, wallet allowlist, fees, AA ratio and APR.
Every parameter value and successful input state is covered, with original
return types; neither wiring nor authorization success is assumed by the frame.
The two epoch lifecycle words are kept and RunningEndDate is preserved. A
finite kernel-checked list supplies a successful call for every constructor.
This is clause coverage only; changing parameters can affect other clauses.

`InvariantEpochClaims` transports RunningEndDate through the existing complete
CDO normal/instant claim frames under DeploymentWiring. Both actual nonzero
claim witnesses satisfy all hypotheses. Historical claim support had running=1
with end date=0; the new support explicitly clears running before replay. This
is a non-vacuity construction, not a source reachability claim. Full claim
ClosureInvD and the remaining lifecycle induction are still open.

### M4-12 deposit/request epoch-word frames

`InvariantEpochFinancialEntries` reuses the complete generated deposit/request
write-set frames to protect running and end date on full depositAA, depositBB,
depositDuringEpoch and requestWithdraw. It preserves RunningEndDate in the
inherited RefinesPareto and zero-keyring scope, with all hypotheses witnessed
on nonzero actual public executions. The during-epoch support follows the
checked start witness, with the token wiring fixed. Arbitrary-keyring lifts
and the final public-entry lifecycle induction remain open. CE-4 price
refutation and all full ClosureInvD obligations retain their prior status.

### M4-12 previous verified handoff (e9e2955)

Source `e9e2955` passes cache fetch and the full Spark build with a warm cache:
exit 0, 1,533 jobs, 3.22 seconds, no sorry/errors. Explicit Inv and
Keyring checks both exit 0. All 5,276 full-build reports and
3,261 explicit reports use only propext/Classical.choice/Quot.sound
or no axioms. The sole M4 receipt is `audit/receipts/mission-M4-e9e2955-build.json`; the bookkeeping commit
keeps the complete verified proof tree unchanged.

Items 0–2 are complete. Item 3 still requires remaining CDO, arbitrary-keyring
financial, strategy/tranche and final trace induction. Items 4–6 remain open:
strict full-transaction LossPriceEpochs, DefaultPhase public composition,
full request/normal-claim/deposit lifts, remaining public entries and adoption.
The funds-composition experiment is outside the committed proof tree. INV-1
is OPEN; this handoff records a building increment.

### M4-12 borrower-funds lifecycle frames

`InvariantEpochFunds` proves full generated getFundsFromBorrower and
sendFundsToBorrower keep running/end date and preserve RunningEndDate under
DeploymentWiring. The direct-call sender guard executes in the body. Both
nonzero actual-call witnesses satisfy wiring and the pre-clause; the getting
support follows the checked start episode, which funds and approves the
borrower. These remain clause results, with full candidate closure pending.

### M4-12 accounting and instant-funding composition

Full generated updateAccounting keeps both epoch words, including its token
sweep and force-accounting shutdown paths. The complete getInstantWithdrawFunds
transaction preserves RunningEndDate normally and establishes stopped in its
default catch, under DeploymentWiring and the pre-clause. Both actual branches
have kernel witnesses with pending instant funds = 1; the normal branch enables
instant withdrawals and the catch sets defaulted = 1 and running = 0. All public
preservation hypotheses are satisfied simultaneously. Full ClosureInvD laws
and the remaining public-entry/trace induction are still open.

### M4-12 remaining CDO price/withdrawal views

The scalar-body family now includes virtualPrice and maxWithdrawable, for 23
original generated public bodies. Their complete helper chains keep both epoch
words for all parameters and successful states; each new constructor has an
actual successful kernel witness in the same finite support list.

### M4-12 keyring-aware financial lifecycle clauses

`InvariantEpochKeyring` proves both epoch-word frames and RunningEndDate
preservation for depositAA, depositBB, depositDuringEpoch and requestWithdraw
on the generated IdleCDOEpochVariantKeyring bodies. The registered opaque
keyring boundary uses arbitrary Boolean answers and arbitrary revert choices;
no zero-keyring premise remains. Scope is DeploymentWiring plus the existing
RefinesPareto wiring/callee hypothesis. Four nonzero actual financial executions
with a nonzero keyring satisfy every hypothesis and the pre-clause. These laws
cover the existing KR2 generated variant; they do not add a raw-state erasure
claim or globally adopt the stronger invariant. Full financial clause lifts
and the remaining public-entry/trace induction remain open.

### M4-12 direct strategy-call lifecycle transport

`InvariantEpochStrategy` enters the generated strategy world with the actual
caller, and restores the CDO world after successful execution. Existing complete
strategy frames protect both CDO epoch words for all callers and parameters of
sendInterestAndDeposits, instant/normal collection, reserveDefaultRecovery,
strategy mint/burn, deposit, setAprsWithBuffer and prepareStopEpochWithApr0.
Original return types are retained. Nine actual kernel calls satisfy wiring,
pre-clause, strategy frame scope, the complete body frame and success together.
Mint/burn/reserve/APR use nonzero values; the other finite support calls use zero.
The normal collection law is a CDO lifecycle frame, not a LossPriceEpochs claim
at that internal stop boundary. Full candidate closure and remaining strategy
entries/trace induction remain open.

### M4-12 strategy scalar/token/view lifecycle frames

`InvariantEpochStrategyScalar` covers 26 original generated strategy bodies:
approval/allowance/balance/decimals, allowance adjustments, ownership, transfer
and transferFrom, price/APR, manager/borrower/max-APR/APR setters, transfer flag,
whitelisted CDO, strategy token, redeem stubs, default pending basis and loss
preview. Original return types and all parameter/caller values are retained.
Every body has a complete parked-world frame and preserves the CDO lifecycle
clause after exit. Each indexed constructor has an actual successful kernel
execution satisfying every hypothesis, including frame scope and frame proof.
The support sets strategy owner to user and manager to CDO explicitly; it is
a non-vacuity construction, not an assertion of source reachability.
Full strategy candidate closure and the remaining public trace remain open.

### M4-12 strategy request/claim/recovery lifecycle frames

Both strategy requests, normal/instant claims and recovery finalization now
have complete parked-CDO frames and RunningEndDate transport, for every actual
caller and parameter with original return types. Nonzero kernel executions
cover request amount/principal = 1, instant amount = 1, both 200-receipt claims
and recovery = 1,000,000. All public hypotheses and the full frame proof are
satisfied together. This expands strategy lifecycle coverage to 40 bodies;
full DefaultPhase/LossPriceEpochs and candidate lifts remain separate.

### M4-12 complete AA/BB token lifecycle surface

`InvariantEpochTrancheEntries` proves complete body frames for all 11 explicit
tranche public functions: allowance, balance, decimals, supply, approval,
transfer, transferFrom, allowance adjustments, mint and burn. With any actual
caller and parameters, successful calls preserve both parked CDO epoch words
and RunningEndDate after returning to the CDO world. Original return types
are retained. The finite support has 22 actual calls, covering each constructor
on both AA and BB; every token operation uses amount 1. It explicitly funds
balances/allowances in the support state and satisfies wiring and the pre-clause.
This is kernel non-vacuity evidence, not a source reachability assertion.
Full ClosureInvD for the previously MISSING tranche rows remains open.

### M4-12 strategy deployment-wiring transport

`InvariantEpochStrategyScope` extends all 40 generated strategy lifecycle laws
to preserve DeploymentWiring and RunningEndDate together after exit to the CDO.
The proof preserves the strategy token/underlying pointers, its CDO address,
and both tranche minters using the explicit deployment freshness hypothesis.
For `setWhitelistedCDO`, the address parameter must equal the deployed CDO;
this records the existing A4 episode restriction on CDO wiring changes.
Other indexed calls have no added wiring-change premise. Simultaneous kernel
success witnesses cover every indexed constructor, including this address
condition, both frame invariants, every frame proof and the post-wiring result.
This supports trace induction but does not establish the complete source trace:
CDF/tranche wiring transport, initialization/rescue scope and the full reachable
closure remain open. The DefaultPhase and LossPriceEpochs clauses are unchanged.

### M4-12 tranche deployment-wiring transport

All 11 original generated tranche bodies preserve the complete address world,
including their own minter, and DeploymentWiring after exit to the CDO. The
combined public law preserves wiring and RunningEndDate with actual callers
and original return types. The 22 nonzero AA/BB support executions satisfy
all hypotheses, the complete frame and both postconditions together. This
closes tranche scope transport for lifecycle induction; CDO scope transport
and the full source trace remain open, as do full candidate lifts for MISSING
tranche entries. No source reachability is inferred from funded support states.

### M4-12 CDO scalar deployment-wiring transport

All 23 original scalar/view bodies preserve DeploymentWiring, RunningEndDate
and the initialized-version word together. `EpochScalarEntry.WiringScope`
requires the programmable setter's value to be false, as required by the
existing non-programmable episode scope; other constructors need no extra
condition. The separate RunningEndDate law still covers either setter value.
Address frames protect only the five deployment pointers, allowing ordinary
owner/guardian/keyring/fee-receiver changes in this proof. Every constructor
has one actual kernel success satisfying scope, wiring, pre-clause, frame
invariant, full frame proof and all three postconditions simultaneously.
CDF financial/lifecycle wiring transport and complete trace induction remain
open. None of these laws upgrades a MISSING full-candidate coverage row.

### M4-12 initialized checkpoint exclusions

The original generated CDO and strategy initializer guards prohibit every
successful reinitialization whenever the executing initialized-version word
is nonzero, for arbitrary context and initializer parameters. Kernel support
runs the actual generated fresh deployment successfully, checks both version
words equal one and its deployment wiring, and applies both universal
exclusions at that deployed state. These are exclusion laws, not vacuous
successful-call preservation laws. They establish initialized-checkpoint
exclusion only: version transport through every later public call and the
full lifecycle trace must still be completed before the public initializer
coverage rows can be marked EXCLUDED for the entire episode.

### M4-12 strategy initializer-word transport

All 40 original strategy bodies preserve their own initialized-version word
and the parked CDO version word after returning to the CDO. The laws retain
original caller/parameter/return types; every indexed constructor has an
actual successful kernel witness satisfying wiring, both frame proofs and
frame invariants simultaneously. The proofs do not require a particular
version value. Together with the initialized-guard exclusions this supports
later episode induction, but remaining CDO/tranche version transport and
complete public trace closure are still open.

### M4-12 KR2 financial scope and initializer transport

The four generated KR2 deposit/request bodies preserve DeploymentWiring,
RunningEndDate, the CDO initialized word and the strategy initialized word
together, for arbitrary allowed answers/reverts and original parameters.
The proofs reuse existing arbitrary-keyring wiring summaries and discharge
actual generated write-set frames for both version words and the strategy
pointer. No zero-keyring premise or raw-state erasure law is introduced.
The four existing nonzero-keyring, nonzero-amount kernel support executions
satisfy every public premise and all postconditions simultaneously. Full
candidate accounting lifts and remaining CDO lifecycle transport stay open.

### M4-12 tranche and CDO scalar initializer transport

All 11 AA/BB tranche bodies and all 23 CDO scalar/view bodies preserve both
CDO and strategy initialized words. Tranche transport uses deployment freshness
to exclude overlap with the strategy; scalar transport retains WiringScope.
All 22 tranche and 23 scalar actual kernel support calls satisfy every premise
and complete frame together. These laws make no reachability assertion for
the funded support states. Remaining CDO lifecycle methods still need both
scope/version transport before complete public episode induction is available.

### M4-12 public control scope and initializer transport

Full generated pause/unpause/emergencyShutdown/restoreOperations bodies
preserve DeploymentWiring, RunningEndDate and both initialized-version words
together, using the existing complete ControlFrame and its exact four-word
write set. Every constructor has a simultaneous successful kernel witness
at fresh generated deployment or its actual public-pause result. No new
semantic context hypothesis or role-change exclusion is added. Remaining CDO
funds/accounting/claim/start/stop/default/write-off scope/version transports,
rescue scope and the complete source trace still keep item 3 open.

### M4-12 previous verified handoff (fa75ae1)

Source `fa75ae18480d8aca0b05328ed957d00a286dbd2d` passed SHA-256 input comparison (282 build inputs),
cache fetch and the full Spark library build with a **warm** cache: exit 0,
1,549 jobs, 3.182 seconds, no sorry/errors. Explicit Inv and
Keyring checks both exit 0. All 5,423 build reports and
3,399 explicit reports use only propext/Classical.choice/Quot.sound
or no axioms; all 2,091 Inv registrations are accounted for.
The receipt at that previous handoff was `audit/receipts/mission-M4-fa75ae1-build.json`. Its verified proof tree is
`a46946bbb69d3a056132486204bbf9fcc60bc826`; subsequent receipt/INV-1/brief bookkeeping
leaves every proof and build-input byte unchanged. Verity pin, Predicates.lean
and generated source models are unchanged.

This turn added complete funds/accounting/instant-funding lifecycle laws,
23 scalar/view bodies, four arbitrary-oracle KR2 financial laws, 40 strategy
bodies and all 11 AA/BB bodies, with simultaneous actual kernel witnesses.
Wiring and initializer transport now cover the scalar, strategy, tranche,
KR2 financial and four public control surfaces. Initialized-guard exclusions
are supported at an actual successful generated deployment checkpoint.

Items 0–2 are complete. Item 3 still requires scope/version transport for the
remaining CDO funds/accounting/claim/start/stop/default/write-off bodies,
explicit rescue scope and complete public source trace induction. The zero-end
probe stays an arbitrary-state obstruction excluded on EpochClosureInvD;
source reachability is not asserted. Items 4–6 remain open: strict whole-stop
LossPriceEpochs, full DefaultPhase composition, full request/normal-claim/deposit
candidate lifts, remaining public entries and global adoption. INV-1 stays OPEN.

### M4-12 borrower-funds scope and version transport

`InvariantEpochAddressVersions` proves a composable address/initializer frame
for actual Contract.hopCall bodies, including same-address calls. The complete
generated standard-token transfer/transferFrom bodies preserve the frame.
Full generated CDO borrower get/send preserve DeploymentWiring, RunningEndDate
and both initializer words together; no new context or numeric premise is
added. Existing amount=1 public kernel executions satisfy wiring, pre-clause,
both frame invariants, both complete frame proofs and actual success together.
A nonzero actual token-hop witness also satisfies the generic hop law's frame
proof and entry invariant. This closes funds scope transport within item 3;
accounting/claim/start/stop/default/write-off transport, rescue scope and the
complete public trace are still open.

### M4-12 composable strategy and tranche callee frames

Complete generated strategy financial/request/claim/recovery bodies, its
setApr body and all 11 tranche bodies preserve the address/version frame
before hop exit. Unlike parked-CDO-only frames this protects all own address
words, the executing initialized word and every foreign initialized word.
The nine financial and five request-family indexed constructors, setApr=1
and both AA/BB for all 11 tranche constructors have actual successful kernel
witnesses satisfying the complete callee frame and its entry invariant.
These are composition leaves for the remaining CDO calls; complete public
trace closure and full candidate accounting remain separate obligations.

### M4-12 complete accounting scope transport

The generated inner, forced and public accounting bodies preserve the full
address/version frame for every context. Public updateAccounting preserves
DeploymentWiring, RunningEndDate and both initializer words together, including
its actual token sweep and accounting shutdown branches. Kernel executions
cover all three original return types and satisfy wiring, lifecycle, both
frame invariants, both complete frame proofs and successful actual calls.
Full candidate accounting and complete public trace closure remain open.

Full generated CDO normal and instant claim transactions now preserve deployment wiring, the running/end-date clause, and both initializer words. Each law has a simultaneous kernel witness for its complete frame premises and an actual successful claim. This extends item 3 scope transport; whole-source trace induction remains open.

Actual strategy financial/request/setApr, tranche, and ERC20 transfer bodies now preserve slots 0 and the programmable-borrower slot in each contract world. The generic hop frame covers self and foreign calls; indexed kernel witnesses cover all financial/request/tranche entries and both tranches. This is supporting item 3 infrastructure, not a whole-trace invariant certificate.

Full generated start, stop, duration-stop, default-handler, instant-funding, finalization and write-off now transport deployment wiring and both initializer words. The non-programmable scope is carried through every continuation and self-call; no numeric parameter restriction is introduced. Seven indexed actual successful-call kernel witnesses simultaneously inhabit the wiring, scope frame and postconditions, including defaulted finalization and nonzero write-off. Item 3 still needs explicit rescue scope and actual source trace induction, including the defaulted-stopped auxiliary needed by finalization.

The necessary DefaultStopped auxiliary (defaulted != 0 implies stopped) is now established by full stop/duration-stop and the generated default handler, and preserved by full finalization. The complete finalization scope/lifecycle law uses this necessary clause and faithful linked execution instead of assuming all of DefaultPhase. Simultaneous kernel witnesses include defaulted=1 before/after, unfinalized/finalized recovery, every frame/refinement premise and successful generated execution. Start/catch, instant-catch and other-entry auxiliary transport and actual trace induction remain open. The full DefaultPhase candidate and InvD are unchanged.

The full generated strategy transferToken owner rescue now preserves deployment wiring, RunningEndDate, DefaultStopped and both initializer words on restoration to the CDO root, for arbitrary rescue token/recipient/caller and amount. Its mutable generated ERC20 hop protects all numeric words in every contract world, including self-alias calls. A simultaneous kernel witness executes an actual nonzero owner rescue with all frame, wiring and auxiliary premises. Full ClosureInvD preservation is not claimed; the CDO deferred rescue remains open.

The full generated CDO transferToken deferred owner rescue now preserves wiring, RunningEndDate, DefaultStopped and both initializer words when its target is the deployment underlying token and the existing RefinesPareto condition holds. Its actual nonzero public-call witness and typed external-call witness simultaneously inhabit the faithful responder, registered link, full body frames and mutable-transition premises. Other rescue targets remain outside this proved scope; no full ClosureInvD rescue claim is made. A successful original startEpoch also formally requires prestate defaulted=0, with an actual successful-start kernel witness.

Full generated startEpoch now establishes DefaultStopped on normal and catch paths, deriving prestate defaulted=0 from its own successful source guard. Full getInstantWithdrawFunds preserves DefaultStopped, deriving prestate running!=0 from its successful guard and then defaulted=0 from the necessary auxiliary. Neither public law adds a numeric argument restriction or zero-default precondition. Each has simultaneous kernel witnesses for both actual branches, including nonzero strategy-to-CDO funding, borrower-transfer failure into defaulted=1, stopped poststate, every frame/postcondition premise, and original public success. DefaultPhase and InvD stay unchanged; other-entry auxiliary transport and whole-source trace induction remain open.

DefaultStopped transport now covers all 40 strategy bodies, every AA/BB body, all four controls, both complete CDO claims, complete borrower funds, inner/forced/public accounting, and nonzero write-off. Indexed kernel witnesses exercise every constructor and both tranches; CDO witnesses jointly include each frame/wiring/refinement premise and original successful transaction. Remaining item 3 auxiliary work is CDO scalar/view and arbitrary-keyring financial transport, rescue-target episode scope and explicit complete public trace induction from fresh generated deployment. Ordered items 4–6 remain open.

### M4-12 previous verified handoff (2026-10-02, ac9651e)

Historical checkpoint: the following open item 3 and coverage qualifications are superseded by the current verified handoff below. The referenced prior receipt is retired.

Source `ac9651e8e9b24951fedc2ac2b62016f6d3c67f27` passed SHA-256 comparison of all 296 build inputs,
warm cache fetch and the full Spark library build: exit 0, 1,563 jobs,
3.213 seconds, no sorry/errors. Explicit Inv and Keyring checks
both exit 0. All 5,597 build and 3,573 explicit reports
use only propext/Classical.choice/Quot.sound or no axioms; every one of the
2,265 Inv registrations is accounted for. The receipt at this previous checkpoint was `audit/receipts/mission-M4-ac9651e-build.json`. Verified proof tree:
`e3145830ee1d0672e5d6376fdf8f708eff532cd9`. Subsequent receipt/INV-1/brief bookkeeping
leaves every proof and build-input byte unchanged. Verity pin, Predicates.lean
and generated source bodies are unchanged.

This turn added 174 registered theorems across 14 supporting proof modules.
Complete CDO borrower-funds, inner/forced/public accounting, normal/instant claims and all seven lifecycle bodies now transport deployment wiring and both initializer words. Actual strategy/tranche/ERC20 callee frames protect addresses and scope words across self/foreign hops. The necessary DefaultStopped auxiliary is established by full start, stop, duration-stop and default handler, and preserved by full instant-funding, finalization, write-off, funds/accounting/claims, all 40 strategy bodies, every AA/BB body and controls. Full start/instant normal and catch witnesses include actual nonzero execution and defaulted=1/stopped poststates. Finalization has simultaneous defaulted=1, unfinalized/finalized, frame/refinement witnesses. Strategy owner rescue has an arbitrary-target scope law; CDO deferred owner rescue has a faithful underlying-token scope law. These are supporting lifecycle/scope clauses, not full candidate lifts; DefaultPhase and InvD are unchanged.

Items 0–2 are complete. M4-12 item 3 remains OPEN: DefaultStopped transport for CDO scalar/view and arbitrary-keyring financial entries; explicit permitted/excluded rescue-target episode scope; simultaneous source-trace induction from actual fresh generated deployment through every permitted public entry, carrying wiring, running/end-date, the necessary auxiliary and initializer versions. The salvaged zero-end probe is an arbitrary-state obstruction excluded on EpochClosureInvD; no reachable source REFUTED claim is made.
Items 4–6 remain open in order: strict complete-stop LossPriceEpochs, full
DefaultPhase composition, full request/normal-claim/deposit candidate lifts
and global adoption after every public entry is PROVED/EXCLUDED.
The bookkeeping increment is complete; INV-1 stays OPEN and the goal remains active.

Historical coverage qualification (superseded below): inherited `Strategy.totalSupply` is outside the 40 indexed strategy entries. Its explicit lifecycle/wiring/version/DefaultStopped certificate remains part of item 3; the PR table does not claim an indexed witness for that getter. The verified proof tree and sole warm receipt are unchanged.

### M4-12 previous verified handoff (2026-10-02, 5265fed)

Historical checkpoint: item 4 open status below is superseded by the current verified handoff. Its prior receipt is retired.

Source `5265fed4f86c8a5a3d2d8cd4170ffd2468d93a6b` passed SHA-256 comparison of all 309 build inputs,
warm cache fetch and full Spark library build: exit 0, 1,576 jobs,
3.196 seconds, no sorry/errors. Explicit Inv and Keyring checks both
exit 0. All 5,691 build and 3,667 explicit reports use only
propext/Classical.choice/Quot.sound or no axioms. Every one of the
2,359 Inv registrations is accounted for. The receipt at this previous checkpoint was `audit/receipts/mission-M4-5265fed-build.json`. Verified proof tree:
`3245c0ec5187a1ed0e6729ecccb84c80cac4381e`. Receipt/INV-1/brief bookkeeping leaves every
proof and build-input byte unchanged. Verity pin, Predicates.lean and generated
source bodies are unchanged.

This turn added 94 registered theorems across 13 supporting proof modules.
Items 0–3 are complete in the named A2/A4 generated-source scope. EpochEpisode has simultaneous induction from actual fresh generated deployment through every permitted original public-entry family and the KR2 oracle-aware financial plane, deriving deployment wiring, RunningEndDate, DefaultStopped and both initialized version words from the prior state; caller/time/block context changes preserve storage. The original inherited strategy totalSupply getter and all CDO scalar/view and financial bodies have the required certificates. Original financial laws do not require zero keyring and have nonzero-keyring successful witnesses; KR2 answers/reverts remain arbitrary. A4 excludes both owner rescues, upgrades and owner/manager/guardian/borrower/CDO-wiring changes; programmable borrowing remains outside deployment scope. Reinitialization is excluded by carried version=1 guards. A simultaneous kernel witness executes fresh generated deployment and full original startEpoch, reaches running=1 with nonzero epochEndDate and retains both version words. StopZeroEndCE.excluded_EpochEpisode excludes the salvaged before-state on this trace. No reachable source REFUTED claim or global candidate adoption is made.

Item 4 support: complete generated strategy collectWithdrawFunds preserves the relaxed intermediate e<=epochNumber bound. Complete generated strategy deposit preserves loss maps, cannot wrap the epoch counter on successful execution, and derives strict advance from its refined running CDO view. The two complete generated calls compose to restore the strict clause, deriving deposit address/running hypotheses from the initial collection state. Simultaneous kernel executions include partial-loss collection of 19 against pending 20, a nonzero price at the current epoch, and the succeeding deposit restoring strictness. This is support execution, without a fresh-deployment reachability claim; full CDO stop/duration/default composition remains open.

Exact remaining work, in order:

4. M4-12 item 4 remains OPEN: strict LossPriceEpochs at complete stopEpoch and stopEpochWithDuration transaction boundaries, every normal/loss/closing/minted/default branch. Compose the checked collection/deposit mechanism through the full CDO source prefix, intervening calls and final flags; retain the strict boundary claim.
5. Full DefaultPhase preservation for start/catch, stop/default and finalizeDefault; defaulted=1 unfinalized/finalized witnesses.
6. Full CDO requestWithdraw under A-CDO-SELF-1, strategy/CDO normal-claim and historical deposit lifts to ClosureInvD, remaining full public-entry obligations and finalization ledger/allowance closure. Global adoption only if every entry is PROVED/EXCLUDED.

Item 7 bookkeeping is refreshed for this building head. Full-candidate coverage
statuses are retained in PR #30; item 3 supporting-clause closure does not
promote MISSING rows. INV-1 stays OPEN and the goal remains active.

### M4-12 current verified handoff (2026-10-02, 839bd1d)

Source `839bd1d1fb58312698662587b736c02e60fa8b44` passed SHA-256 comparison of all 317 build inputs,
warm cache fetch and full Spark library build: exit 0, 1,584 jobs,
3.218 seconds, no sorry/errors. Explicit Inv and Keyring checks both
exit 0. All 5,814 build and 3,790 explicit reports use only
propext/Classical.choice/Quot.sound or no axioms. Every one of the
2,482 Inv registrations is accounted for. The sole current M4
receipt is `audit/receipts/mission-M4-839bd1d-build.json`. Verified proof tree:
`8169aef380eb4e12bd2e024a140aa5eb0277d47e`. Receipt/INV-1/brief bookkeeping leaves every
proof and build-input byte unchanged. Verity pin, Predicates.lean and generated
source bodies are unchanged.

This turn added 123 registered theorems across 8 supporting proof modules.
Items 0–3 remain complete in the named A2/A4 generated-source scope. Item 4 strict LossPriceEpochs is now proved at complete original public stopEpoch and stopEpochWithDuration transaction boundaries for all normal/loss/closing/minted/default branches. The checked phased composition carries e<=epochNumber after collection, derives non-wrapping strict advance from the successful generated deposit while the refined CDO view is running, restores e<epochNumber before final flag writes, and preserves that clause through the duration/APR update tail. Both public laws have simultaneous kernel witnesses including DeploymentWiring, incoming loss-price validity, executable-context refinement and successful original public execution. Every one of the eight stop segments also has a joint kernel witness with all entry-invariant, refinement and address-equality premises. No fresh-deployment reachability claim is made for these support executions.

Item 5 progress: complete original public startEpoch preserves DefaultPhase through normal and catch continuations under DeploymentWiring and incoming DefaultPhase. A carried strategy recovery-finalized-word frame combines the actual source default guard with the checked nonzero end-date and DefaultStopped laws. Joint kernel witnesses execute both branches; catch returns defaulted=1, unfinalized with nonzero end date. Complete original public finalizeDefault now preserves DefaultPhase under wiring, incoming phase and executable-context refinement, deriving finalized=1 and recoveryEpoch=epochNumber from the actual generated recovery body and carrying these words through the complete CDO accounting/APR tail. Its nonzero 1000000 recovery witness has defaulted=1 both before and after, and unfinalized/finalized phases in the same execution. Complete original stop/duration recovery-word frames and a successful-stop unfinalized-postcondition law are also proved, with simultaneous actual-entry and explicit hop/self-call witnesses. Full stop/default DefaultPhase composition remains open; these supporting clauses do not constitute full candidate adoption.

Exact remaining work, in order:

5. M4-12 item 5 remains OPEN: full DefaultPhase preservation for complete stopEpoch and stopEpochWithDuration, including the default catch path. Compose the nonzero end date carried from the prior RunningEndDate/EpochEpisode state through the full pre-catch prefix; prove defaulted-and-unfinalized implies nonzero end date at both public boundaries, accounting for normal closing end-date clears only on nondefault continuations. Start/catch and finalizeDefault phase laws and defaulted=1 unfinalized/finalized witnesses are complete.
6. Full CDO requestWithdraw under A-CDO-SELF-1, strategy/CDO normal-claim and historical deposit lifts to ClosureInvD, remaining full public-entry obligations and finalization ledger/allowance closure. Global adoption only if every entry is PROVED/EXCLUDED.

Item 7 bookkeeping is refreshed for this building head. Full-candidate coverage
statuses are qualified in PR #30; supporting-clause closure does not promote
MISSING rows. INV-1 stays OPEN and the goal remains active.

Coverage correction at this handoff: all 98 body-family rows use the permitted statuses. Strategy.collectWithdrawFunds replaces its prior N/A label with EXCLUDED as an independent transaction boundary in the named deployed CDO scope (generated _onlyIdleCDO_success and reference CDO L410); its isolated-hop obstruction is retained without a reachable-public REFUTED claim. CDO depositAA/depositBB are MISSING for full ClosureInvD: their merged current InvD proofs and supporting clauses remain established, but item 6 candidate lifts are still pending. Current full-candidate counts: 14 PROVED, 1 EXCLUDED, 82 MISSING, 1 REFUTED; no global adoption.


## Controller review notes (PR #30, 2026-10-05)

- Stop-path LossPriceEpochs (item 4): proved for every successful execution of non-programmable
  vaults (`DeploymentWiring.programmable_zero` excludes the programmable-borrower `onStopEpoch`
  default). Kernel witnesses run only the normal cash branch with zero loss; the loss / closing /
  minted / default branches are covered by the universal theorems, not by per-branch witnesses.
- `Strategy.collectWithdrawFunds` EXCLUDED rests on assumption A4 (the strategy's `idleCDO` is the
  deployed CDO; `setWhitelistedCDO` re-pointing is out of scope), not on a Lean theorem.
- The `EpochEpisode` trace root is one concrete fresh deployment (`Deployment.Witness.after`); the step
  certificate is universal, the episode theorem is not quantified over deployments.
- `RefinesPareto` is not A2 (A2 = standard ERC-20 underlying); it is registered as A-REFINES-PARETO.
- Tranche ClosureInvD witnesses run on AA only (theorems cover AA and BB); strategy rows fix
  sender = CDO (`_onlyIdleCDO`) and require `user != CDO` for requests.
- `depositDuringEpoch` price: the CE-4 witness starts from InvD on a hand-built pre-state; label it
  EXCLUDED-price (CE-4 finding), not a reachable REFUTED of ClosureInvD.
- PROVED rows prove ClosureInvD; RunningEndDate is transported by separate theorems. Final adoption
  must use EpochClosureInvD-level combined theorems (StopZeroEndCE).
- `StopZeroEndCE.excluded_EpochEpisode` belongs in INV-1 `excluded_witnesses`.
