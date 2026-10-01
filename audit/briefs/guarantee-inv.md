# INV-1: deployment and inductive invariant

Status: OPEN. [M4-5 steering](../missions/M4-5-steering.md) is binding.
`InvD` now combines `DeployState` with the repaired ten-clause `Inv'`.
The historical equality-only predicate is named `CandidateInvD`.
PRICE-1/A-P1 remains open and CE-4 is retained.

The repaired domain includes `APR0StampRange` (every stamp is bounded by the
strategy epoch and zero principal has zero stamp), `PhaseAPR0Accounting`
(equality before default, an upper bound after default), and `ClosedPoolAPR0`
(zero aggregate and open principal when closed without default). Full sums
range over `Fin (2^160)`. `Deployment.run_initialInvD`, `run_initialInv'` and
`run_fresh_distinct` establish these clauses from fresh generated deployment.
Deployment also establishes `CollectedInstantReserveBacking`; its induction
is separate and remains A-INV-COLLECTED-1, linked to RECOVERY-1/LOSS-1.
The source helper `_defaultPrefundedInstantReserve` is base IdleCreditVault
logic, in scope for AA-only vaults.

| Coverage | Status | Evidence and limits |
| --- | --- | --- |
| Fresh deployment | PROVED | `Deployment.run_initialInvD`, `run_fresh_distinct`; fresh storage and reviewed address distinctness |
| Strategy mint/burn | PROVED | `mintStrategyTokens_preserves_InvD`, `burnStrategyTokens_preserves_InvD` |
| Strategy normal/instant fund collection | PROVED | `CollectionClosure.strategy_collectWithdrawFunds_preserves_InvD`, `strategy_collectInstantWithdrawFunds_preserves_InvD`; all successful amounts |
| Strategy instant request | PROVED | `InstantRequestClosure.strategy_requestInstantWithdraw_preserves_InvD`; receipt user distinct from CDO |
| Strategy normal request | PROVED | `NormalRequestClosure.strategy_requestWithdraw_preserves_InvD`; faithful linked context and receipt user distinct from CDO; recipient addition bound derived from actual success |
| Strategy and CDO instant claims | PROVED | `InstantClaimClosure.strategy_claimInstantWithdrawRequest_preserves_InvD`, `cdo_claimInstantWithdrawRequest_preserves_InvD`; all successful branches |
| Strategy and CDO normal claims | PROVED components / MISSING full closure | `NormalClaimClosure.*_preserves_reserve` and `*_preserves_stamp`, `*_preserves_instant_epochs` and `*_preserves_closedPool` cover every payout branch; APR0 phase accounting and full composition remain open |
| depositDuringEpoch | PROVED all nonprice clauses / EXCLUDED price checkpoint | `DepositClosure.depositDuringEpoch_preserves_nonprice` combines the ledger and reserve laws; deployment, fee, phase APR0, no orphan receipts, instant epoch totals, reserve, CDO receipt exclusion, stamp range and closed pool; faithful context, zero keyring, pre-InvD and actual success; CE-4 retains the price exception |
| First deposit and episode composition | MISSING | Universal first-deposit establishment and A-P1/A-P3 episode discharge |
| CDO requestWithdraw (normal and instant dispatch) | PROVED components; MISSING full InvD | `CdoRequestClosure.cdo_requestWithdraw_preserves_cdoNoReceipts` under A-CDO-SELF-1 and `cdo_requestWithdraw_preserves_foreign_stampRange` for every user distinct from the requester. Faithful linked context, zero keyring, pre-InvD and actual success. `cdo_requestWithdraw_receipt_nonvacuous` checks a nonzero success under all context hypotheses. Requester stamp update and full repaired invariant composition remain open |
| CDO base credit depositAA/BB | MISSING | Running-state epoch transition exposes an insufficient domain; `CreditDepositRunningCE` |
| Epoch depositAA/BB | MISSING / checked domain obstruction | `EpochDepositRunningCE.epoch_depositAA_breaks_InvD` and `epoch_depositBB_breaks_InvD` execute both generated epoch overrides from repaired InvD while running with APR0 total 200, epoch/stamp 0. Both succeed and advance epoch to 1 without clearing total or stamps. Full preservation is false on the current arbitrary-state domain; public-entry phase/gate relations and their induction remain open |
| stopEpoch / stopEpochWithDuration | MISSING | All normal, loss, minted and default branch preservation and wrapper composition |
| finalizeDefault / finalizeDefaultRecovery | MISSING | Full collected/funded cash ledger and actual recovery inflow obligations; named backing alone is insufficient on arbitrary InvD |

The deposit reserve law composes the existing generated CDO Hoare proof with a
monotone cash relation. Successful transfers derive recipient non-wrapping
from full token consistency. The zero reverse allowance forces a strategy
source to transfer zero. Checked tranche mints preserve cash even when the
tranche aliases the underlying token or liquidity-sink address. No extra
cash, borrower, fee-receiver or receipt-user separation premise is added.
`DepositClosure.depositDuringEpoch_nonprice_nonvacuous` checks amount 1,000,000
with the faithful context and zero keyring.

Every full preservation law above has a kernel-checked nonzero success from
repaired `InvD`: the `*_repaired_nonvacuous` theorems in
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
| ClaimPhaseCE (a) | EXCLUDED by `excluded_closedPool` / `excluded_InvD` |
| StopPhaseCE (b) | Expected reachable borrower-default accounting; `before_InvD`, `after_phaseAPR0` and `phase_nonvacuous` establish the repaired inequality; not an exclusion or finding |
| FutureAprRequestCE (c), FutureCdoRequestCE (e) | EXCLUDED by `excluded_stampRange` / `excluded_InvD` |
| FinalizeReserveCE (d) | EXCLUDED from InvD plus A-INV-COLLECTED-1 by `excluded_finalization_domain`; not excluded by InvD alone |
| AprPrepareCE, EpochAdvanceCE, SendReserveCE, ReserveDefaultCE | Internal-call-boundary accounting facts, not public-entry invariant refutations |

Earlier `ReserveCE`, `TokenOverflowCE` and `RequestResetCE` pre-states also fail
`DeployState`, as their `before_not_deployState` lemmas show. They do not refute
preservation on the current deployment domain.

Four additional witnesses delimit the current arbitrary-state domain. They
are generated-model successes with full repaired pre-InvD and failed post-InvD;
none asserts deployment reachability or a protocol exploit:

- `CreditDepositRunningCE.credit_depositAA_breaks_InvD` and
  `credit_depositBB_breaks_InvD`: base credit entry advances epoch 0 to 1 while
  APR0 total 200 and user stamp 0 remain, leaving current open principal zero.
- `EpochDepositRunningCE.epoch_depositAA_breaks_InvD` and
  `epoch_depositBB_breaks_InvD`: both epoch overrides also succeed on the running
  APR0 state and produce the same total-200 / epoch-1 / current-principal-zero
  failure. The epoch wallet and donation prelude does not exclude this witness.
  The public-entry phase and ordinary-deposit gating domain is unproved.
- `CurrentLossClaimCE.cdo_claimWithdrawRequest_breaks_InvD`: running epoch 1,
  defaulted 0 and current-epoch lossRecoveryPrice 1e18 allow a successful loss
  claim that clears current user principal but leaves total 200. The required
  relation between recovery-price epochs and APR0 phases is unproved.
- `FinalizeSelfRecoveryCE.cdo_finalizeDefault_breaks_collected_domain`: pre-InvD plus
  collected backing permits strategy self-recovery with self-allowance 1;
  actual cash remains 1 while recorded reserve increases to 2. The deployed
  allowance/cash-inflow domain obligation is unproved. No new exclusion is
  assumed to bypass this witness.

The final receipt records a complete Spark `ParetoCreditVault` build and all
printed axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
PR #22 remains a draft and unmerged while these obligations are open.
