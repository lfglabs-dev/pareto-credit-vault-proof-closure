# InvFacts map (PAR-PLAN wave 0, frozen)

Source: `ParetoCreditVault/Audit/Verity/Source/InvInterface.lean`
(namespace `ParetoCreditVault.Audit.Verity.Source.InvInterface`).
Assumption: `A-INV-FACTS` (temporary, discharged by INV-1).

Usage for guarantee tracks: state theorems as `∀ s, InvFacts s → ...`.
`InvFacts.closureInvD` / `InvFacts.epochClosureInvD` give back the full
`ClosureInvD` / `EpochClosureInvD`, so every merged ClosureInvD lemma can be reused.
INV-1 discharge: `closureInvD_facts_partial h hend hledger hcollected : InvFacts s`;
INV-1 must supply the last three arguments (or fold them into ClosureInvD).

| # | Field | Predicate | Used by (open obligation) | Status |
|---|---|---|---|---|
| 1 | `deployment` | `DeploymentWiring` | PRICE-1/INTEREST-1 episode wiring; all (address identities, `isProgrammableBorrower = 0`) | PROVED from ClosureInvD (`closureInvD_deployment`) |
| 2 | `underlying_tokens` | `TokenConsistency` underlying 0/2 (A-TOK-1) | RECOVERY-1 backing, CLAIM-1 G14 hop, LOSS-1 witness entry | PROVED (`closureInvD_underlying_tokens`) |
| 3 | `strategy_tokens` | `TokenConsistency` strategy 101/103 | CLAIM-1 burns, RECOVERY-1 | PROVED (`closureInvD_strategy_tokens`) |
| 4 | `tranche_tokens` | `TrancheConsistency` (AA/BB 0/2) | PRICE-1 episode composition (supply), LOSS-1 NAV split | PROVED (`closureInvD_tranche_tokens`) |
| 5 | `recovery_initialized` | `RecoveryInitialized` | LOSS-1 (`collectWithdrawFunds` loss branch), RECOVERY-1 | PROVED (`closureInvD_recovery_initialized`) |
| 6 | `allowances` | `DeploymentAllowances` | CLAIM-1/RECOVERY-1 transfers, LOSS-1 collection | PROVED (`closureInvD_allowances`) |
| 7 | `checkpoint_aa` | `EmptyOrCheckpoint` AA (A-P1) | PRICE-1 episode composition, INTEREST-1 | PROVED (`closureInvD_checkpoint_aa`) |
| 8 | `checkpoint_bb` | `EmptyOrCheckpoint` BB (A-P1) | PRICE-1, INTEREST-1 (BB secondary) | PROVED (`closureInvD_checkpoint_bb`) |
| 9 | `fee` | `FeeBound` (A-P3) | PRICE-1, INTEREST-1 | PROVED (`closureInvD_fee`) |
| 10 | `apr0_accounting` | `PhaseAPR0Accounting` (218 = open sum / ≤ after default) | APR0-1 "inductive preservation of bucket equality", "generated allocation bound" | PROVED (`closureInvD_apr0_accounting`) |
| 11 | `apr0_stamps` | `APR0StampRange` | APR0-1 "non-future stamp reachability" | PROVED (`closureInvD_apr0_stamps`) |
| 12 | `apr0_closed` | `ClosedPoolAPR0` | APR0-1 "APR0 combined with close" | PROVED (`closureInvD_apr0_closed`) |
| 13 | `no_orphans` | `NoOrphanReceipts` | CLAIM-1 liveness (burn succeeds), RECOVERY-1 per-user receipts | PROVED (`closureInvD_no_orphans`) |
| 14 | `instant_bucket` | 229[e] = Σ_u 228[u][e] | CLAIM-1 ghost sums tied to real mappings; RECOVERY-1 aggregate buckets vs per-user receipts | PROVED (`closureInvD_instant_bucket`) |
| 15 | `reserve` | `ReserveBound` (222 ≤ strategy underlying balance) | CLAIM-1 "strategyUnderlyingBalance ≥ remainingReserve episode invariant"; RECOVERY-1 | PROVED (`closureInvD_reserve`) |
| 16 | `cdo_no_receipts` | `CdoNoReceipts` | CLAIM-1, RECOVERY-1 (CDO excluded from receipt holders) | PROVED (`closureInvD_cdo_no_receipts`) |
| 17 | `running_paused` | `RunningPaused` | INTEREST-1 (no ordinary deposit mid-epoch), PRICE-1 episode | PROVED (`closureInvD_running_paused`) |
| 18 | `tranches_distinct` | `aaOf s ≠ bbOf s` | PRICE-1, LOSS-1 (AA/BB split) | PROVED (`closureInvD_tranches_distinct`) |
| 19 | `default_phase` | `DefaultPhase` | RECOVERY-1, CLAIM-1 (defaulted claim phase), INTEREST-1 default-catch stops | PROVED (`closureInvD_default_phase`) |
| 20 | `loss_price_epochs` | `LossPriceEpochs` | LOSS-1 "transport old funded recovery prices; open vs funded buckets", CLAIM-1 loss claims | PROVED (`closureInvD_loss_price_epochs`) |
| 21 | `running_end_date` | `RunningEndDate` | INTEREST-1 (stop duration), LOSS-1/APR0-1 stop paths | **INV-1 track I-a** (already in `EpochClosureInvD`; preservation by full stop/stopWithDuration open) |
| 22 | `pending_ledger` | `PendingLedger` (NEW): open ∧ ¬defaulted ⇒ 211 = Σ_u 226[u][epoch] + Σ_u open APR0 principal | LOSS-1 "establish and preserve open normal/APR0 receipt ledger" (actual Q = slot 211); RECOVERY-1 "aggregate pending buckets = per-user eligible receipts"; APR0-1 "APR0 combined with loss" | **INV-1 tracks I-a (stop/collect), I-b (CDO requestWithdraw, normal claims), I-d (deposits, frames)**; deployment establishment: all words zero |
| 23 | `collected_backing` | `GuardedCollectedBacking` (slot 225 = 0 → `CollectedInstantReserveBacking`, = A-INV-COLLECTED-1; amended after PR #43 CE) | RECOVERY-1 finalization, CLAIM-1 reserve conservation | **INV-1 track I-c** (finalizeDefault / finalizeDefaultRecovery; FinalizeSelfRecoveryCE excluded) |

Per-guarantee field sets:
- APR0-1: 1, 10, 11, 12, 21, 22.
- LOSS-1: 2, 4, 5, 6, 18, 20, 21, 22.
- RECOVERY-1: 2, 3, 5, 6, 13, 14, 15, 16, 19, 22, 23.
- CLAIM-1: 2, 3, 6, 13, 14, 15, 16, 19, 20, 23.
- PRICE-1 (episode composition): 1, 4, 7, 8, 9, 17, 18.
- INTEREST-1: 1, 7, 8, 9, 17, 19, 21.

Field 22 caveats (for INV-1): closed pools (`epochEndDate = 0`) record 226
without increasing 211 (source L277-293), hence the open-pool guard; APR0 net
interest is added to 211 only inside `stopEpoch` before collection, so the
equality is a transaction-boundary fact. If INV-1 refutes it on reachable
states, the counterexample is a finding and the field is revised by the controller.
