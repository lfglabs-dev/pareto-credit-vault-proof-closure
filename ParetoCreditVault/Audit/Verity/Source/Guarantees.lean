import ParetoCreditVault.Audit.Verity.Source.Price1
import ParetoCreditVault.Audit.Verity.Source.Price1Proof
import ParetoCreditVault.Audit.Verity.Source.G5Price
import ParetoCreditVault.Audit.Verity.Source.Apr1
import ParetoCreditVault.Audit.Verity.Source.G5Apr
import ParetoCreditVault.Audit.Verity.Source.Interest1
import ParetoCreditVault.Audit.Verity.Source.Interest1Start
import ParetoCreditVault.Audit.Verity.Source.Interest1Stop
import ParetoCreditVault.Audit.Verity.Source.G5Interest
import ParetoCreditVault.Audit.Verity.Source.Apr0Full
import ParetoCreditVault.Audit.Verity.Source.G1Apr0
import ParetoCreditVault.Audit.Verity.Source.G1Apr0StopSettlement
import ParetoCreditVault.Audit.Verity.Source.G1Apr0Witness
import ParetoCreditVault.Audit.Verity.Source.G1Apr0Nonvacuity
import ParetoCreditVault.Audit.Verity.Source.Loss1Full
import ParetoCreditVault.Audit.Verity.Source.G2Loss
import ParetoCreditVault.Audit.Verity.Source.G2LossWitness
import ParetoCreditVault.Audit.Verity.Source.G2LossClosure
import ParetoCreditVault.Audit.Verity.Source.G3Recovery
import ParetoCreditVault.Audit.Verity.Source.G3RecoveryBoundaryObstruction
import ParetoCreditVault.Audit.Verity.Source.G3RecoveryClosure
import ParetoCreditVault.Audit.Verity.Source.G3RecoveryWitness
import ParetoCreditVault.Audit.Verity.Source.G4Claim
import ParetoCreditVault.Audit.Verity.Source.InvInterface
import ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy
import ParetoCreditVault.Audit.Verity.Source.InvFinalizeCheckpoint
import ParetoCreditVault.Audit.Verity.Source.InvClaimsStampClosure
import ParetoCreditVault.Audit.Verity.Source.InvLedgerStep

/-!
# Pareto Credit Vault — Top-Level Formal Audit Guarantees (`Guarantees.lean`)

This module serves as the single top-level entry point indexing the machine-checked
resolutions of all seven mandatory Pareto Credit Vault guarantees (`PRICE-1`, `APR-1`,
`INTEREST-1`, `APR0-1`, `LOSS-1`, `RECOVERY-1`, `CLAIM-1`) and the 23-clause inductive
cross-contract invariant (`INV-1` / `InvFacts`).

Every theorem in this module targets the generated 1-to-1 `verity_contract` models
(`Source.Cdo.IdleCDOEpochVariant`, `Source.Strategy.IdleCreditVault`, `Source.Tokens.IdleCDOTranche`,
`Source.Tokens.ERC20`) and depends only on standard foundational Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace ParetoCreditVault.Audit.Verity.Source.Guarantees

/-! ## 1. `PRICE-1` — Tranche Price Preservation and Permitted Reductions -/

/-- `PRICE-1` Counterexample (`CE-1`): Ordinary management-fee accrual during
`_updateAccounting` reduces `priceAA` without a borrower loss or default. -/
abbrev price1_management_fee_counterexample :=
  @Price1.price1_exception_restriction_refuted

/-- `PRICE-1` Counterexample (`CE-4`): A mid-epoch deposit (`depositDuringEpoch`) can break
the checkpoint inequality `priceAA * supply <= lastNAVAA * 1e18`, so a subsequent forced
`updateAccounting` lowers `priceAA`. -/
abbrev price1_depositDuringEpoch_counterexample :=
  @G5Price.depositDuringEpoch_excluded_CE4

/-- `PRICE-1-NO-FEE-EXCEPTIONS`: Over the `G5Price.PriceEpisode` step family (`updateAccounting`,
loss `stopEpoch`, and `finalizeDefault`) under `InvFacts` (which discharges `A-P1` and the fee
bound of `A-P3`), `A-P2` (`NoUnregisteredNavDrop`), `lastNAVBB < 2^255`, and non-empty `AA`
supply, saved `priceAA` does not decrease except on registered borrower loss, default
finalization, or positive management-fee accrual. -/
abbrev price1_no_fee_exceptions_episode :=
  @G5Price.price1_fees_episode

/-- `PRICE-1-NO-FEE-EXCEPTIONS` non-vacuity witness under `InvFacts`. -/
abbrev price1_no_fee_exceptions_witness :=
  @G5Price.Witness.price1_fees_joint_witness

/-! ## 2. `APR-1` — Current-Epoch APR Stability -/

/-- `APR-1` Counterexample (`CE-APR-1`): On commit `54502d1`, the manager's `setApr`
mutates `lastApr` while `isEpochRunning = 1` because the strategy setter lacks a
running-epoch guard. -/
abbrev apr1_unrestricted_setter_counterexample :=
  @Apr1.apr1_stability_refuted

/-- `APR-1` under `A7`: Under `InvFacts` and assumption `A7` (no strategy APR setter call
while an epoch is running), the APR used for running-epoch calculations stays fixed across
the modeled running-epoch entrypoints (`G5Apr.AprTrace`). -/
abbrev apr1_stable_under_A7 :=
  @G5Apr.apr1_trace_under_invfacts_A7

/-- `APR-1` non-vacuity witness under `InvFacts` and `A7`. -/
abbrev apr1_stable_under_A7_witness :=
  @G5Apr.Witness.apr1_joint_witness

/-! ## 3. `INTEREST-1` — Epoch Interest Accrual, Adjustments, and Settlement -/

/-- `INTEREST-1` Override Path (`CE-INTEREST-2`): Passing `_newApr = 0` and `_interest > 1`
to `_stopEpoch` overrides the committed fixed-rate interest (confirmed by client as an
intentional operational override feature). -/
abbrev interest1_override_replaces_commitment :=
  @Interest1Stop.interest2_override_refuted

/-- `INTEREST-1-EPISODE-SETTLEMENT` (Cash mode): From an `InvFacts` start state through an
episode trace to a normal cash `stopEpoch` (`_interest = 0`, `_lossAmount = 0`,
`pendingApr0Withdraws = 0`), `expectedEpochInterest` and `lastEpochInterest` match the
specification formula net of fees. -/
abbrev interest1_episode_cash_settlement :=
  @G5Interest.interest1_episode_cash_settlement

/-- `INTEREST-1-EPISODE-SETTLEMENT` (Minted mode): From an `InvFacts` start state through an
episode trace to a normal minted-interest `stopEpoch` (`_interest = 0`, `_lossAmount = 0`,
`pendingApr0Withdraws = 0`), `lastEpochInterest` matches the specification formula net of fees. -/
abbrev interest1_episode_minted_settlement :=
  @G5Interest.interest1_episode_minted_settlement

/-- `INTEREST-1-EPISODE-SETTLEMENT` joint non-vacuity witness under `InvFacts`. -/
abbrev interest1_episode_witness :=
  @G5Interest.interest1_joint_witness

/-! ## 4. `APR0-1` — Zero-APR Principal Once & Realized-Interest Share -/

/-- `APR0-1`: Generated single-call APR0 settlement theorem (`G1Apr0.generated_settlement_with_realized_share`)
showing that when `principalEpoch` has a positive recorded `apr0RateByEpoch` and is strictly
earlier than `epochNumber`, settlement credits the user's principal once and bounds their
realized interest by their pro-rata share of the epoch's APR0 allocation. -/
abbrev apr0_settlement_once_with_realized_share :=
  @G1Apr0.generated_settlement_with_realized_share

/-- `APR0-1-EPOCH-HISTORY`: Under `InvFacts`, `Apr0RateFresh`, and same-epoch request
history (`requestEpoch = currentEpoch`), immediate settlement after a public non-default
cash `stopEpoch` (`_interest > 1`) credits principal once and bounds realized interest by
the closing epoch's APR0 share. -/
abbrev apr0_public_stop_to_settlement :=
  @G1Apr0.public_stop_immediate_settlement_under_facts_fresh

/-- `APR0-1-EPOCH-HISTORY` multi-user positive-allocation non-vacuity witness. -/
abbrev apr0_positive_allocation_witness :=
  @G1Apr0Witness.PositiveLater.realized_share_nonvacuous

/-! ## 5. `LOSS-1` — Explicit Borrower Loss Allocation & `BB`-First Waterfall -/

/-- `LOSS-1` Counterexample: Literal unguarded `LOSS-1` statement (requiring net NAV change
to equal gross explicit loss `L` even when positive interest/fees are settled in the same
`stopEpoch`) is refuted under `InvFacts`. -/
abbrev loss1_unguarded_counterexample :=
  @G2LossClosure.literal_unguarded_loss1_counterexample_invFacts

/-- `LOSS-1-ALLOC`: Under `InvFacts`, `stopEpochWithDuration` with explicit loss $L$
allocates `pendingLoss = floor(L * Q / (A + Q))` to pending withdrawals $Q$ and
`activeLoss = L - pendingLoss` to active capital $A$. -/
abbrev loss1_pending_active_allocation :=
  @G2Loss.stopEpochWithDuration_allocation

/-- `LOSS-1` Waterfall & Conservation: Active loss is absorbed by `BB` tranche NAV first
and `AA` tranche NAV second, conserving total explicit loss across pending and active
tranches (paired with `G2LossClosure.stopEpoch_records_loss_prices_registeredLoss` under
`NegativeWaterfallEnabled` on the generated `stopEpoch`). -/
abbrev loss1_bb_first_waterfall_and_conservation :=
  @G2LossClosure.loss1_waterfall_and_accounting_conservation

/-- `LOSS-1` joint non-vacuity witness under `InvFacts`. -/
abbrev loss1_joint_witness :=
  @G2Loss.Witness.joint_nonvacuity

/-! ## 6. `RECOVERY-1` — One-Time Default Finalization & Shared Recovery Rate -/

/-- `RECOVERY-1` Boundary Obstruction: Once `defaulted ≠ 0`, the guarded `PendingLedger`
clause in `InvFacts` does not constrain pre-default receipt sums unless carried across the
default transition (`DefaultReceiptLedger`). -/
abbrev recovery1_boundary_obstruction :=
  @G3RecoveryBoundaryObstruction.ledger_not_implied

/-- `RECOVERY-1-RECEIPTS-BACKED`: Under `InvFacts`, `DefaultReceiptLedger`, `RefinesPareto`,
and `source ≠ strategy`, `finalizeDefaultRecovery` succeeds at most once, sets the shared
`defaultRecoveryRate`, and backs all normal and instant recovery entitlements with
`strategyUnderlyingBalance`. -/
abbrev recovery1_receipts_backed :=
  @G3RecoveryClosure.recovery_receipts_backed

/-- `RECOVERY-1-RECEIPTS-BACKED` (Reduced to `PendingLedger` when current APR0 rate is zero). -/
abbrev recovery1_receipts_backed_of_pending :=
  @G3RecoveryClosure.recovery_receipts_backed_of_pending_and_zero_rate

/-- `RECOVERY-1` public joint non-vacuity witness. -/
abbrev recovery1_public_witness :=
  @G3RecoveryWitness.public_joint_nonvacuity

/-! ## 7. `CLAIM-1` — Single-Use, Cross-User Isolated, Reserve-Backed Claims -/

/-- `CLAIM-1` Counterexample: Without `ReserveBound`, a funded withdrawal claim can revert
on insufficient underlying ERC-20 balance. -/
abbrev claim1_unbacked_reverts_counterexample :=
  @G4Claim.unbacked_funded_claim_reverts_CE

/-- `CLAIM-1-SINGLE-USE-RESERVE-BACKED` (Normal Claims): Under `InvFacts`, a successful CDO
`claimWithdrawRequest` transfers the user's entitlement once, zeroes the receipt (paired with
`G4Claim.strategy_claimWithdrawRequest_second_call_zero`), preserves all other users'
receipts, and maintains `ReserveBound`. -/
abbrev claim1_normal_single_use_reserve_backed :=
  @G4Claim.claim1_cdo_claimWithdrawRequest

/-- `CLAIM-1-SINGLE-USE-RESERVE-BACKED` (Instant Claims): Under `InvFacts`, a successful CDO
`claimInstantWithdrawRequest` transfers the user's entitlement once, zeroes the receipt
(paired with `G4Claim.strategy_claimInstantWithdrawRequest_second_call_zero`), preserves all
other users' receipts, and maintains `ReserveBound`. -/
abbrev claim1_instant_single_use_reserve_backed :=
  @G4Claim.claim1_cdo_claimInstantWithdrawRequest

/-- `CLAIM-1` normal funded claim joint witness under `InvFacts`. -/
abbrev claim1_normal_funded_witness :=
  @G4Claim.Witness.claim1_normal_funded_joint_witness

/-! ## 8. `INV-1` — Cross-Contract Invariant Establishment & Subsystem Preservation (`InvFacts`) -/

/-- `INV-1` Establishment at fresh generated deployment (`InvFacts` + `NoFutureNormalReceipts`). -/
abbrev inv1_established_at_deployment :=
  @InvLedger.run_InvFacts_noFuture

/-- `INV-1` Preservation across `finalizeDefault` (`FinalizeInvD` + guarded collected backing). -/
abbrev inv1_preserved_by_finalizeDefault :=
  @Invariant.cdo_finalizeDefault_preserves_FinalizeInvD

/-- `INV-1` Preservation of `StampCurrent` across CDO normal claims. -/
abbrev inv1_preserved_by_claims :=
  @Invariant.InvClaimsStamp.cdo_claim_preserves_StampCurrent

/-- `INV-1` Conditional step-induction harness across the pending-withdrawal ledger
(parameterized by `InvLedger.InvFactsStepObligations`). -/
abbrev inv1_preserved_by_ledger_step :=
  @InvLedger.InvFacts_step_facts

end ParetoCreditVault.Audit.Verity.Source.Guarantees

