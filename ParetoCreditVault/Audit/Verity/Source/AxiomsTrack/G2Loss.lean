import ParetoCreditVault.Audit.Verity.Source.G2Loss
import ParetoCreditVault.Audit.Verity.Source.G2LossAPR0
import ParetoCreditVault.Audit.Verity.Source.G2LossAPR0Witness
import ParetoCreditVault.Audit.Verity.Source.G2LossAPR0WitnessFacts
import ParetoCreditVault.Audit.Verity.Source.G2LossClosure
import ParetoCreditVault.Audit.Verity.Source.G2LossCombined
import ParetoCreditVault.Audit.Verity.Source.G2LossFrames
import ParetoCreditVault.Audit.Verity.Source.G2LossFramesWitness
import ParetoCreditVault.Audit.Verity.Source.G2LossLedger
import ParetoCreditVault.Audit.Verity.Source.G2LossLedgerWitness
import ParetoCreditVault.Audit.Verity.Source.G2LossOverride
import ParetoCreditVault.Audit.Verity.Source.G2LossOverrideWitness
import ParetoCreditVault.Audit.Verity.Source.G2LossWitness
import ParetoCreditVault.Audit.Verity.Source.G2LossWitnessFacts

#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.ledger_identification
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.normalQ_channel
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.successful_stop_ledger_guards
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.successful_stop_entry_ledger
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.openAPR0Sum_zero
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.internal_allocation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.stopEpochWithDuration_allocation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.stopEpoch_loss_zero
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.fixed_override_guard
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.stopS1_apr0_cash_loss_success
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.stopS1_apr0_minted_loss_success
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.cash_allocation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.minted_allocation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.stopEpochWithDuration_allocation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.public_run
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.override_run
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.receipt_backed
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.actual_pending_values
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.apr0_joint_nonvacuity
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.combined_joint_nonvacuity
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.cdo_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.strat_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.tok_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.aa_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.bb_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.user_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.borrower_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.val20
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.val100
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.val1000
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.underlying
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.strategy
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.aa
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.bb
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.deployment
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.stamp_zero
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.apr0_principal
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.apr0_sum
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.phase4
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.closure
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.receipt_zero
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.normal_bucket
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.ledger
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.running_end
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.collected
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.facts
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossCombined.preparation_withJ
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossCombined.prepared_withJ
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossCombined.keep_preparation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossCombined.preparation_readSlot
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossCombined.stopS1_cash_loss_success
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossCombined.stopS1_minted_loss_success
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossCombined.cash_allocation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossCombined.minted_allocation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossCombined.stopEpochWithDuration_allocation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossFrames.cash_receipts_repricing
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossFrames.public_loss_price_epochs
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.pull_ready
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.active_remainder
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.frames_joint_nonvacuity
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossLedger.commit_pending_delta
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossLedger.allocate_pending_delta
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossLedger.ready_pending_delta
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossLedger.prepare_pending_delta
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossLedger.hop_pending_delta
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossLedger.s1_pending_delta
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossLedger.internal_pending_delta
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossLedger.stopEpochWithDuration_pending_ledger
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossLedger.stopEpochWithDuration_receipt_allocation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.zero_override_receipt_joint_nonvacuity
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.fixed_override_receipt_joint_nonvacuity
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossOverride.stopS0_override_loss_success
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossOverride.stopS1_override_cash_loss_success
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossOverride.stopS1_override_minted_loss_success
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossOverride.stopS2_cap_factor
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossOverride.stopS2_allocation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossOverride.cash_allocation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossOverride.minted_allocation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossOverride.stopEpochWithDuration_allocation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossOverride.Witness.public_run
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossOverride.Witness.joint_nonvacuity
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.entry_check
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.preparation_check
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.accrual_check
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.pulled_check
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.funding_check
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.accounting_check
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.netted_check
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.finish_check
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.finished_check
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.accrual_pb0
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.run
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.public_run
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.joint_nonvacuity
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.cdo_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.strat_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.tok_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.aa_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.bb_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.user_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.borrower_nat
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.val20
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.val100
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.val1000
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.underlying
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.strategy
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.aa
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.bb
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.deployment
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.apr0_zero
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.apr0_sum_zero
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.phase4
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.closure
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.receipt
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.normal_bucket
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.ledger
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.running_end
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.collected
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness.facts
#print axioms ParetoCreditVault.Audit.Verity.Source.G2Loss.APR0Witness.facts
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossClosure.literal_unguarded_loss1_counterexample_stopEpoch
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossClosure.literal_unguarded_loss1_counterexample_invFacts
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossClosure.literal_unguarded_loss1_counterexample_zeroSupply
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossClosure.bbFirst_waterfall_split
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossClosure.bbFirst_seniority
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossClosure.tranche_nav_conservation
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossClosure.stopEpoch_records_loss_prices_registeredLoss
#print axioms ParetoCreditVault.Audit.Verity.Source.G2LossClosure.loss1_waterfall_and_accounting_conservation
