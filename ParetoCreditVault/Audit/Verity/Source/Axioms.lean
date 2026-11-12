import ParetoCreditVault.Audit.Verity.Source.Gate1Parity
import ParetoCreditVault.Audit.Verity.Source.Gate1ParityCdo
import ParetoCreditVault.Audit.Verity.Source.Gate1ParityEpoch
import ParetoCreditVault.Audit.Verity.Source.Gate1ParityEpoch16
import ParetoCreditVault.Audit.Verity.Source.MutationWitness
import ParetoCreditVault.Audit.Verity.Source.Price1
import ParetoCreditVault.Audit.Spec.PriceArithmetic
import ParetoCreditVault.Audit.Verity.Source.Apr1
import ParetoCreditVault.Audit.Verity.Source.Interest1
import ParetoCreditVault.Audit.Spec.Apr0Arithmetic
import ParetoCreditVault.Audit.Verity.Source.Apr0
import ParetoCreditVault.Audit.Spec.LossArithmetic
import ParetoCreditVault.Audit.Verity.Source.Loss1
import ParetoCreditVault.Audit.Spec.RecoveryArithmetic
import ParetoCreditVault.Audit.Verity.Source.Recovery1
import ParetoCreditVault.Audit.Spec.ClaimArithmetic
import ParetoCreditVault.Audit.Verity.Source.Claim1
import ParetoCreditVault.Audit.Verity.Source.HopWitness
import ParetoCreditVault.Audit.Verity.Source.Price1Proof
import ParetoCreditVault.Audit.Verity.Source.Fidelity
import ParetoCreditVault.Audit.Verity.Source.Interest1Start
import ParetoCreditVault.Audit.Verity.Source.StepsLinks

/-!
Axiom audit of the Gate-1 parity lemmas re-proved on the generated model,
of the mutation witness, and of the PRICE-1, APR-1, INTEREST-1, APR0-1, LOSS-1 and RECOVERY-1 lemmas, witnesses and counterexamples, and of the cross-contract hop witnesses (`HopWitness`). The build log of this module is the axiom summary
pasted in the closure PR: every entry must list only `propext`,
`Classical.choice` and `Quot.sound` (no `sorryAx`, no `Lean.ofReduceBool`,
no project axioms).
-/

namespace ParetoCreditVault.Audit.Verity.Source

#print axioms Gate1Parity.live_getApr_reads_lastApr
#print axioms Gate1ParityCdo.live_cdo__getStrategyApr_is_external_getApr
#print axioms Gate1Parity.setApr_rejected_caller
#print axioms Gate1Parity.setApr_rejected_caller_rolls_back
#print axioms Gate1Parity.setApr_above_cap
#print axioms Gate1Parity.setApr_above_cap_rolls_back
#print axioms Gate1Parity.setAprs_auth_failure_rolls_back_unscaled
#print axioms Gate1Parity.setAprsWithBuffer_zero_duration_uses_unscaled
#print axioms Gate1Parity.setMaxApr_rejected_caller_rolls_back
#print axioms Gate1Parity.late_transfer_failure_rolls_back_world
#print axioms Gate1Parity.finalizeDefaultRecovery_late_transfer_rolls_back
#print axioms Gate1Parity.claimWithdrawRequest_failure_rolls_back
#print axioms Gate1ParityEpoch.finalizeDefault_failure_rolls_back
#print axioms Gate1ParityEpoch.caught_self_call_starts_at_pre_call_snapshot
#print axioms Gate1ParityEpoch.sendFunds_success_body_failure_is_not_caught
#print axioms Gate1ParityEpoch.trySendFundsToBorrower_failed_call_keeps_outer_snapshot_as_catch_start
#print axioms MutationWitness.virtualPriceAux_floor_witness

-- PRICE-1 (brief `audit/briefs/guarantee-price-1.md`): independent-domain lemmas
#print axioms ParetoCreditVault.Audit.Spec.PriceArithmetic.virtualPrice_ge_saved_of_nonneg_gain
#print axioms ParetoCreditVault.Audit.Spec.PriceArithmetic.virtualPrice_lt_saved_of_loss
#print axioms ParetoCreditVault.Audit.Spec.PriceArithmetic.savedPriceCoherent_mint
#print axioms ParetoCreditVault.Audit.Spec.PriceArithmetic.savedPriceCoherent_burn
-- PRICE-1: generated-model counterexample CE-1 and witnesses
#print axioms Price1.ce1_step_succeeds_without_shutdown
#print axioms Price1.management_fee_reduces_priceAA
#print axioms Price1.ce1_exists_reduction
#print axioms Price1.price1_exception_restriction_refuted
#print axioms Price1.no_management_fee_keeps_priceAA
#print axioms Price1.positive_gain_keeps_or_raises_priceAA
#print axioms Price1.zero_delta_keeps_saved_price
#print axioms Price1.ce1_is_management_fee_accrual
#print axioms Price1.ce1_within_revised_exceptions
#print axioms Price1.no_management_fee_no_accrual
#print axioms Price1Proof.virtualPriceAux_ge_saved
#print axioms Price1Proof.virtualPriceAux_priceBB_ge_saved
#print axioms Price1Proof.updateAccounting_priceAA_ge
#print axioms Price1Proof.price1_revised_under_assumptions
#print axioms Price1Proof.erc20_transfer_nonMap
#print axioms Price1Proof.hopCall_erc20_transfer_slotAgree
#print axioms Price1Proof.epochUpdateAccounting_priceAA_ge
#print axioms Price1Proof.publicUpdateAccounting_factors
#print axioms Price1Proof.publicUpdateAccounting_priceAA_ge
#print axioms Price1Proof.price1_source_entrypoints_under_assumptions
#print axioms Price1Proof.ce1_satisfies_assumptions
#print axioms Price1Proof.noFee_satisfies_assumptions
-- APR-1 (brief `audit/briefs/guarantee-apr-1.md`): remediation and internal-helper witnesses + theorem under A7
#print axioms Apr1.setApr_nonCdo_running_reverts
#print axioms Apr1.setApr_nonCdo_running_rolls_back
#print axioms Apr1.setAprs_nonCdo_running_rolls_back
#print axioms Apr1.setAprsWithBuffer_nonCdo_running_rolls_back
#print axioms Apr1.ce_epoch_running
#print axioms Apr1.ce_manager_setApr_reverts_while_running
#print axioms Apr1.internal_setApr_buffer_writes_lastApr_preserves_unscaled
#print axioms Apr1.internal_setApr_buffer_witness
#print axioms Apr1.owner_setMaxApr_run
#print axioms Apr1.owner_setManager_run
#print axioms Apr1.manager_setCanTransfer_run
#print axioms Apr1.setAprsWithBuffer_rejected_caller_rolls_back
#print axioms Apr1.apr_used_stable_under_A7
-- INTEREST-1 (brief `audit/briefs/guarantee-interest-1.md`): theorems and witnesses
#print axioms Interest1.divPanic_run_of_ne
#print axioms Interest1.mulPanic_run_of_le
#print axioms Interest1.div_val
#print axioms Interest1.calcInterestWithApr_faithful
#print axioms Interest1.child_getStrategyApr
#print axioms Interest1.calcInterest_faithful
#print axioms Interest1.calc_witness
#print axioms Interest1.calc_witness_truncation
#print axioms Interest1.expected_w1
#print axioms Interest1.start_formula_positive_adjustment
#print axioms Interest1.expected_w2
#print axioms Interest1.start_formula_clamped_negative
#print axioms Interest1.expected_w3
#print axioms Interest1.start_formula_small_negative
-- APR0-1 (brief `audit/briefs/guarantee-apr0-1.md`): independent-domain lemmas
#print axioms ParetoCreditVault.Audit.Spec.Apr0Arithmetic.storedRate_w1
#print axioms ParetoCreditVault.Audit.Spec.Apr0Arithmetic.storedRate_zero_principal
#print axioms ParetoCreditVault.Audit.Spec.Apr0Arithmetic.perUserInterest_w1
#print axioms ParetoCreditVault.Audit.Spec.Apr0Arithmetic.apr0_once_of_rate
#print axioms ParetoCreditVault.Audit.Spec.Apr0Arithmetic.claim_basis_ne_burn
#print axioms ParetoCreditVault.Audit.Spec.Apr0Arithmetic.positive_realized_interest
#print axioms ParetoCreditVault.Audit.Spec.Apr0Arithmetic.residue_three_users
#print axioms ParetoCreditVault.Audit.Spec.Apr0Arithmetic.rounded_sum_two_users
-- APR0-1: generated-model slot layout and named-assumption instantiations
#print axioms Apr0.slots_of_apr0_surface
#print axioms Apr0.recovery_full_is_1e18
#print axioms Apr0.apr0_once_generated
#print axioms Apr0.apr0_positive_realized
#print axioms Apr0.claim_basis_distinct_from_burn
-- LOSS-1 (brief `audit/briefs/guarantee-loss-1.md`): independent-domain lemmas
#print axioms ParetoCreditVault.Audit.Spec.LossArithmetic.pending_split_w1
#print axioms ParetoCreditVault.Audit.Spec.LossArithmetic.remainder_w1
#print axioms ParetoCreditVault.Audit.Spec.LossArithmetic.explicit_loss_w1
#print axioms ParetoCreditVault.Audit.Spec.LossArithmetic.pending_zero_all_active
#print axioms ParetoCreditVault.Audit.Spec.LossArithmetic.residue_floor
#print axioms ParetoCreditVault.Audit.Spec.LossArithmetic.bb_first_absorbed
#print axioms ParetoCreditVault.Audit.Spec.LossArithmetic.bb_first_overflow
#print axioms ParetoCreditVault.Audit.Spec.LossArithmetic.bb_aa_sum
#print axioms ParetoCreditVault.Audit.Spec.LossArithmetic.recovery_price_w1
#print axioms ParetoCreditVault.Audit.Spec.LossArithmetic.recovery_price_zero
#print axioms ParetoCreditVault.Audit.Spec.LossArithmetic.aa_only_absorbs_all
-- LOSS-1: generated-model slot layout, named-assumption instantiations, kernel witnesses
#print axioms Loss1.slots_of_loss_surface
#print axioms Loss1.recovery_full_is_1e18
#print axioms Loss1.explicit_loss_generated
#print axioms Loss1.pending_zero_all_active_generated
#print axioms Loss1.preview_zero_loss_keeps_pending
#print axioms Loss1.bb_first_waterfall
#print axioms Loss1.aa_only_absorbs_generated
-- RECOVERY-1 (brief `audit/briefs/guarantee-recovery-1.md`): independent-domain lemmas
#print axioms ParetoCreditVault.Audit.Spec.RecoveryArithmetic.multiplier_defined_w1
#print axioms ParetoCreditVault.Audit.Spec.RecoveryArithmetic.multiplier_undefined_zero
#print axioms ParetoCreditVault.Audit.Spec.RecoveryArithmetic.recovery_multiplier_w1
#print axioms ParetoCreditVault.Audit.Spec.RecoveryArithmetic.multiplier_zero_recovery
#print axioms ParetoCreditVault.Audit.Spec.RecoveryArithmetic.multiplier_subprecision
#print axioms ParetoCreditVault.Audit.Spec.RecoveryArithmetic.multiplier_par
#print axioms ParetoCreditVault.Audit.Spec.RecoveryArithmetic.multiplier_above_par
#print axioms ParetoCreditVault.Audit.Spec.RecoveryArithmetic.total_basis_w1
#print axioms ParetoCreditVault.Audit.Spec.RecoveryArithmetic.reserve_amount_w1
#print axioms ParetoCreditVault.Audit.Spec.RecoveryArithmetic.shared_multiplier_par
#print axioms ParetoCreditVault.Audit.Spec.RecoveryArithmetic.shared_multiplier_half
#print axioms ParetoCreditVault.Audit.Spec.RecoveryArithmetic.one_time_finalization_w1
-- RECOVERY-1: generated-model slot layout, named-assumption instantiations, kernel witnesses
#print axioms Recovery1.slots_of_recovery_surface
#print axioms Recovery1.recovery_full_is_1e18
#print axioms Recovery1.one_time_finalization_generated
#print axioms Recovery1.recovery_multiplier_generated
#print axioms Recovery1.recovery_multiplier_undefined_generated
#print axioms Recovery1.finalize_twice_reverts
#print axioms Recovery1.reserve_accumulates
#print axioms Recovery1.reserve_locked_after_finalize
#print axioms Recovery1.pending_basis_no_instant
#print axioms Recovery1.prefunded_reserve_no_instant
-- CLAIM-1 (brief `audit/briefs/guarantee-claim-1.md`): independent-domain lemmas
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.conservation_w1
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.conservation_exhausted
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.conservation_dust
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.old_funded_preserves_reserve
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.payout_par
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.payout_half
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.payout_w1
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.payout_zero_price
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.payout_zero_basis
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.remaining_after_w1
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.two_user_sequence
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.post_default_no_second_haircut
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.single_use_w1
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.single_use_empty
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.single_use_zero_payout_clears
#print axioms ParetoCreditVault.Audit.Spec.ClaimArithmetic.conservation_generated_shape
-- CLAIM-1: generated-model slot layout, named-assumption instantiations, kernel witnesses
#print axioms Claim1.slots_of_claim_surface
#print axioms Claim1.recovery_full_is_1e18
#print axioms Claim1.conservation_generated
#print axioms Claim1.conservation_exhausted_generated
#print axioms Claim1.single_use_generated
#print axioms Claim1.old_funded_preserves_reserve_generated
#print axioms Claim1.post_default_no_second_haircut_generated
#print axioms Claim1.transfer_zero_is_noop
#print axioms Claim1.funded_zero_is_noop
#print axioms Claim1.recovery_overdraw_reverts

#print axioms HopWitness.defaultBBBasis_reads_cdo_generated
#print axioms HopWitness.lossActiveBasis_reads_cdo_generated

-- Model fidelity at the Verity integration pin 6171e73a (PR #2458 runtime-target
-- dispatch, PR #2459 symbolic mapChain channel): `Source/Fidelity.lean`
#print axioms Fidelity.epoch_trancheMint_is_hopCall
#print axioms Fidelity.epoch_trancheBurn_is_hopCall
#print axioms Fidelity.epoch_trancheSupply_is_hopCallView
#print axioms Fidelity.epoch_userTrancheBal_is_hopCallView
#print axioms Fidelity.trancheSupply_reads_tranche_totalSupply
#print axioms Fidelity.tranche_mint
#print axioms Fidelity.trancheMint_supply
#print axioms Fidelity.mintShares_supply
#print axioms Fidelity.mintSharesAtCurrPrice_supply
#print axioms Fidelity.withdrawsRequestsByEpoch_write_separated
#print axioms Fidelity.apr0Users_write_separated
#print axioms Fidelity.apr0Users_member_write_separated
#print axioms Price1Proof.trancheSupply_eq
#print axioms Price1Proof.hopCall_erc20_transfer_priceView
#print axioms Price1Proof.priceBounds_of_compositeEntry
#print axioms Links.paretoLinks_transfer_token
#print axioms Links.paretoLinks_transfer_strategy

-- INTEREST-1 start side on the generated `startEpoch`; strategy view through the responder
#print axioms Interest1Start.startEpoch_expectedEpochInterest
#print axioms StepsLinks.prepareStop_noApr0

end ParetoCreditVault.Audit.Verity.Source
