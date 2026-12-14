import ParetoCreditVault.Audit.Verity.Source.Guarantees

/-!
Top-level axiom audit across all 7 final guarantees, A-P2 backing closure, and `INV-1` in `Guarantees.lean`.
Each of the 46 entries is a `theorem` declared in `Guarantees.lean`: one entry
per theorem of that file, including the two `decide` checks used by the
management-fee witnesses.
Every entry must depend only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace ParetoCreditVault.Audit.Verity.Source

-- 1. PRICE-1
#print axioms Guarantees.price1_management_fee_counterexample
#print axioms Guarantees.price1_depositDuringEpoch_counterexample
#print axioms Guarantees.price1_no_fee_exceptions_episode
#print axioms Guarantees.price1_full_lifecycle_episode
#print axioms Guarantees.price1_no_fee_exceptions_witness
#print axioms Guarantees.backing_all_obligations
#print axioms Guarantees.price1_backed_lifecycle_episode
#print axioms Guarantees.price1_backed_lifecycle_witness

-- 2. APR-1
#print axioms Guarantees.apr1_manager_setApr_reverts_while_running
#print axioms Guarantees.apr1_internal_setApr_buffer_witness
#print axioms Guarantees.apr1_stable_under_A7
#print axioms Guarantees.apr1_stable_under_A7_witness

-- 3. INTEREST-1
#print axioms Guarantees.interest1_override_replaces_commitment
#print axioms Guarantees.interest1_episode_cash_settlement
#print axioms Guarantees.interest1_episode_minted_settlement
#print axioms Guarantees.interest1_episode_default_reset
#print axioms Guarantees.interest1_episode_witness

-- 4. APR0-1
#print axioms Guarantees.apr0_settlement_once_with_realized_share
#print axioms Guarantees.apr0_public_stop_to_settlement
#print axioms Guarantees.apr0_positive_allocation_witness

-- 5. LOSS-1
#print axioms Guarantees.loss1_unguarded_counterexample
#print axioms Guarantees.loss1_pending_active_allocation
#print axioms Guarantees.loss1_bb_first_waterfall_and_conservation
#print axioms Guarantees.loss1_joint_witness
#print axioms Guarantees.loss1_single_tranche_fixed_rate_interest_before_loss_witness

-- 6. RECOVERY-1
#print axioms Guarantees.recovery1_boundary_obstruction
#print axioms Guarantees.recovery1_receipts_backed
#print axioms Guarantees.recovery1_receipts_backed_of_pending
#print axioms Guarantees.recovery1_cdo_finalizeDefault_receipts_backed
#print axioms Guarantees.recovery1_public_witness

-- 7. CLAIM-1
#print axioms Guarantees.claim1_unbacked_reverts_counterexample
#print axioms Guarantees.claim1_normal_single_use_reserve_backed
#print axioms Guarantees.claim1_instant_single_use_reserve_backed
#print axioms Guarantees.claim1_normal_funded_witness

-- 8. INV-1
#print axioms Guarantees.inv1_established_at_deployment
#print axioms Guarantees.inv1_preserved_by_finalizeDefault
#print axioms Guarantees.inv1_preserved_by_claims
#print axioms Guarantees.inv1_preserved_by_ledger_step

-- 9. Constrained Boundary & Counterexample Theorems
#print axioms Guarantees.loss1_interest_before_loss_counterexample_stopEpoch
#print axioms Guarantees.ce4_depositDuringEpoch_reverts_when_AYS_active
#print axioms Guarantees.ce4_depositDuringEpoch_preserves_lastNAVAA_accounting
#print axioms Guarantees.twoTrancheBufferCheck_true
#print axioms Guarantees.price1_managementFee_pro_rata_split_witness
#print axioms Guarantees.tinyBBCheck_true
#print axioms Guarantees.price1_managementFee_tiny_BB_survives_witness
#print axioms Guarantees.price1_virtualPriceAux_AA_ge_saved_when_bb_absorbs

end ParetoCreditVault.Audit.Verity.Source

