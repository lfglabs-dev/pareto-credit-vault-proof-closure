import ParetoCreditVault.Audit.Verity.Source.InvFinalizeAllowance
import ParetoCreditVault.Audit.Verity.Source.InvFinalizeLedger
import ParetoCreditVault.Audit.Verity.Source.InvFinalizeCollectedCE
import ParetoCreditVault.Audit.Verity.Source.InvFinalizeReserve
import ParetoCreditVault.Audit.Verity.Source.InvFinalizeSelfFrame
import ParetoCreditVault.Audit.Verity.Source.InvFinalizeCdoReserve

/-!
Axiom audit, track `InvFinalize` (INV-1 I-c). Every entry must list only
`propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.erc20_transferFrom_self_zero
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeSelfRecoveryCE.excluded_selfAllowance
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeSelfRecoveryCE.excluded_FinalizeInvD
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeSelfRecoveryPausedCE.excluded_selfAllowance
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeSelfRecoveryPausedCE.excluded_FinalizeInvD
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.selfAllowance_finalize_nonvacuous
#print axioms ParetoCreditVault.Audit.Verity.Source.InitializationAllowanceFrame.initialize_self_profile
#print axioms ParetoCreditVault.Audit.Verity.Source.Deployment.run_self_allowance
#print axioms ParetoCreditVault.Audit.Verity.Source.Deployment.run_initialFinalizeInvD
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.finalizeDefault_post_defaulted
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.finalizeDefault_PendingLedger
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.finalizeDefault_boundary_clauses
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE.collected_backing_not_preserved
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE.before_ClosureInvD
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE.after_reserveBound
#print axioms ParetoCreditVault.Audit.Verity.Source.Recovery1Full.success_recovery_source_allowance
#print axioms ParetoCreditVault.Audit.Verity.Source.Recovery1Full.successful_reserve_bound
#print axioms ParetoCreditVault.Audit.Verity.Source.Recovery1Full.successful_self_allowance_zero
#print axioms ParetoCreditVault.Audit.Verity.Source.Recovery1Full.successful_finalized_word
#print axioms ParetoCreditVault.Audit.Verity.Source.Recovery1Full.FundedWitness.reserve_bound_nonvacuous
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.selfAllowance_safeTransfer
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.selfAllowance_safeTransferFrom
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.selfAllowance_cdo_safeTransfer
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.selfAllowance_cdo_safeTransferFrom
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.selfAllowance_deployment_zero
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefault_success_hop
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.finalize_tail_word
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.skimState_keep
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdo_finalizeDefault_preserves_ReserveBound
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdo_finalizeDefault_preserves_selfAllowance
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE.cdo_finalize_reserve_nonvacuous
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdo_finalizeDefault_strategy_frame
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdo_finalizeDefault_strategy_slot
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdo_finalizeDefault_preserves_LossPriceEpochs
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.recoveryFinalPost_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdo_finalizeDefault_other_world
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdo_finalizeDefault_preserves_TrancheConsistency
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.recoveryFinalPost_frame_init
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdo_finalizeDefault_preserves_NoOrphanReceipts
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdo_finalizeDefault_preserves_bucket_fields
