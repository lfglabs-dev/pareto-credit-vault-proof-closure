import ParetoCreditVault.Audit.Verity.Source.InvFinalizeAllowance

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
