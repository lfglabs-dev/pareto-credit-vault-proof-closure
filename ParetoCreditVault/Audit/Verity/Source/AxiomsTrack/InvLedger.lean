import ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy
import ParetoCreditVault.Audit.Verity.Source.InvLedgerStep
import ParetoCreditVault.Audit.Verity.Source.InvLedgerWitness
import ParetoCreditVault.Audit.Verity.Source.InvLedgerObstruction

/-!
Axiom audit, track I-d (`InvLedger` / `InvFactsDeploy`). Every entry must list
only `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms ParetoCreditVault.Audit.Verity.Source.InvFactsDeployFrame.run_pending
#print axioms ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy.pendingLedger_of_zero
#print axioms ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy.run_PendingLedger
#print axioms ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy.run_InvFacts
#print axioms ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy.Witness.after_InvFacts
#print axioms ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy.Witness.after_ledger_guard_live
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.facts_of_closure_ledger
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.pendingLedger_vacuous_closed
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.pendingLedger_vacuous_defaulted
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.pendingLedger_of_delta
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.pendingLedger_transport
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.controlFrame_preserves_PendingLedger
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.pause_preserves_PendingLedger
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.unpause_preserves_PendingLedger
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.emergencyShutdown_preserves_PendingLedger
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.restoreOperations_preserves_PendingLedger
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.pendingLedger_of_cleared
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.normalReceipt_zero_of_noFuture
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.InvFacts_step
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.Witness.control_nonvacuous
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.Witness.transport_nonvacuous
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.Witness.delta_nonvacuous
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.Witness.cleared_nonvacuous
#print axioms ParetoCreditVault.Audit.Verity.Source.InvLedger.Witness.stop_boundary_obstruction
