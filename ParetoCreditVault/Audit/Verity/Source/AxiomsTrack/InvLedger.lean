import ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy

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
