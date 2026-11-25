import ParetoCreditVault.Audit.Verity.Source.BackingShardFinalize
import ParetoCreditVault.Audit.Verity.Source.BackingFinalizePremised
import ParetoCreditVault.Audit.Verity.Source.BackingFinalizeProved

/-!
Axiom audit, B7 (`Pending.BackingFinalize`). Every entry must list only
`propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ParetoCreditVault.Audit.Verity.Source

#print axioms BackingShardFinalize.Witness.run_observations
#print axioms BackingShardFinalize.Witness.before_wiring
#print axioms BackingShardFinalize.Witness.before_backing
#print axioms BackingShardFinalize.Witness.before_premise
#print axioms BackingShardFinalize.Witness.before_aa_empty
#print axioms BackingShardFinalize.Witness.before_navBB_zero
#print axioms BackingShardFinalize.backingFinalize_counterexample
#print axioms BackingShardFinalize.backingFinalize_false
#print axioms BackingFinalizePremised.trancheGainOf_zero
#print axioms BackingFinalizePremised.seedQ_gain_zero
#print axioms BackingFinalizePremised.backingFinalize_prePremised
#print axioms BackingFinalizeProved.finalActiveNAV_lt
#print axioms BackingFinalizeProved.finalizeDefault_recovery_bound
#print axioms BackingFinalizeProved.preAccounting_of
#print axioms BackingFinalizeProved.backingFinalize_proved

end ParetoCreditVault.Audit.Verity.Source
