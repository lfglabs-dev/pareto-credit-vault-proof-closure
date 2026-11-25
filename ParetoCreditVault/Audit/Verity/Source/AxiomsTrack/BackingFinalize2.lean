import ParetoCreditVault.Audit.Verity.Source.BackingShardFinalize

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

end ParetoCreditVault.Audit.Verity.Source
