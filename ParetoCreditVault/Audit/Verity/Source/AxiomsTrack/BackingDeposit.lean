import ParetoCreditVault.Audit.Verity.Source.BackingShardDeposit

/-!
Axiom audit, track `Backing`, shard B2 (`BackingShardDeposit`). Every entry must list
only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ParetoCreditVault.Audit.Verity.Source

#print axioms BackingShardDeposit.broken_success
#print axioms BackingShardDeposit.runs_broken
#print axioms BackingShardDeposit.baseCE_wiring
#print axioms BackingShardDeposit.epochCE_wiring
#print axioms BackingShardDeposit.baseCE_inv
#print axioms BackingShardDeposit.epochCE_inv
#print axioms BackingShardDeposit.baseCE_refines
#print axioms BackingShardDeposit.epochCE_refines
#print axioms BackingShardDeposit.baseCE_keyring
#print axioms BackingShardDeposit.epochCE_keyring
#print axioms BackingShardDeposit.baseCE_not_premise
#print axioms BackingShardDeposit.epochCE_not_premise
#print axioms BackingShardDeposit.backingDeposit_conjuncts_false
#print axioms BackingShardDeposit.backingDeposit_false

end ParetoCreditVault.Audit.Verity.Source
