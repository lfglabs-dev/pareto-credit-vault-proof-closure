import ParetoCreditVault.Audit.Verity.Source.BackingShardStart

/-!
Axiom audit, track `BackingStop` (Gen-2 start/stop shards). Every entry
must list only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ParetoCreditVault.Audit.Verity.Source

#print axioms BackingShardStart.aliasStart_wiring
#print axioms BackingShardStart.aliasStart_refines
#print axioms BackingShardStart.aliasStart_backing
#print axioms BackingShardStart.aliasStart_overBacked
#print axioms BackingShardStart.aliasStart_tranches_eq
#print axioms BackingShardStart.backingStart_false

end ParetoCreditVault.Audit.Verity.Source
