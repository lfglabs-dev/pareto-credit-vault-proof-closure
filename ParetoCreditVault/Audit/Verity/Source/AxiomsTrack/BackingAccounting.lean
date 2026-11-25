import ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting

/-!
Axiom audit, track `BackingAccounting` (Gen-2 accounting shard). Every entry
must list only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ParetoCreditVault.Audit.Verity.Source

#print axioms BackingShardAccounting.alias_refines
#print axioms BackingShardAccounting.alias_not_wired
#print axioms BackingShardAccounting.alias_backing
#print axioms BackingShardAccounting.alias_cash
#print axioms BackingShardAccounting.alias_overBacked
#print axioms BackingShardAccounting.alias_public_overBacked
#print axioms BackingShardAccounting.not_backing_of_overBacked
#print axioms BackingShardAccounting.updateAccountingBacking_of_ne
#print axioms BackingShardAccounting.backingAccounting_of_ne
#print axioms BackingShardAccounting.alias_tranches_eq

end ParetoCreditVault.Audit.Verity.Source
