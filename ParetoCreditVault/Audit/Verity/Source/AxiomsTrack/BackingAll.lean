import ParetoCreditVault.Audit.Verity.Source.BackingAll

/-!
Axiom audit, track `BackingAll` (closure of all nine A-P2 backing obligations B0–B8
and backed `PRICE-1`). Every entry must list only `propext`, `Classical.choice` and
`Quot.sound`.
-/

namespace ParetoCreditVault.Audit.Verity.Source

#print axioms BackingAll.backingWriteOff_proved
#print axioms BackingAll.backingStart_proved
#print axioms BackingAll.backingAll_proved
#print axioms BackingAll.BackedPriceDomain.toG5PriceDomain
#print axioms BackingAll.lifecycle_noUnregisteredNavDropAt_of_backing
#print axioms BackingAll.forced_noUnregisteredNavDropAt_of_backing
#print axioms BackingAll.price1_backed_lifecycle_step
#print axioms BackingAll.price1_backed_lifecycle_episode
#print axioms BackingAll.witness_backingInv
#print axioms BackingAll.witness_backed_domain
#print axioms BackingAll.price1_backed_lifecycle_witness

end ParetoCreditVault.Audit.Verity.Source
