import ParetoCreditVault.Audit.Verity.Source.BackingShardStopProof

/-!
Axiom audit, track `BackingStop` (Gen-2 start/stop shards). Every entry
must list only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ParetoCreditVault.Audit.Verity.Source

#print axioms BackingShardStart.aliasStart_not_wiring
#print axioms BackingShardStart.aliasStart_refines
#print axioms BackingShardStart.aliasStart_backing
#print axioms BackingShardStart.aliasStart_overBacked
#print axioms BackingShardStart.aliasStart_tranches_eq
#print axioms BackingShardStart.backingStart_of_ne
#print axioms BackingShardStop.aliasRunning_not_wiring
#print axioms BackingShardStop.aliasRunning_refines
#print axioms BackingShardStop.aliasRunning_backing
#print axioms BackingShardStop.aliasRunning_tranches_eq
#print axioms BackingShardStop.stop_overBacked
#print axioms BackingShardStop.stopWithDuration_overBacked
#print axioms BackingShardStop.backingStop_of_ne
#print axioms BackingShardStopProof.backingInv_of_frame
#print axioms BackingShardStopProof.backingStart_proved_of'
#print axioms BackingShardStopProof.backingStart_ne_of
#print axioms BackingShardStopProof.backingStart_proved_of

end ParetoCreditVault.Audit.Verity.Source
