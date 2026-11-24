import ParetoCreditVault.Audit.Verity.Source.BackingDefs
import ParetoCreditVault.Audit.Verity.Source.BackingRead
import ParetoCreditVault.Audit.Verity.Source.BackingDeploy
import ParetoCreditVault.Audit.Verity.Source.BackingFinalize
import ParetoCreditVault.Audit.Verity.Source.BackingAccountingArithmetic

/-!
Axiom audit, track `Backing` (CDO backing invariant `BackingInv` and the A-P2
bridge). Every entry must list only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ParetoCreditVault.Audit.Verity.Source

#print axioms BackingDefs.BackingInv.navSum_le
#print axioms BackingDefs.BackingInv.navAA_zero
#print axioms BackingDefs.BackingInv.navBB_zero
#print axioms BackingDefs.navBound_of_backing
#print axioms BackingDefs.noUnregisteredNavDrop_of_backing

#print axioms BackingRead.accrue_read_sum
#print axioms BackingRead.accrue_read_sum_of_wiring
#print axioms BackingRead.lifecycle_accrue_read_sum

#print axioms BackingDeploy.run_scalars
#print axioms BackingDeploy.run_scalar_zeros
#print axioms BackingDeploy.run_feeReceiver_zero
#print axioms BackingDeploy.run_owner_field
#print axioms BackingDeploy.run_backingInv

#print axioms BackingFinalize.bbNAV_of_savedBB_zero
#print axioms BackingFinalize.bbNAV_of_savedAA_zero
#print axioms BackingFinalize.accounting_empty_AA
#print axioms BackingFinalize.accounting_empty_BB
#print axioms BackingFinalize.finalize_seed_backing
#print axioms BackingFinalize.finalize_frame_fields

#print axioms BackingAccountingArithmetic.managedBasis_floor
#print axioms BackingAccountingArithmetic.accrued_at_seed
#print axioms BackingAccountingArithmetic.fee_split
#print axioms BackingAccountingArithmetic.zero_supply
#print axioms BackingAccountingArithmetic.zero_saved
#print axioms BackingAccountingArithmetic.recombine
#print axioms BackingAccountingArithmetic.forced_seed_delta
#print axioms BackingAccountingArithmetic.seed_recombination
#print axioms BackingAccountingArithmetic.steps_performance_floor
#print axioms BackingAccountingArithmetic.empty_seed
#print axioms BackingAccountingArithmetic.split_word_residue
#print axioms BackingAccountingArithmetic.scaled_sum_no_wrap

end ParetoCreditVault.Audit.Verity.Source
