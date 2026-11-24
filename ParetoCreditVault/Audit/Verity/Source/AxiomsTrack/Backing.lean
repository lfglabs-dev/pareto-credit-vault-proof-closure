import ParetoCreditVault.Audit.Verity.Source.BackingDefs
import ParetoCreditVault.Audit.Verity.Source.BackingRead
import ParetoCreditVault.Audit.Verity.Source.BackingDeploy
import ParetoCreditVault.Audit.Verity.Source.BackingFinalize
import ParetoCreditVault.Audit.Verity.Source.BackingAccountingArithmetic

/-!
Axiom audit, track `Backing` (CDO backing invariant `BackingInv` and the A-P2
bridge). Every entry must list only `propext`, `Classical.choice` and `Quot.sound`.

One entry per non-private theorem of the five imported modules. The two private
theorems (`BackingDeploy.initialize_owner_field`,
`BackingFinalize.nav_with_zero_gain`) cannot be named from this file; their
axioms are included in the entries of the theorems that use them
(`BackingDeploy.run_owner_field`, `BackingFinalize.accounting_empty_AA`,
`BackingFinalize.accounting_empty_BB`).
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

#print axioms BackingDeploy.scalar_writeSlot
#print axioms BackingDeploy.scalar_writeAddr
#print axioms BackingDeploy.scalar_writeMap2
#print axioms BackingDeploy.scalar_context
#print axioms BackingDeploy.scalar_addr
#print axioms BackingDeploy.scalar_approve
#print axioms BackingDeploy.scalar_strategy_approve
#print axioms BackingDeploy.scalar_constructor
#print axioms BackingDeploy.scalar_switch
#print axioms BackingDeploy.scalar_enter
#print axioms BackingDeploy.scalar_hop
#print axioms BackingDeploy.scalar_viewWord
#print axioms BackingDeploy.scalar_adapter
#print axioms BackingDeploy.scalar_deploy
#print axioms BackingDeploy.scalar_twoAddrAdapter
#print axioms BackingDeploy.scalar_allowance
#print axioms BackingDeploy.scalar_strategy_allowance
#print axioms BackingDeploy.scalar_wordField
#print axioms BackingDeploy.scalar_links
#print axioms BackingDeploy.scalar_transition
#print axioms BackingDeploy.scalar_external
#print axioms BackingDeploy.scalar_initializeStrategy
#print axioms BackingDeploy.scalar_whitelist
#print axioms BackingDeploy.scalar_setAprs
#print axioms BackingDeploy.scalar_initializeCdo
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
