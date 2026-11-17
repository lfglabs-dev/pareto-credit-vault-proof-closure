import ParetoCreditVault.Audit.Verity.Source.G5Price
import ParetoCreditVault.Audit.Verity.Source.G5Apr
import ParetoCreditVault.Audit.Verity.Source.G5Interest

/-!
Axiom audit, track `G5` (PRICE-1 / APR-1 / INTEREST-1 named variants). Every
entry must list only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ParetoCreditVault.Audit.Verity.Source

#print axioms G5Price.price1_fees_episode
#print axioms G5Price.depositDuringEpoch_excluded_CE4
#print axioms G5Price.Witness.price1_fees_joint_witness
#print axioms G5Apr.apr1_trace_under_invfacts_A7
#print axioms G5Apr.apr1_manager_setApr_reverts_while_running
#print axioms G5Apr.apr1_internal_setApr_buffer_witness
#print axioms G5Apr.Witness.apr1_joint_witness
#print axioms G5Interest.startPremises_of_facts
#print axioms G5Interest.stopPremises_of_facts
#print axioms G5Interest.interest1_episode_commitment
#print axioms G5Interest.interest1_episode_cash_settlement
#print axioms G5Interest.interest1_episode_minted_settlement
#print axioms G5Interest.interest1_episode_default_reset
#print axioms G5Interest.interest1_joint_witness
#print axioms Interest1Stop.interest2_override_refuted

end ParetoCreditVault.Audit.Verity.Source

#print axioms ParetoCreditVault.Audit.Verity.Source.G5Price.price1_full_lifecycle_step
#print axioms ParetoCreditVault.Audit.Verity.Source.G5Price.price1_full_lifecycle_episode

#print axioms ParetoCreditVault.Audit.Verity.Source.G5Price.LifecycleWitness.depositAA_nonvacuous
#print axioms ParetoCreditVault.Audit.Verity.Source.G5Price.LifecycleWitness.depositBB_nonvacuous
#print axioms ParetoCreditVault.Audit.Verity.Source.G5Price.LifecycleWitness.startEpoch_nonvacuous
#print axioms ParetoCreditVault.Audit.Verity.Source.G5Price.LifecycleWitness.requestWithdraw_nonvacuous
