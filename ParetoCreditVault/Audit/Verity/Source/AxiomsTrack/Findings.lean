import ParetoCreditVault.Audit.Verity.Source.Price1
import ParetoCreditVault.Audit.Verity.Source.Price1Proof
import ParetoCreditVault.Audit.Verity.Source.Apr1
import ParetoCreditVault.Audit.Verity.Source.Interest1Start
import ParetoCreditVault.Audit.Verity.Source.StepsLinks

-- Existing declarations only. CE-4 and CE-INTEREST-2 have Forge witnesses,
-- not Lean counterexample declarations; these related results do not prove fixes.
#print axioms ParetoCreditVault.Audit.Verity.Source.Price1.management_fee_reduces_priceAA
#print axioms ParetoCreditVault.Audit.Verity.Source.Price1.price1_exception_restriction_refuted
#print axioms ParetoCreditVault.Audit.Verity.Source.Price1.ce1_within_revised_exceptions
#print axioms ParetoCreditVault.Audit.Verity.Source.Price1Proof.price1_revised_under_assumptions
#print axioms ParetoCreditVault.Audit.Verity.Source.Apr1.manager_can_move_apr_while_epoch_runs
#print axioms ParetoCreditVault.Audit.Verity.Source.Apr1.ce_manager_setApr_moves_apr
#print axioms ParetoCreditVault.Audit.Verity.Source.Apr1.apr1_stability_refuted
#print axioms ParetoCreditVault.Audit.Verity.Source.Apr1.apr_used_stable_under_A7
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Start.startEpoch_expectedEpochInterest
#print axioms ParetoCreditVault.Audit.Verity.Source.StepsLinks.prepareStop_noApr0
