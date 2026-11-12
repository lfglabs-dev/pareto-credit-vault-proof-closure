import ParetoCreditVault.Audit.Verity.Source.Price1
import ParetoCreditVault.Audit.Verity.Source.Price1Proof
import ParetoCreditVault.Audit.Verity.Source.Apr1
import ParetoCreditVault.Audit.Verity.Source.Interest1Start
import ParetoCreditVault.Audit.Verity.Source.StepsLinks

/-!
Axiom audit, track `Findings`. One `#print axioms` line per new theorem of this
track (add the imports it needs above). Every entry must list only
`propext`, `Classical.choice` and `Quot.sound`: no `sorryAx`, no
`Lean.ofReduceBool`, no project axiom. Only missions of this track edit
this file; `Source/Axioms.lean` keeps the entries that existed on
2026-09-29 and is not edited by track missions.
-/

namespace ParetoCreditVault.Audit.Verity.Source

-- Existing declarations only. CE-4 and CE-INTEREST-2 have Forge witnesses,
-- not Lean counterexample declarations; these related results do not prove fixes.
#print axioms ParetoCreditVault.Audit.Verity.Source.Price1.management_fee_reduces_priceAA
#print axioms ParetoCreditVault.Audit.Verity.Source.Price1.no_management_fee_keeps_priceAA
#print axioms ParetoCreditVault.Audit.Verity.Source.Price1.price1_exception_restriction_refuted
#print axioms ParetoCreditVault.Audit.Verity.Source.Price1.ce1_within_revised_exceptions
#print axioms ParetoCreditVault.Audit.Verity.Source.Price1Proof.price1_revised_under_assumptions
#print axioms ParetoCreditVault.Audit.Verity.Source.Apr1.setApr_nonCdo_running_reverts
#print axioms ParetoCreditVault.Audit.Verity.Source.Apr1.ce_manager_setApr_reverts_while_running
#print axioms ParetoCreditVault.Audit.Verity.Source.Apr1.internal_setApr_buffer_writes_lastApr_preserves_unscaled
#print axioms ParetoCreditVault.Audit.Verity.Source.Apr1.internal_setApr_buffer_witness
#print axioms ParetoCreditVault.Audit.Verity.Source.Apr1.apr_used_stable_under_A7
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Start.startEpoch_expectedEpochInterest
#print axioms ParetoCreditVault.Audit.Verity.Source.StepsLinks.prepareStop_noApr0

end ParetoCreditVault.Audit.Verity.Source
