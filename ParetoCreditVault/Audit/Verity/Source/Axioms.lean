import ParetoCreditVault.Audit.Verity.Source.Gate1Parity
import ParetoCreditVault.Audit.Verity.Source.Gate1ParityCdo
import ParetoCreditVault.Audit.Verity.Source.Gate1ParityEpoch
import ParetoCreditVault.Audit.Verity.Source.Gate1ParityEpoch16
import ParetoCreditVault.Audit.Verity.Source.MutationWitness

/-!
Axiom audit of the Gate-1 parity lemmas re-proved on the generated model and
of the mutation witness. The build log of this module is the axiom summary
pasted in the closure PR: every entry must list only `propext`,
`Classical.choice` and `Quot.sound` (no `sorryAx`, no `Lean.ofReduceBool`,
no project axioms).
-/

namespace ParetoCreditVault.Audit.Verity.Source

#print axioms Gate1Parity.live_getApr_reads_lastApr
#print axioms Gate1ParityCdo.live_cdo__getStrategyApr_is_external_getApr
#print axioms Gate1Parity.setApr_rejected_caller
#print axioms Gate1Parity.setApr_rejected_caller_rolls_back
#print axioms Gate1Parity.setApr_above_cap
#print axioms Gate1Parity.setApr_above_cap_rolls_back
#print axioms Gate1Parity.setAprs_auth_failure_rolls_back_unscaled
#print axioms Gate1Parity.setAprsWithBuffer_zero_duration_uses_unscaled
#print axioms Gate1Parity.setMaxApr_rejected_caller_rolls_back
#print axioms Gate1Parity.late_transfer_failure_rolls_back_world
#print axioms Gate1Parity.finalizeDefaultRecovery_late_transfer_rolls_back
#print axioms Gate1Parity.claimWithdrawRequest_failure_rolls_back
#print axioms Gate1ParityEpoch.finalizeDefault_failure_rolls_back
#print axioms Gate1ParityEpoch.caught_self_call_starts_at_pre_call_snapshot
#print axioms Gate1ParityEpoch.sendFunds_success_body_failure_is_not_caught
#print axioms Gate1ParityEpoch.trySendFundsToBorrower_failed_call_keeps_outer_snapshot_as_catch_start
#print axioms MutationWitness.virtualPriceAux_floor_witness

end ParetoCreditVault.Audit.Verity.Source
