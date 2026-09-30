import ParetoCreditVault.Audit.Verity.Source.Interest1Stop

/-!
Axiom audit, track `Interest`. One `#print axioms` line per new theorem of this
track (add the imports it needs above). Every entry must list only
`propext`, `Classical.choice` and `Quot.sound`: no `sorryAx`, no
`Lean.ofReduceBool`, no project axiom. Only missions of this track edit
this file; `Source/Axioms.lean` keeps the entries that existed on
2026-09-29 and is not edited by track missions.
-/

namespace ParetoCreditVault.Audit.Verity.Source

end ParetoCreditVault.Audit.Verity.Source

#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.underlyingTo_this
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.transferFee_this
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.cashSettlement_this
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.cashTail_lastInterest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.stopEpoch_cash_interest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.mintFunding_this
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.mintTail_lastInterest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.stopEpoch_minted_interest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.stopEpoch_override_interest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.interest2Check_true
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.interest2_override_refuted
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.closeGross_excludes_principal
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.writeOffDeposit_interest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.stopEpoch_apr0_cash_interest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.stopEpoch_apr0_minted_interest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.closeFlags_lastInterest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.closeFinish_lastInterest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.closeTail_lastInterest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.stopEpoch_close_interest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.force_lastInterest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.lossFinal_lastInterest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.finish_this
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.cashAccounting_this
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.lossCashFunding_this
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.lossMintFunding_this
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.lossCashTail_lastInterest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.lossMintTail_lastInterest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.stopEpoch_loss_cash_interest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.stopEpoch_loss_minted_interest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.received_expectedInterest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.writeoff_step
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.interestStep_sound
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.interestTrace_sound
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.start_trace_correctEpochInterest
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.start_trace_cash_settlement
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.start_trace_minted_settlement
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.cash_fee_split
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.minted_fee_split
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.closeFlags_sentinel
#print axioms ParetoCreditVault.Audit.Verity.Source.Interest1Stop.stopEpoch_close_sentinel
