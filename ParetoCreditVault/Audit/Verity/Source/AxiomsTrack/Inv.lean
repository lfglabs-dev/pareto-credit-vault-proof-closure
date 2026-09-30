import ParetoCreditVault.Audit.Verity.Source.Invariant

/-!
Axiom audit, track `Inv`. One `#print axioms` line per new theorem of this
track (add the imports it needs above). Every entry must list only
`propext`, `Classical.choice` and `Quot.sound`: no `sorryAx`, no
`Lean.ofReduceBool`, no project axiom. Only missions of this track edit
this file; `Source/Axioms.lean` keeps the entries that existed on
2026-09-29 and is not edited by track missions.
-/

namespace ParetoCreditVault.Audit.Verity.Source


#print axioms Invariant.deployment_cdoWired
#print axioms Invariant.deployment_cdoFrm
#print axioms Invariant.checkpoint_realSupply
#print axioms Invariant.priceConjuncts_priceBounds

#print axioms Invariant.CE4.before_wired
#print axioms Invariant.CE4.before_deployment
#print axioms Invariant.CE4.before_checkpoint
#print axioms Invariant.CE4.succeeds_true
#print axioms Invariant.CE4.summary_breaks_checkpoint
#print axioms Invariant.CE4.summary_nonempty_and_inequality_violation
#print axioms Invariant.depositDuringEpoch_can_break_AP1

#print axioms Invariant.depositAA_preserves_fee
#print axioms Invariant.depositBB_preserves_fee
#print axioms Invariant.epochDepositAA_preserves_fee
#print axioms Invariant.epochDepositBB_preserves_fee
#print axioms Invariant.cdo_requestWithdraw_preserves_fee
#print axioms Invariant.depositDuringEpoch_preserves_fee


#print axioms Invariant.deployment_of_keep
#print axioms Invariant.ddState_keep
#print axioms Invariant.depositDuringEpoch_preserves_deployment

#print axioms Invariant.requestInstantWithdraw_parked_word
#print axioms Invariant.requestInstantWithdraw_parked_addr
#print axioms Invariant.strategy_requestWithdraw_parked_word
#print axioms Invariant.strategy_requestWithdraw_parked_addr

#print axioms Invariant.EmptyAA.before_wired
#print axioms Invariant.EmptyAA.before_checkpoint
#print axioms Invariant.EmptyAA.succeeds_true
#print axioms Invariant.EmptyAA.summary_empty
#print axioms Invariant.requestWithdraw_can_empty_AA

#print axioms Invariant.depositCore_keep
#print axioms Invariant.depositState_keep
#print axioms Invariant.epochDepositState_keep
#print axioms Invariant.depositAA_preserves_deployment
#print axioms Invariant.depositBB_preserves_deployment
#print axioms Invariant.epochDepositAA_preserves_deployment
#print axioms Invariant.epochDepositBB_preserves_deployment

#print axioms Invariant.withdrawOpsState_this_sender
#print axioms Invariant.reqInstantState_this_sender
#print axioms Invariant.reqNormalState_this_sender
#print axioms Invariant.requestWithdrawState_this_sender
#print axioms Invariant.addrKey_request_frame
#print axioms Invariant.cdo_requestWithdraw_preserves_deployment

#print axioms Invariant.ReserveCE.before_wired
#print axioms Invariant.ReserveCE.before_deployment
#print axioms Invariant.ReserveCE.before_prices
#print axioms Invariant.ReserveCE.before_reserve
#print axioms Invariant.ReserveCE.before_pending_zero
#print axioms Invariant.ReserveCE.before_receipts_zero
#print axioms Invariant.ReserveCE.succeeds_true
#print axioms Invariant.ReserveCE.summary_breaks_reserve
#print axioms Invariant.depositDuringEpoch_can_break_reserveBound

#print axioms Invariant.checkpoint_realSupply_BB
#print axioms Invariant.receiptAccounting_of_zero
#print axioms Invariant.CE4.before_receipts_zero
#print axioms Invariant.CE4.before_inv
#print axioms Invariant.ReserveCE.before_inv

#print axioms Invariant.inv_withoutCheckpoint
#print axioms Invariant.depositDuringEpoch_can_break_InvWithoutCheckpoint
#print axioms Invariant.depositDuringEpoch_can_break_Inv

#print axioms Invariant.receiptAccounting_of_frame
#print axioms Invariant.receiptKey_deposit_frame
#print axioms Invariant.depositAA_preserves_receipts
#print axioms Invariant.depositBB_preserves_receipts
#print axioms Invariant.epochDepositAA_preserves_receipts
#print axioms Invariant.epochDepositBB_preserves_receipts
#print axioms Invariant.depositDuringEpoch_preserves_receipts

#print axioms Invariant.FundingCE.succeeds_true
#print axioms Invariant.FundingCE.succeeds
#print axioms Invariant.FundingCE.pending
#print axioms Invariant.FundingCE.receipt
#print axioms Invariant.FundingCE.only_receipt
#print axioms Invariant.FundingCE.no_whole_unfunded_predicate

#print axioms Invariant.TokenOverflowCE.before_wired
#print axioms Invariant.TokenOverflowCE.before_receipts_zero
#print axioms Invariant.TokenOverflowCE.before_inv
#print axioms Invariant.TokenOverflowCE.all_deposits_succeed
#print axioms Invariant.TokenOverflowCE.all_summaries_break_reserve
#print axioms Invariant.depositAA_can_break_Inv
#print axioms Invariant.depositBB_can_break_Inv
#print axioms Invariant.epochDepositAA_can_break_Inv
#print axioms Invariant.epochDepositBB_can_break_Inv

#print axioms Invariant.inv_cdoWired
#print axioms Invariant.inv_cdoFrm
#print axioms Invariant.inv_priceBounds

#print axioms Invariant.receiptAccounting_of_storage
#print axioms Invariant.RequestResetCE.address_index
#print axioms Invariant.RequestResetCE.before_receipts
#print axioms Invariant.RequestResetCE.before_wired
#print axioms Invariant.RequestResetCE.before_inv
#print axioms Invariant.RequestResetCE.all_succeed
#print axioms Invariant.RequestResetCE.all_totals_zero
#print axioms Invariant.RequestResetCE.all_principals_200
#print axioms Invariant.RequestResetCE.total_ge_user
#print axioms Invariant.RequestResetCE.ledger_impossible
#print axioms Invariant.RequestResetCE.all_summaries_break_ledger
#print axioms Invariant.strategy_requestInstantWithdraw_can_break_Inv
#print axioms Invariant.strategy_requestWithdraw_can_break_Inv
#print axioms Invariant.cdo_requestWithdraw_can_break_Inv


#print axioms Invariant.cdo_requestWithdraw_can_break_recoveryEpochConsistency

#print axioms Invariant.tokenConsistency_balance_le_supply
#print axioms Invariant.CE4.before_not_tokenConsistency

#print axioms Invariant.TokenOverflowCE.before_not_tokenConsistency

#print axioms Invariant.tokenConsistency_of_single_balance
#print axioms Invariant.CE4Deployed.address_cdo_index
#print axioms Invariant.CE4Deployed.underlying_consistent
#print axioms Invariant.CE4Deployed.strategy_consistent
#print axioms Invariant.CE4Deployed.before_wired
#print axioms Invariant.CE4Deployed.before_deployment
#print axioms Invariant.CE4Deployed.before_checkpoint
#print axioms Invariant.CE4Deployed.before_recoveryEpochConsistency
#print axioms Invariant.CE4Deployed.deployment_allowances
#print axioms Invariant.CE4Deployed.succeeds_true
#print axioms Invariant.CE4Deployed.summary_violation
#print axioms Invariant.CE4Deployed.before_receipts_zero
#print axioms Invariant.CE4Deployed.before_inv
#print axioms Invariant.depositDuringEpoch_can_break_AP1_with_consistent_tokens

#print axioms Invariant.noOrphanReceipts_of_zero
#print axioms Invariant.CE4Deployed.before_deployState
#print axioms Invariant.TokenOverflowCE.before_not_deployState
#print axioms Invariant.ReserveCE.before_not_deployState
#print axioms Invariant.RequestResetCE.before_not_deployState
#print axioms Invariant.RecoveryCloseCE.succeeds_true
#print axioms Invariant.RecoveryCloseCE.succeeds
#print axioms Invariant.RecoveryCloseCE.before_recovery
#print axioms Invariant.RecoveryCloseCE.after_initialized_closed
#print axioms Invariant.RecoveryCloseCE.after_not_recovery
#print axioms Invariant.RecoveryCloseCE.parked_words
#print axioms Invariant.RecoveryCloseCE.before_deployment
#print axioms Invariant.RecoveryCloseCE.underlying_consistent
#print axioms Invariant.RecoveryCloseCE.strategy_consistent
#print axioms Invariant.RecoveryCloseCE.before_receipts_zero
#print axioms Invariant.RecoveryCloseCE.before_deployState
#print axioms Invariant.RecoveryCloseCE.before_inv
#print axioms Invariant.finalizeDefault_can_break_DeployState

#print axioms Invariant.depositDuringEpoch_can_break_AP1_under_DeployState
#print axioms Invariant.deployState_not_inductive

end ParetoCreditVault.Audit.Verity.Source
