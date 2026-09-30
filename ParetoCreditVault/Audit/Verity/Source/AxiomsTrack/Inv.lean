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
#print axioms Invariant.CE4Deployed.before_recoveryInitialized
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
#print axioms Invariant.TerminalStateWitness.succeeds_true
#print axioms Invariant.TerminalStateWitness.succeeds
#print axioms Invariant.TerminalStateWitness.before_recovery
#print axioms Invariant.TerminalStateWitness.after_initialized_closed
#print axioms Invariant.TerminalStateWitness.after_recoveryInitialized
#print axioms Invariant.TerminalStateWitness.parked_words
#print axioms Invariant.TerminalStateWitness.before_deployment
#print axioms Invariant.TerminalStateWitness.underlying_consistent
#print axioms Invariant.TerminalStateWitness.strategy_consistent
#print axioms Invariant.TerminalStateWitness.before_receipts_zero
#print axioms Invariant.TerminalStateWitness.before_deployState
#print axioms Invariant.TerminalStateWitness.before_inv

#print axioms Invariant.depositDuringEpoch_can_break_AP1_under_DeployState

#print axioms Invariant.openAPR0Accounting_of_zero
#print axioms Invariant.CE4Deployed.before_inv'
#print axioms Invariant.CE4Deployed.before_InvD
#print axioms Invariant.invD_nonvacuous

#print axioms Invariant.recoveryInitialized_of_keep
#print axioms Invariant.recoveryKey_deposit_frame
#print axioms Invariant.depositAA_preserves_recoveryInitialized
#print axioms Invariant.depositBB_preserves_recoveryInitialized
#print axioms Invariant.epochDepositAA_preserves_recoveryInitialized
#print axioms Invariant.epochDepositBB_preserves_recoveryInitialized
#print axioms Invariant.depositDuringEpoch_preserves_recoveryInitialized
#print axioms Invariant.requestInitializedState_eq_self
#print axioms Invariant.tokenConsistency_of_two_balances
#print axioms Invariant.LegacyReset.succeeds_true
#print axioms Invariant.LegacyReset.succeeds
#print axioms Invariant.LegacyReset.reset_observations
#print axioms Invariant.LegacyReset.before_deployment
#print axioms Invariant.LegacyReset.before_allowances
#print axioms Invariant.LegacyReset.underlying_words
#print axioms Invariant.LegacyReset.underlying_consistent
#print axioms Invariant.LegacyReset.strategy_consistent
#print axioms Invariant.LegacyReset.before_no_orphans
#print axioms Invariant.LegacyReset.before_not_deployState
#print axioms Invariant.LegacyReset.excluded_only_by_flag
#print axioms Invariant.requestInitializedState_flag
#print axioms Invariant.instantRequestState_flag
#print axioms Invariant.apr0SettledState_flag_eq
#print axioms Invariant.apr0RequestState_flag_eq
#print axioms Invariant.normalWithdrawState_flag_eq
#print axioms Invariant.strategyWithdrawState_flag
#print axioms Invariant.requestInstantWithdraw_preserves_initialized
#print axioms Invariant.strategy_requestWithdraw_preserves_initialized
#print axioms Invariant.requestHop_initialized
#print axioms Invariant.withdrawOps_initialized
#print axioms Invariant.requestWithdrawState_initialized
#print axioms Invariant.cdo_requestWithdraw_preserves_recoveryInitialized
#print axioms Invariant.LegacyReset.before_open_principal
#print axioms Invariant.LegacyReset.before_apr0
#print axioms Invariant.LegacyReset.before_inv'
#print axioms Invariant.claimWithdrawRequest_preserves_initialized
#print axioms Invariant.claimInstantWithdrawRequest_preserves_initialized
#print axioms Invariant.recoveryInitializedWords_flag
#print axioms Invariant.recoveryFinalPost_initialized
#print axioms Invariant.finalizeDefaultRecovery_preserves_initialized
#print axioms Invariant.balanceSum_update_delta
#print axioms Invariant.balanceSum_move

#print axioms Invariant.forcedAccountingState_flag_word
#print axioms Invariant.defaultAprState_flag_word
#print axioms Invariant.cdoFinalizePost_initialized
#print axioms Invariant.finalizeDefault_preserves_recoveryInitialized

end ParetoCreditVault.Audit.Verity.Source

#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.safeAdd_lt
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_mint_checked
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.address_of_index
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.address_eq_index
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.active_balance_le_supply
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyMint_balances
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_mint_preserves_activeTokenConsistency
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.xferMap_balanceSum
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.erc20_transfer_preserves_activeTokenConsistency
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.erc20_transferFrom_preserves_activeTokenConsistency
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.erc20_transferFrom_preserves_extreme_allowance
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_burn_preserves_activeTokenConsistency
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.tokenConsistency_enterHop
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.tokenConsistency_exitHop
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.hopCall_preserves_tokenConsistency
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.tokenHop_xfer_preserves_tokenConsistency
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.safeTransfer_preserves_tokenConsistency
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.safeTransferFrom_preserves_tokenConsistency
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.tokenHop_preserves_activeTokenConsistency
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.extreme_allowance_after_spend
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.safeTransfer_preserves_allowance
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.safeTransferFrom_preserves_extreme_allowance
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.activeTokenConsistency_of_storage
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.activeStrategyTokenFrm_writeSlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.activeStrategyTokenFrm_mapState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.activeStrategyTokenFrm_writeMapChain
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.activeStrategyTokenFrm_writeMapUint
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.activeStrategyTokenFrm_withCallsRd
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.activeStrategyTokenFrm_mint
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.activeStrategyTokenFrm_burn
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_requestInstantWithdraw_preserves_activeTokenConsistency
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_requestWithdraw_preserves_activeTokenConsistency
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_requestInstantWithdraw_protected
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_requestWithdraw_protected
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyRequestFrame_ownWorld
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyRequestFrame_addrKeep
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.deployState_of_strategyRequest_exit
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_requestInstantWithdraw_preserves_DeployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_requestWithdraw_preserves_DeployState

#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.ReceiptAlias.second_succeeds
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.ReceiptAlias.observations
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.ReceiptAlias.after_no_orphans_fails
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.ReceiptAlias.before_deployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.ReceiptAlias.before_no_orphans
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.ReceiptAlias.before_open_principal
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.ReceiptAlias.before_instant_epochs
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.ReceiptAlias.before_inv'
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.ReceiptAlias.before_InvD
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.ReceiptAlias.succeeds
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.ReceiptAlias.actual_success
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.ReceiptAlias.after_deployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.ReceiptAlias.after_not_InvD
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_requestInstantWithdraw_can_break_InvD

#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.tokenHop_addrKeep
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.deployState_of_underlyingHop
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdo_safeTransfer_preserves_DeployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdo_safeTransferFrom_preserves_DeployState

#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.deployState_of_parkedKeep
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_of
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_writeSlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_mapState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_withCallsRd
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_withEvent
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_safeTransfer
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_safeTransferFrom
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_transferUnderlyingsFrom
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_transferUnderlyings
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_viewRet
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_mulI
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_divI
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_accrueManagementFee
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_getContractValue
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_virtualPriceAux
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_updateAccounting
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_forceUpdateAccounting

#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_of
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_of_storage
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_withCallsRd
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_withEvent
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_viewRet
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.tokenHop_keyAgree
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_of_tokenHop
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_safeTransfer
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_safeTransferFrom
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrame_of_protected
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_of_ownFrame
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_of_tokenEffect
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_mint
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_burn
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_ensureInitialized
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_writeSlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_mapState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_writeMapChain
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_writeMapUint
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.enterHop_contractSlot_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.enterHop_scoped_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.exitHop_contractSlot_other_word
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.exitHop_scoped_other_word
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.tokenConsistency_enterHop_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenState_enter
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyToken_exit_callerSlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.deployState_of_strategyToken_exit
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_safeTransferFrom_read
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_safeTransfer_read
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_deposit
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_mintStrategyTokens
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_burnStrategyTokens
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_deposit_preserves_DeployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.mintStrategyTokens_preserves_DeployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.burnStrategyTokens_preserves_DeployState

#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_transferFundedClaim
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_transferDefaultRecovery
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_settleApr0
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_withdrawClaimAmountsForEpoch
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_clearWithdrawClaimForEpoch
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_claimPostDefaultWithdrawRequest
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_claimDefaultedWithdrawRequest
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_claimLossAdjustedWithdrawRequest
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_claimFundedWithdrawRequest
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_claimDefaultedInstantWithdrawRequest
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_claimWithdrawRequest
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_claimInstantWithdrawRequest
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_collectInstantWithdrawFunds
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_claimWithdrawRequest_preserves_DeployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_claimInstantWithdrawRequest_preserves_DeployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_collectInstantWithdrawFunds_preserves_DeployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_strategyHop
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_claimWithdrawRequest
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdo_claimWithdrawRequest_preserves_DeployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdoDeployFrm_claimInstantWithdrawRequest
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.cdo_claimInstantWithdrawRequest_preserves_DeployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_safeTransfer_read_token
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_defaultPrefundedInstantReserve
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_defaultActiveInterestBasis
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_defaultBBBasis
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_defaultPendingClaimBasis
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_finalizeDefaultRecovery
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_reserveDefaultRecovery
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_prepareStopEpochWithApr0
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_sendInterestAndDeposits
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_setApr
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_setAprs
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_setAprsWithBuffer
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_finalizeDefaultRecovery_preserves_DeployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_reserveDefaultRecovery_preserves_DeployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_prepareStopEpochWithApr0_preserves_DeployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_sendInterestAndDeposits_preserves_DeployState
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_lossRecoveryFinishCps
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_lossRecoveryCalcScaledCps
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_lossRecoveryCalcCps
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_lossInitializedGuard
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_lossCollectPartialCps
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_lossCollectRestCps
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_lossCollectBasisCps
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_lossCollectTransfer
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategyTokenFrm_collectWithdrawFunds
#print axioms ParetoCreditVault.Audit.Verity.Source.Invariant.strategy_collectWithdrawFunds_preserves_DeployState
