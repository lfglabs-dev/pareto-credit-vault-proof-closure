import ParetoCreditVault.Audit.Verity.Source.StepsLinks
import ParetoCreditVault.Audit.Verity.Source.Steps.Claims
import ParetoCreditVault.Audit.Verity.Source.Steps.Deposit

/-!
Axiom audit, track `Steps`. One `#print axioms` line per new theorem of this
track (add the imports it needs above). Every entry must list only
`propext`, `Classical.choice` and `Quot.sound`: no `sorryAx`, no
`Lean.ofReduceBool`, no project axiom. Only missions of this track edit
this file; `Source/Axioms.lean` keeps the entries that existed on
2026-09-29 and is not edited by track missions.
-/

namespace ParetoCreditVault.Audit.Verity.Source

#print axioms Steps.checkedAdd_value
#print axioms Steps.checkedSub_value
#print axioms Steps.checkedMul_value
#print axioms Steps.checkedDiv_value
#print axioms Steps.receiptRead_inv
#print axioms Steps.receiptWrite_inv
#print axioms Steps._settleApr0_success
#print axioms Steps._settleApr0_frame
#print axioms Steps._settleApr0_addresses
#print axioms Steps.strategyBurn_success
#print axioms Steps.fundedWords_frame
#print axioms Steps.tokenHop_view_base
#print axioms Steps._transferFundedClaim_success
#print axioms Steps._transferFundedClaim_frame
#print axioms Steps._transferFundedClaim_reserve
#print axioms Steps._transferFundedClaim_post
#print axioms Steps.fundedPost_balances
#print axioms Steps._claimFundedWithdrawRequest_success
#print axioms Steps._claimFundedWithdrawRequest_frame
#print axioms Steps._claimFundedWithdrawRequest_balances

#print axioms Steps.finalizeDefaultRecovery_wiring_frame

#print axioms Steps._setScaledApr_frame
#print axioms Steps._checkOnlyOwnerOrManager_frame

#print axioms Steps.hoare_mulI
#print axioms Steps.hoare_divI
#print axioms Steps._skimDonatedAssets_frame
#print axioms Steps._forceUpdateAccounting_frame

#print axioms Steps.finalizeDefault_frame

#print axioms Steps.hoare_result
#print axioms Steps.cdoInv_writeSlot
#print axioms Steps.cdoInv_withCallsRd
#print axioms Steps.finalizeDefault_success

#print axioms Steps.reserveDefaultRecovery_success
#print axioms Steps.reserveDefaultRecovery_frame
#print axioms Steps._defaultPrefundedInstantReserve_success
#print axioms Steps._defaultPrefundedInstantReserve_frame
#print axioms Steps.defaultPendingClaimBasis_success
#print axioms Steps.defaultPendingClaimBasis_frame

#print axioms Steps.cdoWordField_refined
#print axioms Steps._defaultActiveInterestBasis_success
#print axioms Steps._defaultActiveInterestBasis_frame

#print axioms Steps._defaultBBBasis_success
#print axioms Steps._defaultBBBasis_frame




#print axioms Steps.contractIte_success
#print axioms Steps._withdrawClaimAmountsForEpoch_success
#print axioms Steps.request_writeSlot_self
#print axioms Steps.request_writeSlot_overwrite
#print axioms Steps.request_frame_of_eq
#print axioms Steps.request_sub_value
#print axioms Steps.request_mul_value
#print axioms Steps.request_div_value
#print axioms Steps.request_struct_read
#print axioms Steps.request_struct_write
#print axioms Steps.request_add_value
#print axioms Steps.request_getMappingN
#print axioms Steps.request_setMappingN
#print axioms Steps.requestInitialized_readSlot
#print axioms Steps.requestInitialized_readMap
#print axioms Steps.requestInitialized_readMapUint
#print axioms Steps.requestInitialized_readMapChain
#print axioms Steps.requestInitialized_sender
#print axioms Steps.instantRequestState_frame
#print axioms Steps.request_event_readMap
#print axioms Steps.request_calls_readMap
#print axioms Steps.request_event_readMapUint
#print axioms Steps.request_calls_readMapUint
#print axioms Steps.request_event_readMapChain
#print axioms Steps.request_calls_readMapChain
#print axioms Steps.request_map_readMap
#print axioms Steps.request_map_readMapUint
#print axioms Steps.request_map_readMapChain
#print axioms Steps.request_slot_readMap
#print axioms Steps.request_slot_readMapUint
#print axioms Steps.request_event_slot
#print axioms Steps.request_calls_slot
#print axioms Steps.request_event_map
#print axioms Steps.request_calls_map
#print axioms Steps.request_event_uint
#print axioms Steps.request_calls_uint
#print axioms Steps.request_event_chain
#print axioms Steps.request_calls_chain
#print axioms Steps.request_sub_add
#print axioms Steps.request_chain_readMapUint
#print axioms Steps.request_uint_readSlot
#print axioms Steps.request_writeSlot_keep
#print axioms Steps.requestInitialized_success
#print axioms Steps.requestInstantWithdraw_success
#print axioms Steps.requestInstantWithdraw_frame
#print axioms Steps.settleApr0_success
#print axioms Steps.requestWithdrawApr0_success
#print axioms Steps.apr0Settled_event
#print axioms Steps.apr0Settled_calls
#print axioms Steps.apr0Request_event
#print axioms Steps.apr0Request_calls
#print axioms Steps.request_onlyCDO_state
#print axioms Steps.request_hasRequest_state
#print axioms Steps.request_endDate_frame
#print axioms Steps.strategy_requestWithdraw_execution
#print axioms Steps.apr0SettledState_frame
#print axioms Steps.apr0RequestState_frame
#print axioms Steps.requestInitializedState_frame
#print axioms Steps.pareto_refines
#print axioms Steps.request_linkedWord_read
#print axioms Steps.requestInitialized_thisAddress
#print axioms Steps.requestInitialized_readAddrSlot
#print axioms Steps.request_endDate_value
#print axioms Steps.strategy_requestWithdraw_success
#print axioms Steps.strategy_requestWithdraw_frame
#print axioms Steps.strategyMoveState_frame
#print axioms Steps.normalWithdrawState_frame
#print axioms Steps.strategyWithdrawState_frame

#print axioms Steps.ubal_writeSlot
#print axioms Steps.uallow_writeSlot
#print axioms Steps._transferDefaultRecovery_success
#print axioms Steps._transferDefaultRecovery_frame
#print axioms Steps._transferDefaultRecovery_reserve

#print axioms Steps._claimPostDefaultWithdrawRequest_success
#print axioms Steps._claimPostDefaultWithdrawRequest_frame
#print axioms Steps._claimPostDefaultWithdrawRequest_local
#print axioms Steps._claimPostDefaultWithdrawRequest_receipt
#print axioms Steps._claimPostDefaultWithdrawRequest_reserve
#print axioms Steps._claimPostDefaultWithdrawRequest_balances

#print axioms Steps._claimFundedWithdrawRequest_local
#print axioms Steps._claimFundedWithdrawRequest_receipts
#print axioms Steps._claimFundedWithdrawRequest_recovery

#print axioms Steps.fundedClaim_nonvacuous

#print axioms Steps._clearWithdrawClaimForEpoch_success
#print axioms Steps._clearWithdrawClaimForEpoch_frame
#print axioms Steps._clearWithdrawClaimForEpoch_addresses
#print axioms Steps._clearWithdrawClaimForEpoch_epochReceipt
#print axioms Steps._clearWithdrawClaimForEpoch_totalPrincipal

#print axioms Steps.strategyMint_success

#print axioms Steps.defaultedBasis_ne_zero
#print axioms Steps._claimDefaultedWithdrawRequest_success
#print axioms Steps._claimDefaultedWithdrawRequest_local
#print axioms Steps._claimDefaultedWithdrawRequest_frame
#print axioms Steps._claimDefaultedWithdrawRequest_reserve
#print axioms Steps._claimDefaultedWithdrawRequest_pending
#print axioms Steps._claimDefaultedWithdrawRequest_balances

#print axioms Steps._ensureDefaultRecoveryInitialized_success
#print axioms Steps._ensureDefaultRecoveryInitialized_frame

#print axioms Steps.lossBasis_ne_zero
#print axioms Steps.lossPrice_ne_zero
#print axioms Steps._claimLossAdjustedWithdrawRequest_success
#print axioms Steps._claimLossAdjustedWithdrawRequest_local
#print axioms Steps._claimLossAdjustedWithdrawRequest_frame
#print axioms Steps._claimLossAdjustedWithdrawRequest_lastRequest
#print axioms Steps._claimLossAdjustedWithdrawRequest_recovery
#print axioms Steps.lossAdjustedPost_balances
#print axioms Steps._claimLossAdjustedWithdrawRequest_balances

#print axioms Steps._claimDefaultedInstantWithdrawRequest_success
#print axioms Steps._claimDefaultedInstantWithdrawRequest_local
#print axioms Steps._claimDefaultedInstantWithdrawRequest_frame
#print axioms Steps._claimDefaultedInstantWithdrawRequest_epochReceipt
#print axioms Steps._claimDefaultedInstantWithdrawRequest_reserve
#print axioms Steps._claimDefaultedInstantWithdrawRequest_pending
#print axioms Steps._claimDefaultedInstantWithdrawRequest_epochClaims
#print axioms Steps._claimDefaultedInstantWithdrawRequest_balances

#print axioms Steps.cdoWordField_refinedCtx
#print axioms Steps._defaultActiveInterestBasis_refined_success
#print axioms Steps._defaultActiveInterestBasis_refined_frame
#print axioms Steps._defaultBBBasis_refined_success
#print axioms Steps._defaultBBBasis_refined_frame

#print axioms Steps.WiringFrame.trans
#print axioms Steps.fundedPayment_wiring
#print axioms Steps.recoveryPayment_wiring
#print axioms Steps.fundedPost_wiring
#print axioms Steps.defaultedClaimPost_wiring
#print axioms Steps.lossAdjustedClaimPost_wiring
#print axioms Steps.defaultInstantClaimPost_wiring
#print axioms Steps.postDefaultClaimPost_zero
#print axioms Steps._onlyIdleCDO_success
#print axioms Steps.postDefaultClaimPost_zero_branch
#print axioms Steps.claimWithdrawRequest_success
#print axioms Steps.fundedPost_frame
#print axioms Steps.postDefaultClaimPost_frame
#print axioms Steps.defaultedClaimPost_local
#print axioms Steps.defaultedClaimPost_frame
#print axioms Steps.lossAdjustedClaimPost_frame
#print axioms Steps.claimWithdrawRequest_frame
#print axioms Steps.postDefaultClaimPost_balances
#print axioms Steps.defaultedClaimPost_balances
#print axioms Steps.xferMap_zero
#print axioms Steps.claimWithdrawRequest_balances

#print axioms Steps.mapState_wiring
#print axioms Steps.strategyBurn_wiring
#print axioms Steps.claimInstantWithdrawRequest_success
#print axioms Steps.defaultInstantClaimPost_local
#print axioms Steps.defaultInstantClaimPost_frame
#print axioms Steps.defaultInstantClaimPost_balances
#print axioms Steps.instantFundedPost_local
#print axioms Steps.instantFundedPost_wiring
#print axioms Steps.claimInstantWithdrawRequest_frame
#print axioms Steps.claimInstantWithdrawRequest_receipt
#print axioms Steps.instantFundedPost_balances
#print axioms Steps.claimInstantWithdrawRequest_reserve
#print axioms Steps.claimInstantWithdrawRequest_balances

#print axioms Steps.cdo_claimWithdrawRequest_success
#print axioms Steps.cdo_claimInstantWithdrawRequest_success
#print axioms Steps.claimViewRet_wiring
#print axioms Steps.claimWithdrawRequest_wiring_frame
#print axioms Steps.claimInstantWithdrawRequest_wiring_frame
#print axioms Steps.cdo_claimWithdrawRequest_frame
#print axioms Steps.cdo_claimInstantWithdrawRequest_frame
#print axioms Steps.cdo_claimInstantWithdrawRequest_receipt

#print axioms Steps.postDefaultClaimPost_local
#print axioms Steps.claimWithdrawRequest_reserve
#print axioms Steps.claimWithdrawRequest_finalized

end ParetoCreditVault.Audit.Verity.Source

-- M3c recovery finalization and CDO fee projections.
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalRecoveryReserve_eq
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalRecoveryPrice_eq
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalActiveNAV_eq
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalBBNAV_eq
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.recoveryInitialized_wiring
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.activeInterestBasis_journal
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.bbRecoveryBasis_journal
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.pendingClaimBasis_journal
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.prefundedInstantReserve_journal
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.claimJournal_readMap
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.strategyMint_wiring
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.recoveryWriteSlot_this
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.recoveryFinalPost_zero
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefaultRecovery_success
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.recoveryCalculators_congr
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.recoveryFinalPost_accounting
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.recoveryFinalPost_frame
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefaultRecovery_frame
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefaultRecovery_channels
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.recoveryFinalPost_balances
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.recoveryFinalPost_allowances
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefaultRecovery_balances
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._forceUpdateAccounting_fee_frame
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefault_fees

-- M3c direct recovery shares and CDO accounting helpers.
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalRecoveryWords_balance
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefaultRecovery_shares
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.linkedBalance_read
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._erc20BalanceOf_token_value
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._erc20BalanceOf_strategy_value
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._managedContractValue_frame
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._accrueManagementFee_zero
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._virtualPriceAux_readonly

-- M3c forced virtual-price characterization.
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.checkedOption_value
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.checkedSignedSub_value
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.checkedSignedAdd_value
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.checkedSignedMul_value
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.checkedSignedNeg_value
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._tranchePrice_characterization
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._virtualPriceAux_forced_success

-- M3c zero-rate CDO accounting composition.
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._erc20BalanceOf_frame
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._getContractValue_value
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._getContractValue_frame
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._pause_fee_frame
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._emergencyShutdown_fee_frame
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._updateAccounting_zeroFees
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._forceUpdateAccounting_zeroFees
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefault_unclaimedFees
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._accrueManagementFee_zero_state

-- M3c accounting clock preservation.
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.setAprsWithBuffer_clock
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._setScaledApr_clock
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._forceUpdateAccounting_clock
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefault_harvest
