import ParetoCreditVault.Audit.Verity.Source.StepsLinks
import ParetoCreditVault.Audit.Verity.Source.Steps.Deposit
import ParetoCreditVault.Audit.Verity.Source.Steps.StopEpoch
import ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
import ParetoCreditVault.Audit.Verity.Source.Steps.StopChannels
import ParetoCreditVault.Audit.Verity.Source.Steps.StopFrame

/-!
Axiom audit, track `Steps`. One `#print axioms` line per new theorem of this
track (add the imports it needs above). Every entry must list only
`propext`, `Classical.choice` and `Quot.sound`: no `sorryAx`, no
`Lean.ofReduceBool`, no project axiom. Only missions of this track edit
this file; `Source/Axioms.lean` keeps the entries that existed on
2026-09-29 and is not edited by track missions.
-/

namespace ParetoCreditVault.Audit.Verity.Source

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
#print axioms Steps.stopEpoch_resolveInterest_success
#print axioms Steps.stopEpoch_resolveInterest_frame
#print axioms Steps.stopEpoch_setApr_success
#print axioms Steps.stopEpoch_setAprsWithBuffer_success
#print axioms Steps.stopEpoch_setScaledApr_frame
#print axioms Steps.stopEpoch_setScaledApr_success
#print axioms Steps.stopEpoch_calculateManagementFee_success
#print axioms Steps.stopEpoch_calculateManagementFee_frame
#print axioms Steps.stopEpoch_feeReceiverAmount_success
#print axioms Steps.stopEpoch_feeReceiverAmount_frame
#print axioms Steps.stopEpoch_preview_noLoss_success
#print axioms Steps.stopEpoch_preview_noLoss_frame
#print axioms Steps.stopEpoch_prepare_frame
#print axioms Steps.stopEpoch_prepare_noApr0_success
#print axioms Steps.stopEpoch_transferFrom_slot_frame
#print axioms Steps.stopEpoch_onlyCdo_state
#print axioms Steps.stopEpoch_collect_full_success
#print axioms Steps.stopEpoch_fundPending_frame
#print axioms Steps.stopEpoch_fundPending_success
#print axioms Steps.stopEpoch_virtualPrice_frame
#print axioms Steps.stopEpoch_managedValue_frame
#print axioms Steps.stopEpoch_contractValue_frame
#print axioms Steps.stopEpoch_accrue_frame
#print axioms Steps.stopEpoch_accountingShutdown_frame
#print axioms Steps.stopEpoch_updateAccounting_frame


#print axioms StepsLinks.balanceField_read_withLinks
#print axioms StepsLinks.cdoWordField_read_withLinks
#print axioms StepsLinks.prepareStop_noApr0_withLinks

#print axioms Steps.stopEpoch_balance_success

#print axioms Steps.stopEpoch_contractBalance_success

#print axioms Steps.stopEpoch_contractBalance_state

#print axioms Steps.stopEpoch_managedValue_success

#print axioms Steps.stopEpoch_managedValue_state

#print axioms Steps.stopEpoch_accrue_success

#print axioms Steps.stopEpoch_checkNotAllowed_success
#print axioms Steps.stopEpoch_authorize_state

#print axioms Steps.stopEpoch_mode_success
#print axioms Steps.stopEpoch_entry_success

#print axioms Steps.stopEpoch_pendingInstant_success

#print axioms Steps.stopEpoch_overrideGuard_success

#print axioms Steps.stopEpoch_closeGuard_success

#print axioms Steps.stopEpoch_setEpochParams_success
#print axioms Steps.stopEpoch_setEpochParams_frame

#print axioms Steps.stopEpoch_duration_success
#print axioms Steps.stopEpoch_duration_frame

#print axioms Steps.stopEpoch_duration_post

#print axioms Steps.stopEpoch_settleApr0_frame
#print axioms Steps.stopEpoch_settleApr0_noPrincipal_success
#print axioms Steps.stopEpoch_settleApr0_notMature_success

#print axioms Steps.stopEpoch_settleApr0_zeroRate_success

#print axioms Steps.stopEpoch_settleApr0_withRate_success

#print axioms Steps.stopEpoch_settleApr0_mature_success
#print axioms Steps.stopEpoch_settleApr0_slot_frame

#print axioms Steps.stopEpoch_prepare_principalCleared_success

#print axioms Steps.stopEpoch_prepare_principalCleared_hop


#print axioms Steps.stopEpoch_prepare_slot_frame

#print axioms Steps.stopEpoch_prepare_zeroExpected_success

#print axioms Steps.stopEpoch_prepare_zeroExpected_hop

#print axioms Steps.stopEpoch_prepare_override_conservation

#print axioms Steps.stopEpoch_prepare_interest_conservation

#print axioms Steps.stopEpoch_prepare_rate_success

-- M3b, stop frame family (Steps/StopFrame.lean)
#print axioms Steps.cdoFrm_mono
#print axioms Steps.plainOnly_keyAgree
#print axioms Steps.plain_writeSlot
#print axioms Steps.plain_mapState
#print axioms Steps.plain_withEvent
#print axioms Steps.tranche_mint_plain
#print axioms Steps.stopInv_of_rel
#print axioms Steps.stop_step_of_rel
#print axioms Steps.stop_of_cdo
#print axioms Steps.stop_writeSlot
#print axioms Steps.stop_withEvent
#print axioms Steps.stop_withCallsRd
#print axioms Steps.stop_viewRet
#print axioms Steps.stop_hop_strategy
#print axioms Steps.stop_hop_token
#print axioms Steps.stop_hop_tranche
#print axioms Steps.stop_selfCall
#print axioms Steps.stop_bind_pb0
#print axioms Steps.stop_bind_pb0_skip
#print axioms Steps.stopKeep_le_accounting
#print axioms Steps.stop_checkNotAllowed_frame
#print axioms Steps.stop_authorize_frame
#print axioms Steps.stop_mode_frame
#print axioms Steps.stop_pendingInstant_frame
#print axioms Steps.stop_beforeStop_frame
#print axioms Steps.stop_stratPending_frame
#print axioms Steps.stop_stratUnscaled_frame
#print axioms Steps.stop_stratMaxApr_frame
#print axioms Steps.stop_stratBorrower_frame
#print axioms Steps.stop_borrower_frame
#print axioms Steps.stop_preview_frame
#print axioms Steps.stop_contractTokenBalance_frame
#print axioms Steps.stop_owner_frame
#print axioms Steps.stop_ite_false
#print axioms Steps.stop_calcInterestWithApr_frame
#print axioms Steps.stop_transferUnderlyings_frame
#print axioms Steps.stop_transferUnderlyingsFrom_frame
#print axioms Steps.stop_transferFeeUnderlyings_frame
#print axioms Steps.stop_skim_frame
#print axioms Steps.stop_getFunds_frame
#print axioms Steps.stop_mintShares_frame
#print axioms Steps.stop_tranchePrice_frame
#print axioms Steps.stop_virtualPriceView_frame
#print axioms Steps.stop_virtualBalance_frame
#print axioms Steps.stop_instantBalance_frame
#print axioms Steps.stop_getAARatio_frame
#print axioms Steps.stop_updateSplitRatio_frame
#print axioms Steps.stop_mintSharesAtCurrPrice_frame
#print axioms Steps.stop_accrue_frame
#print axioms Steps.stop_updateAccounting_frame
#print axioms Steps.stop_forceUpdateAccounting_frame
#print axioms Steps.stop_unpause_frame
#print axioms Steps.stop_handleDefault_frame
#print axioms Steps.stop_prepare_frame
#print axioms Steps.stop_collect_frame
#print axioms Steps.stop_mintStrategy_frame
#print axioms Steps.stop_burnStrategy_frame
#print axioms Steps.stop_stratDeposit_frame
#print axioms Steps.stopEpoch_duration_frame_stop

-- M3b, per-channel projections (Steps/StopChannels.lean)
#print axioms Steps.channelSlots_kept
#print axioms Steps.updateAccounting_channels_frame
#print axioms Steps.updateAccounting_wiring_frame
#print axioms Steps.accrue_channels_frame
#print axioms Steps.forceUpdateAccounting_lossBounds_frame

-- M3b, non-vacuity witness (Steps/StopWitness.lean)
#print axioms Steps.StopWitness.stopState_running
#print axioms Steps.StopWitness.stopState_ended
#print axioms Steps.StopWitness.stopState_pb0
#print axioms Steps.StopWitness.stopState_stratWired
#print axioms Steps.StopWitness.stopState_cdoInv
#print axioms Steps.StopWitness.stopState_auth
#print axioms Steps.StopWitness.stopState_pendingInstant
#print axioms Steps.StopWitness.stopState_prepare
#print axioms Steps.StopWitness.stopState_accounting
#print axioms Steps.StopWitness.stopState_mode
#print axioms Steps.StopWitness.stopState_beforeStop
#print axioms Steps.StopWitness.stopState_skim
#print axioms Steps.StopWitness.stopState_resolve
#print axioms Steps.StopWitness.stopState_pendingWithdraws
#print axioms Steps.StopWitness.stopState_accrue
#print axioms Steps.StopWitness.stopState_preview
#print axioms Steps.StopWitness.stopState_pull
#print axioms Steps.StopWitness.stopState_collect
#print axioms Steps.StopWitness.stopState_fee
#print axioms Steps.StopWitness.stopState_deposit
#print axioms Steps.StopWitness.stopState_unscaled
#print axioms Steps.StopWitness.stopState_setApr
#print axioms Steps.StopWitness.stopState_unpause
#print axioms Steps.StopWitness.stopState_stopInv

end ParetoCreditVault.Audit.Verity.Source
