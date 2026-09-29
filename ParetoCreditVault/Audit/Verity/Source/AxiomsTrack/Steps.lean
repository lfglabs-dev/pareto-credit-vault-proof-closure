import ParetoCreditVault.Audit.Verity.Source.StepsLinks
import ParetoCreditVault.Audit.Verity.Source.Steps.Deposit
import ParetoCreditVault.Audit.Verity.Source.Steps.StopEpoch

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

end ParetoCreditVault.Audit.Verity.Source
