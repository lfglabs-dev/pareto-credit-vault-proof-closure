import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossFinalValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossEndValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossBeforeValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossScopeValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseFinalValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseStrategyValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseEndValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintFinalValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintEndValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintScopeValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintScalarValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCashFinalValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCashStrategyValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopRateCarry
import ParetoCreditVault.Audit.Verity.Source.Steps.StopScopeCarry
import ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness
import ParetoCreditVault.Audit.Verity.Source.Steps.StopStrategySlots
import ParetoCreditVault.Audit.Verity.Source.Steps.StopModeStages
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCashEndValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness
import ParetoCreditVault.Audit.Verity.Source.Steps.StopFinalSlots
import ParetoCreditVault.Audit.Verity.Source.Steps.StopSummaryWitness
import ParetoCreditVault.Audit.Verity.Source.Steps.StopFinishValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Values
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossPrices
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossNormal
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossPulled
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossTail
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossSettlement
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossFunding
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossCollect
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossFundingValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossPull
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossRecovery
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossPrefix
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossEntry
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossAccrual
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossFinish
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossForce
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossBurn
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossPreview
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossBasis
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Mint
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0MintPrefix
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Cash
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Prefix
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Entry
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Hop
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Ready
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Read
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Allocate
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Commit
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Segments
import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideMint
import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideMintPrefix
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintCap
import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideCash
import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideEntry
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseNormal
import ParetoCreditVault.Audit.Verity.Source.Steps.StopClosePull
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseEntry
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseSettlement
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseFunding
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseFinish
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintNormal
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintPrefix
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintCompose
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintAccounting
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintFees
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintFinish
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintFunding
import ParetoCreditVault.Audit.Verity.Source.Steps.StopWitnessStages
import ParetoCreditVault.Audit.Verity.Source.Steps.StopNormal
import ParetoCreditVault.Audit.Verity.Source.Steps.StopEntry
import ParetoCreditVault.Audit.Verity.Source.Steps.StopPrepare
import ParetoCreditVault.Audit.Verity.Source.Steps.StopAccrual
import ParetoCreditVault.Audit.Verity.Source.Steps.StopPull
import ParetoCreditVault.Audit.Verity.Source.Steps.StopTail
import ParetoCreditVault.Audit.Verity.Source.Steps.StopFinish
import ParetoCreditVault.Audit.Verity.Source.Steps.StopValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCompose
import ParetoCreditVault.Audit.Verity.Source.Steps.ManagementFee
import ParetoCreditVault.Audit.Verity.Source.Steps.AccountingArithmetic
import ParetoCreditVault.Audit.Verity.Source.StepsLinks
import ParetoCreditVault.Audit.Verity.Source.Steps.Claims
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

#print axioms Steps.totalSupply_slot
#print axioms Steps.trancheSupply_inv
#print axioms Steps.supplyAt_withCallsRd
#print axioms Steps.supplyAt_frame
#print axioms Steps.tranchePrice_inv
#print axioms Steps.tranchePrice_value
#print axioms Steps.accounting_addI_value
#print axioms Steps.accounting_subI_value
#print axioms Steps.accounting_mulI_value
#print axioms Steps.accounting_divI_value
#print axioms Steps.accounting_negI_value
#print axioms Steps.accounting_linkedBalance_read
#print axioms Steps.accounting_strategyBalance_value
#print axioms Steps.accounting_tokenBalance_value
#print axioms Steps.calculateManagementFee_value
#print axioms Steps.managedContractValue_value
#print axioms Steps.accrueManagementFee_value
#print axioms Steps.accrueManagementFee_unclaimedFees
#print axioms Steps.accrueManagementFee_latestHarvestBlock
#print axioms Steps.accrueManagementFee_frame

-- M3a part 2 (CDO deposits, requestWithdraw, projections, witnesses)
#print axioms Steps.vp_tail
#print axioms Steps.tranchePriceValue_withCallsRd
#print axioms Steps.netGain_pos
#print axioms Steps.netGain_nonpos
#print axioms Steps.vpv_zeroSupply
#print axioms Steps.vpv_zeroNav
#print axioms Steps.vpv_saved
#print axioms Steps.vpv_main
#print axioms Steps.virtualPrice_value
#print axioms Steps.erc20Balance_strategy_value
#print axioms Steps.erc20Balance_token_value
#print axioms Steps.contractValue_value
#print axioms Steps.managementAccruedState_readSlot
#print axioms Steps.managementAccruedState_readAddrSlot
#print axioms Steps.managementAccruedState_thisAddress
#print axioms Steps.virtualPriceValue_withCallsRd
#print axioms Steps.jrnl_of_eq
#print axioms Steps.Jrnl.write
#print axioms Steps.uaShutdown_of_12
#print axioms Steps.uaShutdown_of_3
#print axioms Steps.uaShutdown_false
#print axioms Steps.uaFeeState_thisAddress
#print axioms Steps.uaFeeState_readAddrSlot
#print axioms Steps.uaFeeState_readSlot
#print axioms Steps.uaBody_parent
#print axioms Steps.uaBody_epoch
#print axioms Steps.uaNavState_readSlot_skip
#print axioms Steps.ua_finish_noshut
#print axioms Steps.ua_finish_shut
#print axioms Steps.withCallsRd_withCallsRd
#print axioms Steps.uaBody_success
#print axioms Steps.Jrnl.refl
#print axioms Steps.sdParent_jrnl
#print axioms Steps.sdEpoch_jrnl
#print axioms Steps.sdEpoch_withCallsRd
#print axioms Steps.updateAccounting_success
#print axioms Steps.epochUpdateAccounting_success
#print axioms Steps.withJ_withJ
#print axioms Steps.withJ_storageWords
#print axioms Steps.withJ_thisAddress
#print axioms Steps.withJ_sender
#print axioms Steps.withJ_blockTimestamp
#print axioms Steps.withJ_readSlot
#print axioms Steps.withJ_readAddrSlot
#print axioms Steps.withJ_readMap
#print axioms Steps.withJ_readMap2
#print axioms Steps.withJ_readMapUint
#print axioms Steps.withJ_readMapChain
#print axioms Steps.writeSlot_withJ
#print axioms Steps.writeAddrSlot_withJ
#print axioms Steps.writeMap_withJ
#print axioms Steps.writeMap2_withJ
#print axioms Steps.writeMapUint_withJ
#print axioms Steps.writeMapChain_withJ
#print axioms Steps.mapState_withJ
#print axioms Steps.withCallsRd_withJ
#print axioms Steps.withEvent_withJ'
#print axioms Steps.hopCall_effect'
#print axioms Steps.hopCall_effect
#print axioms Steps.Jrnl.exists'
#print axioms Steps.jrnl_withJ
#print axioms Steps.hopEffect_withJ
#print axioms Steps.erc20_transferFrom_success
#print axioms Steps.erc20_transfer_success
#print axioms Steps.tranche_mint_success
#print axioms Steps.tranche_burn_success
#print axioms Steps.Jrnl.exists
#print axioms Steps.strategy_mintStrategyTokens_success
#print axioms Steps.linkedBool_read
#print axioms Steps.strategy_mint_success
#print axioms Steps.strategy_cdoIsEpochRunning_value
#print axioms Steps.strategyMint_readAddrSlot
#print axioms Steps.strategyMint_thisAddress
#print axioms Steps.ownWorld_writeSlot
#print axioms Steps.ownWorld_mapState
#print axioms Steps.ownWorld_writeMap2
#print axioms Steps.erc20Move_ownWorld
#print axioms Steps.erc20TransferFromState_ownWorld
#print axioms Steps.hopEffect_readSlot
#print axioms Steps.hopEffect_readAddrSlot
#print axioms Steps.hopEffect_thisAddress
#print axioms Steps.hopEffect_sender
#print axioms Steps.jrnl_of_eq'
#print axioms Steps.jrnl_of_eq''
#print axioms Steps.erc20TransferFromState_withJ
#print axioms Steps.strategyMint_withJ
#print axioms Steps.strategy_deposit_success
#print axioms Steps.transferUnderlyingsFrom_success
#print axioms Steps.transferUnderlyings_success
#print axioms Steps.erc20Mint_ownWorld
#print axioms Steps.erc20Burn_ownWorld
#print axioms Steps.trancheMintState_ownWorld
#print axioms Steps.Jrnl.of_withJ
#print axioms Steps.erc20Move_withJ
#print axioms Steps.erc20TransferState_withJ
#print axioms Steps.erc20Mint_withJ
#print axioms Steps.erc20Burn_withJ
#print axioms Steps.trancheMintState_withJ
#print axioms Steps.mintShares_success
#print axioms Steps.mintSharesState_withJ
#print axioms Steps.mintSharesAtCurrPrice_success
#print axioms Steps.instantBalance_value
#print axioms Steps.instantBalanceValue_withCallsRd
#print axioms Steps.getAARatio_instant_value
#print axioms Steps.updateSplitRatio_success
#print axioms Steps.AddrKeep.refl
#print axioms Steps.AddrKeep.trans
#print axioms Steps.AddrKeep.writeSlot
#print axioms Steps.AddrKeep.mapState
#print axioms Steps.AddrKeep.writeMap2
#print axioms Steps.keep_withJ
#print axioms Steps.AddrKeep.of_jrnl
#print axioms Steps.AddrKeep.hop
#print axioms Steps.AddrKeep.jrnl_state
#print axioms Steps.keep_erc20Move
#print axioms Steps.keep_erc20TransferFrom
#print axioms Steps.keep_erc20Transfer
#print axioms Steps.keep_erc20Mint
#print axioms Steps.keep_trancheMint
#print axioms Steps.keep_underlyingsFrom
#print axioms Steps.keep_underlyingsTo
#print axioms Steps.keep_mintShares
#print axioms Steps.keep_updateSplit
#print axioms Steps.CdoWired.of_keep
#print axioms Steps.strategyDeposit_success
#print axioms Steps.keep_strategyDeposit
#print axioms Steps.keep_accrue
#print axioms Steps.keep_feeState
#print axioms Steps.keep_updateAccounting
#print axioms Steps.keep_sdParent
#print axioms Steps.keep_sdEpoch
#print axioms Steps.guarded_frame
#print axioms Steps.CdoWired.withJ'
#print axioms Steps.href_of_keep
#print axioms Steps.underlyingsFromState_withJ
#print axioms Steps.mintAtPriceState_withJ
#print axioms Steps.updateSplitState_withJ
#print axioms Steps.strategyDepositState_withJ
#print axioms Steps.aaRatioInstant_withJ
#print axioms Steps.tranchePriceValue_withJ
#print axioms Steps.supplyAt_withJ
#print axioms Steps.keep_mintAtPrice
#print axioms Steps.depositCore_success
#print axioms Steps.contractValue_withJ
#print axioms Steps.uaLastNAV_withJ
#print axioms Steps.managedValue_withJ
#print axioms Steps.managementFeeValue_withJ
#print axioms Steps.accruedManagementFees_withJ
#print axioms Steps.managementAccruedState_withJ
#print axioms Steps.uaNav_withJ
#print axioms Steps.uaFeeState_withJ
#print axioms Steps.virtualPriceValue_withJ
#print axioms Steps.uaAA_withJ
#print axioms Steps.uaBB_withJ
#print axioms Steps.uaNewNavAA_withJ
#print axioms Steps.uaNewNavBB_withJ
#print axioms Steps.uaShutdown_withJ
#print axioms Steps.uaNavState_withJ
#print axioms Steps.updateAccountingState_withJ
#print axioms Steps.sdParent_withJ
#print axioms Steps.sdEpoch_withJ
#print axioms Steps.depositReceived_withJ
#print axioms Steps.depositCore_withJ
#print axioms Steps.depositMinted_withJ
#print axioms Steps.deposit_success
#print axioms Steps.exit_sw
#print axioms Steps.enter_sw
#print axioms Steps.hopEffect_sw
#print axioms Steps.erc20Move_sw
#print axioms Steps.erc20TransferFromState_sw
#print axioms Steps.erc20TransferState_sw
#print axioms Steps.trancheMintState_sw
#print axioms Steps.strategyMint_sw
#print axioms Steps.WfKey.hop
#print axioms Steps.toInner_eq_map
#print axioms Steps.toInner_eq_map2
#print axioms Steps.toInner_eq_slot
#print axioms Steps.underlyingsFrom_frame
#print axioms Steps.underlyingsTo_frame
#print axioms Steps.mintShares_frame
#print axioms Steps.updateSplit_frame
#print axioms Steps.strategyDepositState_sw
#print axioms Steps.toInner_not_alias
#print axioms Steps.toInner_wf
#print axioms Steps.toInner_eq_scoped
#print axioms Steps.sdParent_sw
#print axioms Steps.sdEpoch_sw
#print axioms Steps.updateAccounting_sw
#print axioms Steps.natne
#print axioms Steps.strategyDepositHop_frame
#print axioms Steps.depositState_frame
#print axioms Steps.Jrnl.sw
#print axioms Steps.depositAA_success
#print axioms Steps.depositAA_frame
#print axioms Steps.depositBB_success
#print axioms Steps.depositBB_frame
#print axioms Steps.checkNotAllowed_success
#print axioms Steps.checkTranche_success
#print axioms Steps.isWalletAllowed_true
#print axioms Steps.underlyingsToState_withJ
#print axioms Steps.skim_success
#print axioms Steps.trancheToUnderlyings_value
#print axioms Steps.isInstantWithdrawEnabled_value
#print axioms Steps.lastSavedNAV_value
#print axioms Steps.calcTrancheInterestShare_value
#print axioms Steps.calcInterestWithApr_value
#print axioms Steps.netGainAfterFees_value
#print axioms Steps.withdrawRequestManagementFeeDuration_value
#print axioms Steps.totalWithdrawFees_value
#print axioms Steps.viewHop_read
#print axioms Steps.userTrancheBal_value
#print axioms Steps.getStrategyApr_value
#print axioms Steps.strategyUnscaledApr_value
#print axioms Steps.trancheToUnderlyingsValue_withJ
#print axioms Steps.instantEnabledValue_withJ
#print axioms Steps.lastSavedNAVValue_withJ
#print axioms Steps.trancheInterestShareValue_withJ
#print axioms Steps.calcInterestWithAprValue_withJ
#print axioms Steps.netGainAfterFeesValue_withJ
#print axioms Steps.withdrawFeeDurationValue_withJ
#print axioms Steps.totalWithdrawFeesValue_withJ
#print axioms Steps.trancheBalanceValue_withJ
#print axioms Steps.strategyAprValue_withJ
#print axioms Steps.strategyUnscaledAprValue_withJ
#print axioms Steps.frame_jrnl
#print axioms Steps.frame_withJ
#print axioms Steps.calcInterest_value
#print axioms Steps.managedValue_withJ'
#print axioms Steps.withdrawInterestValue_withJ
#print axioms Steps.withdrawInterestDiff_withJ
#print axioms Steps.calcInterestWithdrawRequest_value
#print axioms Steps.burnSharesState_withJ
#print axioms Steps.withdrawOps_success
#print axioms Steps.strategyRequestWithdraw_hop
#print axioms Steps.strategyRequestInstantWithdraw_hop
#print axioms Steps.requestInitializedState_withJ
#print axioms Steps.apr0SettledState_withJ
#print axioms Steps.apr0RequestState_withJ
#print axioms Steps.strategyMoveState_withJ
#print axioms Steps.normalWithdrawState_withJ
#print axioms Steps.strategyWithdrawState_withJ
#print axioms Steps.instantRequestState_withJ
#print axioms Steps.withdrawOpsState_withJ
#print axioms Steps.reqAdjustmentChecked_withJ
#print axioms Steps.reqInterest_withJ
#print axioms Steps.reqFees_withJ
#print axioms Steps.reqNet_withJ
#print axioms Steps.reqPendingFees_withJ
#print axioms Steps.reqAdjustment_withJ
#print axioms Steps.reqPreState_thisAddress
#print axioms Steps.reqPreState_sender
#print axioms Steps.reqPreState_withJ
#print axioms Steps.reqNormalState_withJ
#print axioms Steps.reqInstantState_withJ
#print axioms Steps.reqNormal_success
#print axioms Steps.reqInstant_success
#print axioms Steps.cdo_requestWithdraw_success
#print axioms Steps.toInner_eq_mapChain
#print axioms Steps.toInner_eq_mapUint
#print axioms Steps.erc20Burn_sw
#print axioms Steps.burnShares_frame
#print axioms Steps.withdrawOps_frame
#print axioms Steps.strategyWithdrawHop_frame
#print axioms Steps.strategyInstantHop_frame
#print axioms Steps.prelude_frame
#print axioms Steps.reqNormal_frame_pre
#print axioms Steps.reqNormal_frame
#print axioms Steps.reqInstant_frame
#print axioms Steps.epochPrelude_keep
#print axioms Steps.requestWithdrawState_frame
#print axioms Steps.cdo_requestWithdraw_frame
#print axioms Steps.strategyBorrowerValue_withJ
#print axioms Steps.strategyMintTokens_hop
#print axioms Steps.borrower_value
#print axioms Steps.keep_strategyMint
#print axioms Steps.keep_strategyMintHop
#print axioms Steps.mintSharesState_readSlot_other
#print axioms Steps.ddRemaining_withJ
#print axioms Steps.ddInterest_withJ
#print axioms Steps.ddTrancheExpected_withJ
#print axioms Steps.ddMinted_withJ
#print axioms Steps.ddTail_success
#print axioms Steps.skimState_withJ
#print axioms Steps.ddTailState_withJ
#print axioms Steps.depositDuringEpoch_success
#print axioms Steps.ddX4_relU
#print axioms Steps.ddX4_frame
#print axioms Steps.ddX4_keep
#print axioms Steps.ddState_frame
#print axioms Steps.depositDuringEpoch_frame
#print axioms Steps.Witness.ok_of_okB
#print axioms Steps.Witness.stratWdCheck_true
#print axioms Steps.Witness.strategy_requestWithdraw_witness
#print axioms Steps.Witness.stratInstantCheck_true
#print axioms Steps.Witness.requestInstantWithdraw_witness
#print axioms Steps.Witness.cdoBase_wired
#print axioms Steps.Witness.depAACheck_true
#print axioms Steps.Witness.depositAA_witness
#print axioms Steps.Witness.depBBCheck_true
#print axioms Steps.Witness.depositBB_witness
#print axioms Steps.Witness.epochBase_wired
#print axioms Steps.Witness.epochBase_keyring
#print axioms Steps.Witness.reqNormalCheck_true
#print axioms Steps.Witness.cdo_requestWithdraw_witness
#print axioms Steps.Witness.epochInstant_wired
#print axioms Steps.Witness.reqInstantCheck_true
#print axioms Steps.Witness.cdo_requestWithdraw_instant_witness
#print axioms Steps.Witness.epochDD_wired
#print axioms Steps.Witness.ddCheck_true
#print axioms Steps.Witness.depositDuringEpoch_witness
#print axioms Steps.Witness.requestWithdraw_adjustment_wrap_finding
#print axioms Steps.sdParent_readSlot
#print axioms Steps.sdEpoch_readSlot_nav
#print axioms Steps.updateAccounting_priceAA
#print axioms Steps.updateAccounting_priceBB
#print axioms Steps.uaNavState_lastNAVAA
#print axioms Steps.uaNavState_lastNAVBB
#print axioms Steps.updateAccounting_lastNAVAA
#print axioms Steps.updateAccounting_lastNAVBB
#print axioms Steps.managementAccrued_unclaimedFees
#print axioms Steps.managementAccrued_fee
#print axioms Steps.managementAccrued_harvest
#print axioms Steps.uaFeeState_unclaimedFees
#print axioms Steps.updateAccounting_unclaimedFees
#print axioms Steps.updateAccounting_latestHarvestBlock
#print axioms Steps.sdEpoch_nav_aa
#print axioms Steps.sdEpoch_nav_bb
#print axioms Steps.sdEpoch_unclaimedFees
#print axioms Steps.sdEpoch_latestHarvestBlock
#print axioms Steps.readSlot_eq_sw
#print axioms Steps.requestWithdrawState_relU
#print axioms Steps.cdo_requestWithdraw_expectedEpochInterest
#print axioms Steps.cdo_requestWithdraw_sw
#print axioms Steps.cdo_requestWithdraw_priceAA
#print axioms Steps.cdo_requestWithdraw_priceBB
#print axioms Steps.cdo_requestWithdraw_unclaimedFees
#print axioms Steps.cdo_requestWithdraw_pendingWithdrawFees
#print axioms Steps.cdo_requestWithdraw_adjustment
#print axioms Steps.withdrawOps_lastNAVAA
#print axioms Steps.withdrawOps_lastNAVBB
#print axioms Steps.requestWithdrawState_eq_ops
#print axioms Steps.reqHopState_thisAddress
#print axioms Steps.reqHopState_sender
#print axioms Steps.reqHopState_sw
#print axioms Steps.cdo_requestWithdraw_lastNAVAA_U
#print axioms Steps.cdo_requestWithdraw_lastNAVBB_U
#print axioms Steps.cdo_requestWithdraw_lastNAVAA
#print axioms Steps.cdo_requestWithdraw_lastNAVBB
#print axioms Steps.hopEffect_sw_val
#print axioms Steps.erc20Burn_supply
#print axioms Steps.erc20Burn_balance
#print axioms Steps.burnShares_sw_val
#print axioms Steps.withdrawOps_supply
#print axioms Steps.withdrawOps_shareBalance
#print axioms Steps.cdo_requestWithdraw_tranche_ne
#print axioms Steps.cdo_requestWithdraw_trancheSupply
#print axioms Steps.cdo_requestWithdraw_shareBalance_U
#print axioms Steps.requestInitialized_slot211
#print axioms Steps.strategyWithdrawState_slot211
#print axioms Steps.storageWords_writeMapUint_slot
#print axioms Steps.instantRequestState_slot211
#print axioms Steps.enter_requestInit211
#print axioms Steps.enterHop_callerSlot
#print axioms Steps.reqPreState_contractSlot
#print axioms Steps.reqPreState_epochEnd
#print axioms Steps.reqHopState_pending
#print axioms Steps.cdo_requestWithdraw_stratPendingWithdraws
#print axioms Steps.erc20Mint_supply
#print axioms Steps.mintShares_supply
#print axioms Steps.mintShares_lastNAVAA
#print axioms Steps.mintShares_lastNAVBB
#print axioms Steps.depositCore_relU
#print axioms Steps.depositCore_eq_tail
#print axioms Steps.depositCore_sw_mint
#print axioms Steps.depositCore_lastNAVAA
#print axioms Steps.depositCore_lastNAVBB
#print axioms Steps.depositCore_supply
#print axioms Steps.depositState_eq_core
#print axioms Steps.depositState_priceAA
#print axioms Steps.depositState_priceBB
#print axioms Steps.depositState_unclaimedFees
#print axioms Steps.depositState_lastNAVAA
#print axioms Steps.depositState_lastNAVBB
#print axioms Steps.depositState_trancheSupply
#print axioms Steps.depositAA_priceAA
#print axioms Steps.depositAA_priceBB
#print axioms Steps.depositAA_unclaimedFees
#print axioms Steps.depositAA_lastNAVAA
#print axioms Steps.depositAA_lastNAVBB
#print axioms Steps.depositAA_trancheSupply
#print axioms Steps.depositBB_priceAA
#print axioms Steps.depositBB_priceBB
#print axioms Steps.depositBB_unclaimedFees
#print axioms Steps.depositBB_lastNAVAA
#print axioms Steps.depositBB_lastNAVBB
#print axioms Steps.depositBB_trancheSupply
#print axioms Steps.ddX3_keep
#print axioms Steps.ddX4_keep'
#print axioms Steps.ddX4_toX3
#print axioms Steps.ddX3_sw_X2
#print axioms Steps.ddState_eq_tail
#print axioms Steps.underlyingsTo_slot
#print axioms Steps.depositDuringEpoch_expectedEpochInterest
#print axioms Steps.ddState_slot_X2
#print axioms Steps.ddReceived_lastNAV_aa
#print axioms Steps.ddReceived_lastNAV_bb
#print axioms Steps.ddReceived_this
#print axioms Steps.ddReceived_aaTranche
#print axioms Steps.depositDuringEpoch_lastNAVAA
#print axioms Steps.ddReceived_slot
#print axioms Steps.ddX2_slot_other
#print axioms Steps.depositDuringEpoch_lastNAVBB
#print axioms Steps.depositDuringEpoch_priceAA
#print axioms Steps.depositDuringEpoch_priceBB
#print axioms Steps.depositDuringEpoch_unclaimedFees
#print axioms Steps.depositDuringEpoch_trancheSupply
#print axioms Steps.cdo_requestWithdraw_stratWord
#print axioms Steps.epochDepositTail_success
#print axioms Steps.epochDeposit_success
#print axioms Steps.epochDepositState_frame
#print axioms Steps.epochDeposit_frame
#print axioms Steps.epochDepositAA_success
#print axioms Steps.epochDepositAA_frame
#print axioms Steps.epochDepositBB_success
#print axioms Steps.epochDepositBB_frame
#print axioms Steps.epochDepAACheck_true
#print axioms Steps.epochDepositAA_witness
#print axioms Steps.epochDepBBCheck_true
#print axioms Steps.epochDepositBB_witness


#print axioms Steps.stopEpoch_segments

#print axioms Steps.stopS7_frame
#print axioms Steps.stopS6_frame
#print axioms Steps.stopS5_frame
#print axioms Steps.stopS4_frame
#print axioms Steps.stopS3_frame
#print axioms Steps.stopS2_frame
#print axioms Steps.stopS1_frame
#print axioms Steps.stopS0_frame
#print axioms Steps.stopEpoch_frame
#print axioms Steps.stopEpochWithDuration_frame


#print axioms Steps.stopFeeReceiverAmount_value
#print axioms Steps.stopTransferFee_success
#print axioms Steps.stopCollectFull_success
#print axioms Steps.stopCollectFullHop_success
#print axioms Steps.stopS5_cash_factor
#print axioms Steps.stopCashFunding_success
#print axioms Steps.stopUnderlyingsTo_readSlot
#print axioms Steps.stopUnderlyingsTo_readAddrSlot
#print axioms Steps.stopUnderlyingsTo_thisAddress
#print axioms Steps.stopTransferFeeState_readSlot
#print axioms Steps.stopJrnl_readSlot
#print axioms Steps.stopS6_cash_factor
#print axioms Steps.stopCashAvailable_success
#print axioms Steps.stopCashAccounting_success


#print axioms Steps.stopTransferFeeState_withJ
#print axioms Steps.stopCashFees_withJ
#print axioms Steps.stopCashAccountingState_withJ
#print axioms Steps.stopS5_cash_settlement_factor
#print axioms Steps.stopCashFunding_frame
#print axioms Steps.stopCashSettlement_success

#print axioms Steps.stopApr_success
#print axioms Steps.stopStrategyDeposit_success
#print axioms Steps.stopSetScaledApr_success
#print axioms Steps.stopUnpause_success
#print axioms Steps.stopCashFlags_success
#print axioms Steps.stopCashFlagsState_withJ
#print axioms Steps.stopAprState_withJ
#print axioms Steps.stopStrategyDepositState_withJ
#print axioms Steps.stopSetScaledAprState_withJ
#print axioms Steps.stopS7_cash_factor
#print axioms Steps.stopCashNet_success
#print axioms Steps.stopCashFinish_success

#print axioms Steps.stopS7_cash_success
#print axioms Steps.stopCashFinishState_withJ
#print axioms Steps.stopCashSettlement_frame
#print axioms Steps.keep_stopTransferFee
#print axioms Steps.keep_stopCollectFull
#print axioms Steps.keep_stopCashFunding
#print axioms Steps.keep_stopCashAccounting
#print axioms Steps.keep_stopCashSettlement
#print axioms Steps.stopS5_cash_success

#print axioms Steps.stopS4_pull_success
#print axioms Steps.stopS3_pb0_success
#print axioms Steps.stopUnderlyingsFromState_withJ
#print axioms Steps.stopGetFunds_success
#print axioms Steps.stopPull_success
#print axioms Steps.keep_stopPull
#print axioms Steps.stopUnderlyingsFrom_contractSlot
#print axioms Steps.stopPull_pending
#print axioms Steps.stopCashTailState_withJ
#print axioms Steps.stopS3_cash_success

#print axioms Steps.stopPreview_noLoss_success
#print axioms Steps.stopS2_cash_noLoss_success

#print axioms Steps.stopPrepare_principal0_success
#print axioms Steps.stopPrepareEmptyHop_success
#print axioms Steps.stopPrepareEmptyState_withJ
#print axioms Steps.keep_stopPrepareEmpty

#print axioms Steps.stopS0_normal_success
#print axioms Steps.stopSkim_success
#print axioms Steps.keep_stopSkim
#print axioms Steps.stopSkim_readSlot
#print axioms Steps.stopSkim_stratSlot
#print axioms Steps.stopPrepareEmpty_readSlot
#print axioms Steps.stopPrepareEmpty_stratSlot
#print axioms Steps.stopPendingWithdraws_value
#print axioms Steps.stopS1_normal_cash_success

#print axioms Steps.stopInv_of_keep
#print axioms Steps.stopPreparationState_withJ
#print axioms Steps.keep_stopPreparation
#print axioms Steps.stopPreparationState_readSlot
#print axioms Steps.stopPreparationState_stratSlot
#print axioms Steps.stopAccrualState_withJ
#print axioms Steps.stopPreparationState_inv
#print axioms Steps.stopEpoch_normal_cash_prefix_success
#print axioms Steps.keep_stopNormalCashPrefix
#print axioms Steps.stopNormalCashPrefix_pb0
#print axioms Steps.stopNormalCashPrefix_pending
#print axioms Steps.stopPullState_withJ
#print axioms Steps.stopPulledCashState_withJ
#print axioms Steps.stopEpoch_normal_cash_success

#print axioms Steps.stopS0_normal_factor
#print axioms Steps.stopS1_normal_factor
#print axioms Steps.stopS2_cash_factor
#print axioms Steps.stopS3_pb0_of_pull

#print axioms Steps.StopWitness.runStage_success
#print axioms Steps.StopWitness.runEntry_check
#print axioms Steps.StopWitness.runPreparation_check
#print axioms Steps.StopWitness.runAccrual_check
#print axioms Steps.StopWitness.runPull_check
#print axioms Steps.StopWitness.runSettlement_check
#print axioms Steps.StopWitness.runNet_check
#print axioms Steps.StopWitness.runFinish_check
#print axioms Steps.StopWitness.runAccrual_pb0
#print axioms Steps.StopWitness.stopState_normal_run

#print axioms Steps.stopMintInterest_success
#print axioms Steps.stopS5_minted_factor
#print axioms Steps.stopMintInterestState_withJ
#print axioms Steps.stopMintFunding_success
#print axioms Steps.stopFinishWithDeposit_success
#print axioms Steps.stopMintNet_success
#print axioms Steps.stopS7_minted_factor
#print axioms Steps.stopS7_minted_success
#print axioms Steps.stopFinishWithDepositState_withJ
#print axioms Steps.stopMintReceiver_success
#print axioms Steps.keep_stopMintReceiver
#print axioms Steps.stopMintReceiverState_withJ
#print axioms Steps.stopMintFeeShares_success

#print axioms Steps.stopMintFeePayment_success
#print axioms Steps.stopMintFeeSharesState_withJ
#print axioms Steps.stopMintFeePaymentState_withJ
#print axioms Steps.stopS6_minted_factor
#print axioms Steps.stopMintAccounting_success

#print axioms Steps.keep_stopMintFeeShares
#print axioms Steps.keep_stopMintFeePayment
#print axioms Steps.keep_stopMintAccounting
#print axioms Steps.stopMintAccounting_frame
#print axioms Steps.stopMintAccountingState_withJ
#print axioms Steps.stopS6_minted_success
#print axioms Steps.keep_stopCollectFullHop
#print axioms Steps.keep_stopMintInterest
#print axioms Steps.keep_stopMintFunding
#print axioms Steps.stopMintFunding_frame
#print axioms Steps.stopCollectFullHopState_withJ
#print axioms Steps.stopMintFundingState_withJ
#print axioms Steps.stopMintAccountingFinishState_withJ
#print axioms Steps.stopS5_minted_success
#print axioms Steps.stopS1_normal_minted_success
#print axioms Steps.stopS2_minted_noLoss_success
#print axioms Steps.stopEpoch_normal_minted_prefix_success

#print axioms Steps.stopMintTailState_withJ
#print axioms Steps.stopS4_minted_pull_success
#print axioms Steps.stopS3_minted_pb0_success
#print axioms Steps.stopS3_minted_success
#print axioms Steps.stopPulledMintState_withJ
#print axioms Steps.stopEpoch_normal_minted_success

#print axioms Steps.stopCloseFlags_success
#print axioms Steps.stopCloseFlagsState_withJ
#print axioms Steps.stopCloseFinish_success

#print axioms Steps.stopS7_close_factor
#print axioms Steps.stopS7_close_success
#print axioms Steps.stopCloseFinishState_withJ

#print axioms Steps.stopS5_close_factor
#print axioms Steps.stopCloseFunding_frame
#print axioms Steps.stopCloseFunding_success
#print axioms Steps.stopS6_close_factor

#print axioms Steps.stopS5_close_settlement_factor
#print axioms Steps.stopCloseSettlement_success
#print axioms Steps.stopCloseSettlement_frame
#print axioms Steps.keep_stopCloseFunding
#print axioms Steps.keep_stopCloseSettlement
#print axioms Steps.stopS5_close_success

#print axioms Steps.stopS0_close_success
#print axioms Steps.stopS2_close_noLoss_success
#print axioms Steps.stopS1_close_success
#print axioms Steps.stopCloseBorrowed_withJ
#print axioms Steps.stopEpoch_close_prefix_success

#print axioms Steps.stopS4_close_pull_success
#print axioms Steps.stopS3_close_pb0_success
#print axioms Steps.stopCloseTailState_withJ
#print axioms Steps.stopS3_close_success

#print axioms Steps.keep_stopClosePrefix
#print axioms Steps.stopClosePrefix_pb0
#print axioms Steps.stopClosePrefix_pending
#print axioms Steps.stopPulledCloseState_withJ
#print axioms Steps.stopEpoch_close_success

#print axioms Steps.stopS0_override_success
#print axioms Steps.stopS1_override_cash_success
#print axioms Steps.stopEpoch_override_cash_prefix_success

#print axioms Steps.keep_stopOverridePrefix
#print axioms Steps.stopOverridePrefix_pb0
#print axioms Steps.stopOverridePrefix_pending
#print axioms Steps.stopEpoch_override_cash_success

#print axioms Steps.stopS2_minted_cap_factor
#print axioms Steps.stopMintCap_success
#print axioms Steps.stopS2_override_minted_noLoss_success

#print axioms Steps.stopS1_override_minted_success
#print axioms Steps.stopEpoch_override_minted_prefix_success

#print axioms Steps.stopEpoch_override_minted_success

#print axioms Steps.apr0Prepare_segments

#print axioms Steps.apr0Commit_success
#print axioms Steps.apr0CommitState_withJ

#print axioms Steps.apr0Allocate_success

#print axioms Steps.contractValue_tokenCtx_eq
#print axioms Steps.apr0CdoTvl_value

#print axioms Steps.apr0Entry_ready
#print axioms Steps.apr0AllocationState_withJ
#print axioms Steps.apr0Ready_success
#print axioms Steps.apr0Prepare_principal_success

#print axioms Steps.stopHop_back_readAddrSlot
#print axioms Steps.stopPrepareApr0Hop_success
#print axioms Steps.apr0PreparationState_withJ
#print axioms Steps.stopPrepareApr0HopState_withJ
#print axioms Steps.stopPrepareApr0HopValues_withJ
#print axioms Steps.keep_apr0MapUint
#print axioms Steps.keep_apr0Commit
#print axioms Steps.keep_stopPrepareApr0Hop
#print axioms Steps.apr0Commit_ownWorld
#print axioms Steps.stopPrepareApr0Hop_readSlot

#print axioms Steps.stopS1_apr0_cash_success

#print axioms Steps.stopApr0PreparationState_withJ
#print axioms Steps.stopApr0PreparedValues_withJ
#print axioms Steps.keep_stopApr0Preparation
#print axioms Steps.stopApr0PreparationState_readSlot
#print axioms Steps.stopEpoch_apr0_cash_prefix_success
#print axioms Steps.keep_stopApr0Prefix
#print axioms Steps.stopApr0Prefix_pb0
#print axioms Steps.stopApr0Prefix_pending

#print axioms Steps.stopEpoch_apr0_cash_success

#print axioms Steps.stopS1_apr0_minted_success
#print axioms Steps.stopEpoch_apr0_minted_prefix_success

#print axioms Steps.stopEpoch_apr0_minted_success

#print axioms Steps.lossLinkedWord_success
#print axioms Steps.lossActiveMint_value
#print axioms Steps.lossPerfStage_value
#print axioms Steps.lossCashBefore_value
#print axioms Steps.lossActiveCash_value
#print axioms Steps.lossActiveBasis_value
#print axioms Steps.lossActiveBasisValue_withJ

#print axioms Steps.lossPreview_value
#print axioms Steps.lossPreviewValue_withJ
#print axioms Steps.stopLossPreview_success

#print axioms Steps.strategy_burnStrategyTokens_success
#print axioms Steps.stopLossBurn_success
#print axioms Steps.strategyBurn_withJ
#print axioms Steps.stopLossBurnState_withJ

#print axioms Steps.stopForce_success

#print axioms Steps.keep_stopLossBurn
#print axioms Steps.stopForceState_withJ
#print axioms Steps.stopLossFinal_success
#print axioms Steps.stopS7_loss_cash_factor
#print axioms Steps.stopS7_loss_minted_factor
#print axioms Steps.stopFinishWithDeposit_frame
#print axioms Steps.stopLossFinalState_withJ
#print axioms Steps.stopFinishThenLoss_success
#print axioms Steps.stopS7_loss_cash_success
#print axioms Steps.stopS7_loss_minted_success

#print axioms Steps.stopLossPreviewValue_withJ
#print axioms Steps.stopS2_loss_success

#print axioms Steps.stopS0_loss_success
#print axioms Steps.stopS1_loss_cash_success
#print axioms Steps.stopS1_loss_minted_success

#print axioms Steps.stopEpoch_loss_cash_prefix_success
#print axioms Steps.stopEpoch_loss_minted_prefix_success

#print axioms Steps.lossRecoveryCommit_success

#print axioms Steps.stopS3_loss_pb0_success
#print axioms Steps.stopS4_loss_pull_success
#print axioms Steps.stopS3_loss_pull_success

#print axioms Steps.lossRecoveryCommitState_pending
#print axioms Steps.lossRecoveryCommitState_rate
#print axioms Steps.lossCollectBasisState_pending
#print axioms Steps.lossCollectBasisState_rate

#print axioms Steps.lossCollect_cps_segments
#print axioms Steps.lossRecoveryCommit_bind
#print axioms Steps.lossRecoveryFinishCps_success
#print axioms Steps.lossRecoveryCalcScaledCps_success
#print axioms Steps.lossRecoveryCalcCps_success
#print axioms Steps.lossInitializedGuard_success
#print axioms Steps.lossCollectPartialCps_success
#print axioms Steps.lossCollectRestCps_success
#print axioms Steps.lossCollectBasisCps_success
#print axioms Steps.lossCollectTransfer_success
#print axioms Steps.lossCollect_success
#print axioms Steps.stopLossCollectHop_success
#print axioms Steps.lossRecoveryCommitState_withJ
#print axioms Steps.lossCollectBasisState_withJ
#print axioms Steps.lossTransferState_withJ
#print axioms Steps.lossCollectState_withJ
#print axioms Steps.stopLossCollectHopState_withJ
#print axioms Steps.keep_lossCollectBasisState
#print axioms Steps.keep_lossTransferState
#print axioms Steps.keep_lossCollectState
#print axioms Steps.keep_stopLossCollectHop

#print axioms Steps.stopLossCashFunding_success
#print axioms Steps.stopLossMintFunding_success
#print axioms Steps.stopLossCashFundingState_withJ
#print axioms Steps.stopLossMintFundingState_withJ
#print axioms Steps.keep_stopLossCashFunding
#print axioms Steps.keep_stopLossMintFunding

#print axioms Steps.stopS5_loss_cash_factor
#print axioms Steps.stopS6_loss_cash_factor
#print axioms Steps.stopS5_loss_minted_factor
#print axioms Steps.stopS6_loss_minted_factor
#print axioms Steps.stopLossCashFinishState_withJ
#print axioms Steps.stopLossMintFinishState_withJ
#print axioms Steps.stopLossCashAccounting_frame
#print axioms Steps.stopS6_loss_cash_success
#print axioms Steps.stopS6_loss_minted_success
#print axioms Steps.stopLossCashAccountingFinishState_withJ
#print axioms Steps.stopLossMintAccountingFinishState_withJ

#print axioms Steps.stopS5_loss_cash_success
#print axioms Steps.stopLossCashTailState_withJ
#print axioms Steps.stopS5_loss_minted_success
#print axioms Steps.stopLossMintTailState_withJ

#print axioms Steps.stopS3_loss_cash_success
#print axioms Steps.stopLossPulledCashState_withJ
#print axioms Steps.stopS3_loss_minted_success
#print axioms Steps.stopLossPulledMintState_withJ

#print axioms Steps.stopEpoch_loss_cash_success
#print axioms Steps.stopEpoch_loss_minted_success

#print axioms Steps.stopForceState_priceAA
#print axioms Steps.stopForceState_priceBB
#print axioms Steps.stopForceState_navAA
#print axioms Steps.stopForceState_navBB
#print axioms Steps.stopForceState_unclaimedFees
#print axioms Steps.stopForce_success_values

#print axioms Steps.stopStrategyDepositState_readSlot
#print axioms Steps.stopSetScaledAprState_readSlot
#print axioms Steps.stopCashFlagsState_readSlot
#print axioms Steps.stopFinishWithDepositState_lastInterest
#print axioms Steps.stopCashFees_eq
#print axioms Steps.stopCashAccountingState_unclaimedFees
#print axioms Steps.stopAprState_unscaled
#print axioms Steps.stopAprState_scaled
#print axioms Steps.stopFeeReceiverValue_split
#print axioms Steps.apr0CommitState_principal
#print axioms Steps.apr0CommitState_pending
#print axioms Steps.apr0CommitState_rate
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
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.recoveryFinalPostWorld_zero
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
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.forceAccounting_success

-- M3c full public CDO default finalization.
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefault_epochModes
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.setScaledApr_zero_success
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.defaultAprState_readSlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.enteredAddr
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.forcedAccountingState_withJ
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.defaultAprState_withJ

-- M3c named final CDO accounting channels.
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.skimState_this
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.forcedAccountingState_this
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.forcedAccountingState_readNAV
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.defaultEpochTail_accounting
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.cdoFinalizePost_accounting
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefault_accounting

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.forcedAccountingState_scoped
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.defaultAccountingSeed_scoped
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.defaultEpochTail_scoped
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.defaultAprState_ubal
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.enterHop_foreign_ubal
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.exitHop_foreign_ubal
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.cdoFinalizePost_balances
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefault_balances

-- M3c part 2: success guards, bounds and concrete public-entry witnesses.
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.checkedSub_bound
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._claimFundedWithdrawRequest_world
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._claimFundedWithdrawRequest_eligibility
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._transferDefaultRecovery_world
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._transferDefaultRecovery_bounds
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.postDefaultClaimPost_bounds
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.defaultedClaimPost_bounds
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.claimWithdrawRequest_recoveryBounds
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.claimWithdrawRequest_reserve_value
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefaultRecovery_world
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps._cdoDefaulted_value
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefaultRecovery_guards
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefault_seedBound
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.resultValue_success
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.publicWitness_refines
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.publicWitness_cdoInv
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.publicWitness_cdoWired
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.claimWithdrawRequest_nonvacuous
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.claimInstantWithdrawRequest_nonvacuous
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefaultRecovery_nonvacuous
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.finalizeDefault_nonvacuous

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness.stopState_pullReady
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness.stopState_summary

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.stopFinishWithDepositState_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.stopCashFlagsState_pendingFees
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.stopFinishWithDepositState_pendingFees
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.stopCashFinishState_eq
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.stopCashAccountingState_priceAA
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.stopCashAccountingState_priceBB
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.stopCashAccountingState_navAA
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.stopCashAccountingState_navBB

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness.entry_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness.preparation_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness.accrual_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness.pull_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness.settlement_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness.net_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness.finish_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness.funded_stopInv
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness.accrual_pb0
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness.funded_run
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness.funded_pullReady
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness.funded_summary
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness.funded_arithmetic

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.cashTail_finish_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.cashTail_cdo_values

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.stopS0_interest0_factor
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.stopS1_interest0_factor
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.stopS2_interest0_factor
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.stopS3_interest0_of_pull

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.hop_strategySlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.writeSlot_strategySlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.flags_strategySlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.setApr_unscaled
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.setApr_scaled
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.setApr_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.deposit_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.finish_unscaled
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.finish_scaled
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.finish_other

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.entry_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.preparation_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.accrual_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.pulled_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.funding_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.accounting_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.netted_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.finish_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.finished_check
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.accrual_pb0
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.run
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.stopInv
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.pullReady
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.summary

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.underlying_strategySlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.transferFee_strategySlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.accounting_strategySlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.cashAccounting_strategySlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.collectFull_pending
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.collectHop_pending
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.pull_readSlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.pull_stopInv
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.collectFull_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.collectHop_other

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.hop_strategyRate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.writeSlot_strategyRate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.flags_strategyRate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.setApr_rate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.deposit_rate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.finish_rate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.underlying_strategyRate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.transferFee_strategyRate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.accounting_strategyRate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.cashAccounting_strategyRate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.collectFull_rate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.collectHop_rate

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.cashTail_strategy_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.cashTail_strategy_values
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.cashStrategyEndValues_jrnl

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.addrKeep_stratTok
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.cashEndValues_jrnl
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.stopEpoch_normal_cash_values
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.stopEpoch_override_cash_values
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.stopEpoch_apr0_cash_values

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintAtPrice_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.updateSplit_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintReceiver_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintFeeShares_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintFeePayment_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintAccounting_unclaimed
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintAccounting_priceAA
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintAccounting_priceBB
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintAtPrice_navAA
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintAtPrice_navBB
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintReceiver_navAA
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintReceiver_navBB
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintFeeShares_navAA
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintFeeShares_navBB
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintAccounting_navAA
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintAccounting_navBB

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintAtPrice_strategySlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintReceiver_strategySlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.updateSplit_strategySlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintFeeShares_strategySlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintFeePayment_strategySlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintAccounting_strategySlot
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintInterest_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintAtPrice_strategyRate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintReceiver_strategyRate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.updateSplit_strategyRate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintFeeShares_strategyRate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintFeePayment_strategyRate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintAccounting_strategyRate
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintInterest_rate

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintTail_finish_other
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintTail_values
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.mintEndValues_jrnl

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.stopEpoch_normal_minted_values
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.stopEpoch_override_minted_values
#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.stopEpoch_apr0_minted_values

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.closeFlags_readSlot

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.closeFinish_readSlot

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.closeFinish_strategySlot

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.closeFinish_strategyRate

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.closeTail_finish_other

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.closeTail_cdo_values

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.closeTail_strategy_other

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.closeTail_strategy_values

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.closeStrategyEndValues_jrnl

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.closeEndValues_jrnl

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.stopEpoch_close_values

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossBasis_other

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossBasis_rate

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossTransfer_readSlot

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossTransfer_rate

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossCollectHop_pending

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossCollectHop_other

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossCollectHop_rate

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossBurn_readSlot

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossBurn_strategySlot

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossBurn_strategyRate

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.force_readSlot

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.force_strategySlot

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.force_strategyRate

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossFinal_readSlot

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossFinal_strategySlot

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossFinal_strategyRate

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.keep_lossCashSettlement

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossCashBefore_finish_other

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossCashBefore_cdo_values

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossCashBefore_strategy_other

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossCashBefore_strategy_values

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossCashStrategyBeforeValues_jrnl

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossMintBefore_finish_other

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossMintBefore_values

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossMintBeforeValues_jrnl

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.finish_thisAddress

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossCashBefore_thisAddress

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossMintBefore_thisAddress

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossCashTail_values

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossCashEndValues_jrnl

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossMintTail_values

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport.lossMintEndValues_jrnl

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.stopEpoch_loss_cash_values

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.stopEpoch_loss_minted_values

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.entry_check

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.preparation_check

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.accrual_check

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.pulled_check

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.funding_check

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.accounting_check

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.netted_check

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.finished_check

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.accrual_pb0

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.run

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.stopInv

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.pullReady

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.summary

#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness.nondegenerate




#print axioms ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness.nondegenerate
