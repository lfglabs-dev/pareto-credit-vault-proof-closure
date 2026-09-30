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
