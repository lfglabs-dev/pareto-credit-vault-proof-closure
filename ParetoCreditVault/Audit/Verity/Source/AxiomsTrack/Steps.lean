import ParetoCreditVault.Audit.Verity.Source.StepsLinks
import ParetoCreditVault.Audit.Verity.Source.Steps.Claims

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

#print axioms Steps._ensureDefaultRecoveryInitialized_success
#print axioms Steps._ensureDefaultRecoveryInitialized_frame
#print axioms Steps.strategyMint_success

#print axioms Steps.finalizeDefaultRecovery_success

#print axioms Steps.contractIte_success

end ParetoCreditVault.Audit.Verity.Source
