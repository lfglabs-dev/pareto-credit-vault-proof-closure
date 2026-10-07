import ParetoCreditVault.Audit.Verity.Source.G4Claim

/-!
Axiom audit, track `G4` (`CLAIM-1` and `CLAIM-1-SINGLE-USE-RESERVE-BACKED`).
Every entry must list only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ParetoCreditVault.Audit.Verity.Source

#print axioms G4Claim.fundedPost_local
#print axioms G4Claim.lossAdjustedClaimPost_local
#print axioms G4Claim.fundedPost_preserves_226
#print axioms G4Claim.fundedPost_receipts
#print axioms G4Claim.clearedWords_226_eq_zero_or_req
#print axioms G4Claim.clearedWords_219_eq_zero
#print axioms G4Claim.defaultedClaimPost_receipt_and_pending
#print axioms G4Claim.lossAdjustedClaimPost_receipt
#print axioms G4Claim.strategy_claimWithdrawRequest_clears_receipts
#print axioms G4Claim.strategy_claimInstantWithdrawRequest_clears_receipts
#print axioms G4Claim.claimInstantWithdrawRequest_wiring
#print axioms G4Claim.claimWithdrawRequest_wiring
#print axioms G4Claim.strategy_claimInstantWithdrawRequest_second_call_zero
#print axioms G4Claim.strategy_claimWithdrawRequest_second_call_zero
#print axioms G4Claim.strategy_claimWithdrawRequest_postDefault_second_call_zero
#print axioms G4Claim.xferMap_other
#print axioms G4Claim.strategy_claimWithdrawRequest_other_user_frame
#print axioms G4Claim.strategy_claimInstantWithdrawRequest_other_user_frame
#print axioms G4Claim.reserveBound_of_invFacts
#print axioms G4Claim.enterHop_activeReserve_of_invFacts
#print axioms G4Claim.strategy_claimWithdrawRequest_reserve_backed
#print axioms G4Claim.strategy_claimInstantWithdrawRequest_reserve_backed
#print axioms G4Claim.cdo_claimWithdrawRequest_hop_of_invFacts
#print axioms G4Claim.cdo_claimInstantWithdrawRequest_hop_of_invFacts
#print axioms G4Claim.claim1_cdo_claimWithdrawRequest
#print axioms G4Claim.claim1_cdo_claimInstantWithdrawRequest
#print axioms G4Claim.strategy_instantClaim_singleUseClaims
#print axioms G4Claim.strategy_normalClaim_singleUseClaims
#print axioms G4Claim.unbacked_funded_claim_reverts_CE
#print axioms G4Claim.unbacked_reserve_post_violates_ReserveBound_CE
#print axioms G4Claim.Witness.invFacts_of_closureInvD_closed_or_defaulted
#print axioms G4Claim.Witness.closureInvD_stop_running
#print axioms G4Claim.Witness.normal_before_invFacts
#print axioms G4Claim.Witness.default_before_invFacts
#print axioms G4Claim.Witness.instant_before_invFacts
#print axioms G4Claim.Witness.claim1_normal_funded_joint_witness
#print axioms G4Claim.Witness.claim1_normal_default_joint_witness
#print axioms G4Claim.Witness.claim1_instant_joint_witness

end ParetoCreditVault.Audit.Verity.Source
