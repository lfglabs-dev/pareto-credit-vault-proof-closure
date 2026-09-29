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

end ParetoCreditVault.Audit.Verity.Source
