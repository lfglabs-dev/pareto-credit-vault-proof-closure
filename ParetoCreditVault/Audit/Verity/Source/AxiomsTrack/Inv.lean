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

end ParetoCreditVault.Audit.Verity.Source
