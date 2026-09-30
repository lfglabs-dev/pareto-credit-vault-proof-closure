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
#print axioms Invariant.CE4.before_checkpoint
#print axioms Invariant.CE4.succeeds_true
#print axioms Invariant.CE4.summary_breaks_checkpoint
#print axioms Invariant.depositDuringEpoch_can_break_AP1

end ParetoCreditVault.Audit.Verity.Source
