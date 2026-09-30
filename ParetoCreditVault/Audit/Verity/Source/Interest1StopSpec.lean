import ParetoCreditVault.Audit.Spec.Predicates

/-! M5-owned independent adjustment and settlement formulas. This module
imports only the unchanged independent predicates/units, never generated
contract transitions. The shared Spec.CorrectEpochInterest remains start-only. -/
namespace ParetoCreditVault.Audit.Verity.Source.Interest1StopSpec

open ParetoCreditVault.Audit

/-- Source rounding: full-duration interest first, then remaining-plus-buffer
scaling. APR/100 truncation and both floor divisions are retained. -/
def depositEpochInterest (amount apr duration buffer remaining : Nat) : Nat :=
  Spec.Units.calcInterestWithApr amount apr duration * (remaining + buffer) / (duration + buffer)

/-- Write-off cancels the tranche split adjustment before scaling; both
floor divisions are retained. -/
def writeOffEpochInterest (amount apr duration buffer : Nat) : Nat :=
  (Spec.Units.calcInterestWithApr amount apr duration * duration / (duration + buffer)) *
    (duration + buffer) / duration

/-- The original independent start predicate on the actual recorded start
commitment, paired with the actual stop credit's independent formula.
Neither shared predicate nor its original parameters are extended/redefined. -/
def CorrectEpochSettlement
    (pendingFees nav apr epochDuration : Nat) (signedAdjustment : Int)
    (recordedStartInterest recordedStopInterest : Nat)
    (startAdjustmentAfter specDeltas : Int) (fees : Nat) : Prop :=
  Spec.CorrectEpochInterest pendingFees nav apr epochDuration signedAdjustment
    recordedStartInterest startAdjustmentAfter ∧
  recordedStopInterest =
    ((Spec.startEpochExpectedInterest pendingFees nav apr epochDuration signedAdjustment : Int) +
      specDeltas - fees).toNat

end ParetoCreditVault.Audit.Verity.Source.Interest1StopSpec
