import ParetoCreditVault.Audit.Verity.Source.InvInterface
import ParetoCreditVault.Audit.Verity.Source.InvFactsDeployFrame

/-!
# INV-1 track I-d: `InvFacts` at fresh deployment

`run_InvFacts`: every successful fresh generated deployment satisfies the
frozen `InvFacts` interface. Fields 1-20 come from `run_initialClosureInvD`,
field 21 from `run_RunningEndDate`, field 23 from
`run_collectedInstantReserveBacking`. Field 22 (`PendingLedger`) is *not*
vacuous after deployment (the CDO initializer writes
`epochEndDate = block.timestamp - 5 days`); it holds because every word is
zero: slot 211 by `InvFactsDeployFrame.run_pending`, the normal bucket 226
and the APR0 principal 219/0 by `run_receipts`.
-/

namespace ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- All-zero words satisfy the ledger regardless of the open/defaulted guard. -/
theorem pendingLedger_of_zero {s : ContractState} (hr : ReceiptWordsZero s)
    (hp : s.storageWords (.contractSlot (strategyOf s).toNat
      Strategy.IdleCreditVault.pendingWithdraws.slot) = 0) : PendingLedger s := by
  intro _ _
  have hb : ∀ e, normalEpochBucket s e = 0 := by
    intro e
    unfold normalEpochBucket normalReceipt
    simp only [(hr.2.1 _ e).1]
    simp
  have ha : openAPR0Sum s = 0 := by
    unfold openAPR0Sum openAPR0Principal
    simp only [(hr.1 _).2.2.2.1]
    simp
  rw [hp, hb, ha]
  rfl

theorem run_PendingLedger
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Deployment.Fresh s)
    (h : Deployment.run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    PendingLedger (t.enterHop owner cdo) := by
  have hi : InvFactsDeployFrame.ScalarsZero s :=
    ⟨fun _ _ => hfresh _, fun _ _ _ => hfresh _⟩
  have hz := (InvFactsDeployFrame.run_pending cdo strategy token aa bb owner manager borrower
    fund decimals apr limit split name s v t hi h).2
  have ha := InvFactsDeployFrame.scalar_enter t owner cdo hz
  exact pendingLedger_of_zero
    (Deployment.run_receipts cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name hfresh h).1
    (ha.2 _ 211 (by simp [InvFactsDeployFrame.Protected]))

/-- Every successful fresh generated deployment satisfies `InvFacts`
(hypotheses exactly those of `run_initialClosureInvD`). -/
theorem run_InvFacts
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Deployment.Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hcstr : cdo ≠ strategy) (hctok : cdo ≠ token)
    (hcaa : cdo ≠ aa) (hcbb : cdo ≠ bb) (hstok : strategy ≠ token)
    (haaowner : aa ≠ owner) (hbbowner : bb ≠ owner)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress) (hto : token ≠ owner)
    (htranches : aa ≠ bb)
    (hfaddr : aa ≠ token ∧ aa ≠ strategy ∧ bb ≠ token ∧ bb ≠ strategy)
    (h : Deployment.run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    InvFacts (t.enterHop owner cdo) :=
  closureInvD_facts_partial
    (Deployment.run_initialClosureInvD cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name hfresh howner hocdo hcstr hctok hcaa hcbb hstok
      haaowner hbbowner hc0 hs0 hto htranches hfaddr h)
    (Deployment.run_RunningEndDate cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name hfresh h)
    (run_PendingLedger cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name hfresh h)
    (Deployment.run_collectedInstantReserveBacking cdo strategy token aa bb owner manager
      borrower fund decimals apr limit split name hfresh h)

end ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy

namespace ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy.Witness
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open Initialization.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Kernel non-vacuity anchor: the concrete generated deployment witness
satisfies every `InvFacts` field. -/
theorem after_InvFacts : InvFacts Deployment.Witness.after := by
  have hs := Deployment.Witness.succeeds_true
  unfold Deployment.Witness.succeeds at hs
  exact Deployment.resultState_property Deployment.Witness.program Deployment.Witness.fresh (fun t => InvFacts (t.enterHop owner cdo))
    (fun _ _ h => InvFactsDeploy.run_InvFacts cdo strategy underlying aa bb owner manager
      borrower Deployment.Witness.fund 6 0 0 100000 "Borrower" (fun _ => rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) h) hs

/-- The ledger guard is live at the witness: the pool is open and not
defaulted, so `pending_ledger` is established non-vacuously. -/
theorem after_ledger_guard_live :
    Deployment.Witness.after.readSlot Cdo.IdleCDOEpochVariant.epochEndDate.slot ≠ 0 ∧
    Deployment.Witness.after.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot = 0 := by
  constructor <;> decide +kernel

end ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy.Witness
