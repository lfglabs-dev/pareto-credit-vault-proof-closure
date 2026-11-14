import ParetoCreditVault.Audit.Verity.Source.InvariantPreLoss

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.EpochDepositRunningCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before := StopPhaseCE.before
def entry (bbEntry : Bool) := if bbEntry then IdleCDOEpochVariant.depositBB ctx 1 else IdleCDOEpochVariant.depositAA ctx 1
def result (bbEntry : Bool) := (entry bbEntry).run before
def after (bbEntry : Bool) := match result bbEntry with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem before_Phase4InvD : Phase4InvD before := StopPhaseCE.before_Phase4InvD

theorem succeeds (bbEntry : Bool) : okB (result bbEntry) = true := by
  cases bbEntry <;>
    decide +kernel

theorem actual_success (bbEntry : Bool) : ∃ v, entry bbEntry before = .success v (after bbEntry) := by
  obtain ⟨v,t,h⟩ := ok_of_okB (succeeds bbEntry)
  have ht : after bbEntry = t := by simp [after,h]
  exact ⟨v,by simpa only [ht] using run_success_iff.mp h⟩

theorem before_fields : before.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 1 ∧
    before.storageWords (.contractSlot strat.toNat 218) = 200 ∧
    before.storageWords (.contractSlot strat.toNat 216) = 0 := by decide +kernel

theorem after_fields (bbEntry : Bool) : strategyOf (after bbEntry) = strat ∧
    (after bbEntry).storageWords (.contractSlot strat.toNat 218) = 200 ∧
    (after bbEntry).storageWords (.contractSlot strat.toNat 216) = 1 ∧
    (after bbEntry).readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
  cases bbEntry <;> decide +kernel

theorem stamp_kept (bbEntry : Bool) (u : Address) :
    (after bbEntry).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) =
      before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) := by
  obtain ⟨v,h⟩ := actual_success bbEntry
  have hw : CdoWired strat tok aa bb before := by
    simpa only [show strategyOf before = strat from by decide +kernel,
      show tokenOf before = tok from by decide +kernel,
      show aaOf before = aa from by decide +kernel,
      show bbOf before = bb from by decide +kernel] using before_Phase4InvD.1.deployment.cdo
  have hc : before.thisAddress = cdo := by decide +kernel
  have href : RefinesPareto ctx before.thisAddress strat tok := by
    rw [hc]; exact pareto_refines cdo strat tok
  cases bbEntry
  · exact epochDepositAA_frame href hw (by decide +kernel) h _ (by simp [OwnAlias,hc]; decide +kernel) (by rfl)
      (by simp [EpochDepositW,DepositW,AccW,SkimW])
  · exact epochDepositBB_frame href hw (by decide +kernel) h _ (by simp [OwnAlias,hc]; decide +kernel) (by rfl)
      (by simp [EpochDepositW,DepositW,AccW,SkimW])

theorem open_principal_zero (bbEntry : Bool) (u : Address) : openAPR0Principal (after bbEntry) u = 0 := by
  have hr := (before_Phase4InvD.2.stamp_range u).1
  have hs : strategyOf before = strat := by decide +kernel
  rw [hs,before_fields.2.2] at hr
  have hz : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 :=
    Core.Uint256.ext (Nat.eq_zero_of_le_zero hr)
  have hstamp : (after bbEntry).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 :=
    (stamp_kept bbEntry u).trans hz
  have hepoch : (after bbEntry).storageWords (.contractSlot strat.toNat IdleCreditVault.epochNumber.slot) = 1 := by
    simpa only [IdleCreditVault.epochNumber] using (after_fields bbEntry).2.2.1
  unfold openAPR0Principal
  apply if_neg
  rw [(after_fields bbEntry).1,hstamp,hepoch]
  decide +kernel

theorem after_not_Phase4InvD (bbEntry : Bool) : ¬ Phase4InvD (after bbEntry) := by
  intro hi
  have h := hi.2.apr0.1 (after_fields bbEntry).2.2.2
  unfold OpenAPR0Accounting at h
  simp only [IdleCreditVault.apr0TotalPrincipal] at h
  simp_rw [open_principal_zero] at h
  rw [Finset.sum_const_zero,(after_fields bbEntry).1,(after_fields bbEntry).2.1] at h
  contradiction

theorem epoch_depositAA_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositAA ctx 1 s = .success v t ∧ ¬ Phase4InvD t := by
  obtain ⟨v,h⟩ := actual_success false
  exact ⟨before,after false,v,before_Phase4InvD,h,after_not_Phase4InvD false⟩

theorem epoch_depositBB_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositBB ctx 1 s = .success v t ∧ ¬ Phase4InvD t := by
  obtain ⟨v,h⟩ := actual_success true
  exact ⟨before,after true,v,before_Phase4InvD,h,after_not_Phase4InvD true⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.EpochDepositRunningCE
