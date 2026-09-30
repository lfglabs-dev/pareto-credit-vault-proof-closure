import ParetoCreditVault.Audit.Verity.Source.Steps.StopPull
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem stopPreview_noLoss_success {ctx : Contracts.ExecutableCallContext}
    {strat : Address} {s t : ContractState} {result : Uint256 × Uint256}
    (hne : s.thisAddress ≠ strat)
    (h : IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds ctx strat 0 s = .success result t) :
    result = (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot), 0) ∧
      Jrnl s t := by
  unfold IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds at h
  peel value u hv
  obtain ⟨hval, hj⟩ := viewHop_read (f := fun u => (u.readSlot IdleCreditVault.pendingWithdraws.slot, 0))
    (fun u => stopEpoch_preview_noLoss_success ctx u) hne hv
  obtain ⟨hr, ht⟩ := pure_success.mp h
  subst t
  subst result
  refine ⟨?_, hj⟩
  rw [hval]
  rfl

def stopAccrualState (s : ContractState) (strat : Address) (gross pendingFees : Uint256) : ContractState :=
  ((managementAccruedState s strat).writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot gross).writeSlot
    IdleCDOEpochVariant.pendingWithdrawFees.slot pendingFees

set_option maxHeartbeats 2000000 in
theorem stopS2_cash_noLoss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr interest pendingFees expected borrowed gross amount pending : Uint256}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopS2 ctx apr 0 false strat interest pendingFees expected borrowed gross false amount pending
      PUnit.unit s = .success () t) :
    ∃ u, Jrnl (stopAccrualState s strat gross pendingFees) u ∧
      stopS3 ctx apr false strat pendingFees expected borrowed gross false amount
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t := by
  unfold stopAccrualState
  generalize hX : managementAccruedState s strat = X
  simp only [stopS2, Bool.false_and, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel ignored v haccrue
  cases ignored
  have hj := frame_jrnl (accrueManagementFee_value href hI.base.this_ne_strat
    hI.base.tok_ne_strat.symm hST haccrue)
  have hf := stop_accrue_frame (strat := strat) (tok := tok) (aa := aa) ctx s () v hI haccrue
  rw [hX] at hj
  peel wroteGross v1 hw1
  have hv1 := setStorage_inv hw1
  subst v1
  peel wroteFees v2 hw2
  have hv2 := setStorage_inv hw2
  subst v2
  peel result u hpreview
  have hne : ((v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot gross).writeSlot
      IdleCDOEpochVariant.pendingWithdrawFees.slot pendingFees).thisAddress ≠ strat := by
    change v.thisAddress ≠ strat
    rw [hf.1.this_eq]
    exact hI.base.this_ne_strat
  obtain ⟨hr, hju⟩ := stopPreview_noLoss_success hne hpreview
  have hjs : Jrnl ((X.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot gross).writeSlot
      IdleCDOEpochVariant.pendingWithdrawFees.slot pendingFees) u := by
    have hjw := (hj.write IdleCDOEpochVariant.expectedEpochInterest.slot gross).write
      IdleCDOEpochVariant.pendingWithdrawFees.slot pendingFees
    obtain ⟨e, c, r, hvJ⟩ := hjw.exists'
    rw [hvJ] at hju
    exact hju.of_withJ
  rw [hr] at h
  obtain ⟨e, c, r, hvJ⟩ := hj.exists'
  have hpend : v.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hvJ, withJ_storageWords, ← hX]
    rfl
  change stopS3 ctx apr false strat pendingFees expected borrowed gross false amount
    (v.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t at h
  rw [hpend] at h
  exact ⟨u, hjs, h⟩
end ParetoCreditVault.Audit.Verity.Source.Steps
