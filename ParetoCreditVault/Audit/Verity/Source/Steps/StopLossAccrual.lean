import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossFinish
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem stopLossPreviewValue_withJ (s : ContractState) e c r (strat tok : Address) (loss : Uint256) :
    stopLossPreviewValue (withJ s e c r) strat tok loss = stopLossPreviewValue s strat tok loss := rfl

set_option maxHeartbeats 1500000 in
theorem stopS2_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss pendingFees expected borrowed gross amount pending : Uint256}
    {mint : Bool} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopS2 ctx apr loss false strat 0 pendingFees expected borrowed gross mint amount pending
      PUnit.unit s = .success () t) :
    ∃ u, Jrnl (stopAccrualState s strat gross pendingFees) u ∧
      stopS3 ctx apr false strat pendingFees expected borrowed gross mint amount
        (stopLossPreviewValue (stopAccrualState s strat gross pendingFees) strat tok loss).1
        (stopLossPreviewValue (stopAccrualState s strat gross pendingFees) strat tok loss).2 u = .success () t := by
  unfold stopAccrualState
  generalize hX : managementAccruedState s strat = X
  have hz : decide ((0 : Uint256) > 1) = false := by decide
  simp only [stopS2, hz, Bool.and_false, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel ignored v haccrue
  cases ignored
  have hj := frame_jrnl (accrueManagementFee_value href hI.base.this_ne_strat
    hI.base.tok_ne_strat.symm hST haccrue)
  have hf := stop_accrue_frame (strat := strat) (tok := tok) (aa := aa) ctx s () v hI haccrue
  have hcv : stratTok v strat IdleCreditVault.idleCDO.slot = v.thisAddress := by
    rw [hf.1.this_eq]
    obtain ⟨e, c, r, hv⟩ := hj.exists'
    rw [hv]
    exact hC
  have hstv : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat :=
    (hf.1.addr_eq _).trans hST
  rw [hX] at hj
  peel wroteGross v1 hw1
  have hv1 := setStorage_inv hw1
  subst v1
  have hi1 := (stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
    IdleCDOEpochVariant.expectedEpochInterest.slot gross (by simp [stopKeep]) (by decide) v hf.2).2
  peel wroteFees v2 hw2
  have hv2 := setStorage_inv hw2
  subst v2
  have hi2 := (stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
    IdleCDOEpochVariant.pendingWithdrawFees.slot pendingFees (by simp [stopKeep]) (by decide)
    (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot gross) hi1).2
  peel result u hpreview
  obtain ⟨hr, hju⟩ := stopLossPreview_success
    (by change RefinesPareto ctx v.thisAddress strat tok; rw [hf.1.this_eq]; exact href) hi2
    (by simpa [stratTok, ContractState.writeSlot] using hcv)
    (by exact hstv) hpreview
  have hjw := (hj.write IdleCDOEpochVariant.expectedEpochInterest.slot gross).write
    IdleCDOEpochVariant.pendingWithdrawFees.slot pendingFees
  obtain ⟨e, c, r, hvJ⟩ := hjw.exists'
  rw [hvJ] at hju hr
  rw [stopLossPreviewValue_withJ] at hr
  rw [hr] at h
  exact ⟨u, hju.of_withJ, h⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
