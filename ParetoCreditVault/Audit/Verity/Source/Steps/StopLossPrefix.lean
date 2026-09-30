import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossEntry
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo
set_option maxHeartbeats 2500000 in
theorem stopEpoch_loss_cash_prefix_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    ∃ u, Jrnl (stopNormalCashPrefixState s strat tok) u ∧
      stopS3 ctx apr false strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) 0
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) false
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
        (stopLossPreviewValue (stopNormalCashPrefixState s strat tok) strat tok loss).1
        (stopLossPreviewValue (stopNormalCashPrefixState s strat tok) strat tok loss).2 u = .success () t := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_loss_success hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_loss_cash_success
    (href_of_keep href (keep_withJ s e c r)) hiu hC hP hM h1
  rw [stopPreparationState_withJ] at hjv
  have hjv' := hjv.of_withJ
  have hk := (keep_stopPreparation hI).of_jrnl hjv'
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv', stopPreparationState_readSlot hI]
    exact hI.base.pb0
  have hstv : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    change wordToAddress _ = strat
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  have hcv : stratTok v strat IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  obtain ⟨w, hjw, h3⟩ := stopS2_loss_success (href_of_keep href hk) hiv hcv hstv h2
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ] at hjw h3
  rw [stopLossPreviewValue_withJ] at h3
  unfold stopNormalCashPrefixState
  exact ⟨w, hjw.of_withJ, h3⟩

set_option maxHeartbeats 2500000 in
theorem stopEpoch_loss_minted_prefix_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    ∃ u, Jrnl (stopNormalCashPrefixState s strat tok) u ∧
      stopS3 ctx apr false strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) 0
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) true
        0
        (stopLossPreviewValue (stopNormalCashPrefixState s strat tok) strat tok loss).1
        (stopLossPreviewValue (stopNormalCashPrefixState s strat tok) strat tok loss).2 u = .success () t := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_loss_success hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_loss_minted_success
    (href_of_keep href (keep_withJ s e c r)) hiu hC hP hM h1
  rw [stopPreparationState_withJ] at hjv
  have hjv' := hjv.of_withJ
  have hk := (keep_stopPreparation hI).of_jrnl hjv'
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv', stopPreparationState_readSlot hI]
    exact hI.base.pb0
  have hstv : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    change wordToAddress _ = strat
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  have hcv : stratTok v strat IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  obtain ⟨w, hjw, h3⟩ := stopS2_loss_success (href_of_keep href hk) hiv hcv hstv h2
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ] at hjw h3
  rw [stopLossPreviewValue_withJ] at h3
  unfold stopNormalCashPrefixState
  exact ⟨w, hjw.of_withJ, h3⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
