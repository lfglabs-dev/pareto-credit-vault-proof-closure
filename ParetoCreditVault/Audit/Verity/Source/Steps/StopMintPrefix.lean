import ParetoCreditVault.Audit.Verity.Source.Steps.StopNormal
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo
set_option maxHeartbeats 3000000 in
theorem stopS1_normal_minted_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (h : stopS1 ctx apr 0 0 false strat pendingFees s = .success () t) :
    ∃ u, Jrnl (stopPreparationState s strat tok) u ∧
      stopS2 ctx apr 0 false strat 0 (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) 0
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) true
        0
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopPreparationState
  generalize hX : skimState s tok = X
  generalize hY : stopPrepareEmptyState X strat = Y
  have hne0 : ((0 : Uint256) != 0) = false := by decide
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, hne0, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel ignored v hskim
  have hj := stopSkim_success href hI hskim
  have hf := stop_skim_frame (strat := strat) (tok := tok) (aa := aa) ctx s ignored v hI hskim
  have hk := (keep_stopSkim hI).of_jrnl hj
  have hc : stratTok v strat IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hp : v.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 := by
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]
    exact hP
  have hvread (n : Nat) : v.readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hj n).trans (stopSkim_readSlot hI n)
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success 0 v hf.2.base.pb0] at hresolve
  cases hresolve
  have h0gt : decide ((0 : Uint256) > 1) = false := by decide
  simp only [h0gt, Bool.and_false, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel isProg2 w2 hprog2
  obtain ⟨hprogv, hprogs⟩ := getStorage_inv hprog2
  subst w2
  subst isProg2
  rw [hf.2.base.pb0] at h
  simp only [bne_self_eq_false] at h
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat 0 >>= _) v = .success () t at h
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareEmptyHop_success (href_of_keep href hk) hf.2 hc hp hprepare
  have hfp := stop_prepare_frame ctx 0 strat ⟨v, hf.2, hf.2.base.strat_eq.symm⟩ v result z hf.2 hprepare
  have hzread (n : Nat) : z.readSlot n = s.readSlot n :=
    ((stopJrnl_readSlot hjp n).trans (stopPrepareEmpty_readSlot hf.2.base.this_ne_strat n)).trans (hvread n)
  have hresult : result = (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot,
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
    have hgt : ¬ (0 : Uint256) > 1 := by decide
    simpa only [if_neg hgt, hvread] using hr
  rw [hresult] at h
  peel pending u hpending
  obtain ⟨hvpend, hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  have hzu : Jrnl (stopPrepareEmptyState v strat) u := by
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ] at hju
    exact hju.of_withJ
  have hpend : pending = s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hvpend]
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ, withJ_storageWords, stopPrepareEmpty_stratSlot hf.2.base.this_ne_strat]
    obtain ⟨e1, c1, r1, hvJ⟩ := hj.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]
  simp only [Bool.false_eq_true, if_false] at h
  peel minted u1 hminted
  obtain ⟨hmv, hu1⟩ := getStorage_inv hminted
  subst u1
  have hur := (stopJrnl_readSlot hju IdleCDOEpochVariant.isInterestMinted.slot).trans
    (hzread IdleCDOEpochVariant.isInterestMinted.slot)
  have hmv' : minted = s.readSlot IdleCDOEpochVariant.isInterestMinted.slot := hmv.trans hur
  have hmtrue : (minted != 0) = true := by
    simp only [bne_iff_ne]
    rw [hmv']
    exact hM
  rw [hmtrue, hpend] at h
  simp only [beq_self_eq_true, Bool.and_true, if_true] at h
  rw [hX] at hj
  obtain ⟨e, c, r, hvJ⟩ := hj.exists'
  rw [hvJ, stopPrepareEmptyState_withJ, hY] at hzu
  exact ⟨u, hzu.of_withJ, h⟩


set_option maxHeartbeats 2000000 in
theorem stopS2_minted_noLoss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross amount pending : Uint256}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopS2 ctx apr 0 false strat 0 pendingFees expected borrowed gross true amount pending
      PUnit.unit s = .success () t) :
    ∃ u, Jrnl (stopAccrualState s strat gross pendingFees) u ∧
      stopS3 ctx apr false strat pendingFees expected borrowed gross true amount
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t := by
  unfold stopAccrualState
  generalize hX : managementAccruedState s strat = X
  simp only [stopS2, pure_bind_c] at h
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
  change stopS3 ctx apr false strat pendingFees expected borrowed gross true amount
    (v.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t at h
  rw [hpend] at h
  exact ⟨u, hjs, h⟩

set_option maxHeartbeats 2500000 in
theorem stopEpoch_normal_minted_prefix_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :
    ∃ u, Jrnl (stopNormalCashPrefixState s strat tok) u ∧
      stopS3 ctx apr false strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) 0
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) true
        0
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_normal_success hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_normal_minted_success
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
  obtain ⟨w, hjw, h3⟩ := stopS2_minted_noLoss_success (href_of_keep href hk) hiv hstv h2
  have hread (n : Nat) : v.readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hjv' n).trans (stopPreparationState_readSlot hI n)
  have hpend : v.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
    rw [hv, withJ_storageWords]
    exact stopPreparationState_stratSlot hI _
  rw [hpend] at h3
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ] at hjw
  unfold stopNormalCashPrefixState
  exact ⟨w, hjw.of_withJ, h3⟩


end ParetoCreditVault.Audit.Verity.Source.Steps
