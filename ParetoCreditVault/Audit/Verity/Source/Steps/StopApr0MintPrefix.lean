import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Prefix
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

set_option maxHeartbeats 3000000 in
theorem stopS1_apr0_minted_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (h : stopS1 ctx apr 0 0 false strat pendingFees s = .success () t) :
    ∃ u, Jrnl (stopApr0PreparationState s strat tok) u ∧
      stopS2 ctx apr 0 false strat 0
        (stopApr0PreparedValues s strat tok).2.1 (stopApr0PreparedValues s strat tok).2.2 0
        (stopApr0PreparedValues s strat tok).2.2 true 0
        ((stopApr0PreparationState s strat tok).storageWords
          (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopApr0PreparationState
  generalize hX : skimState s tok = X
  generalize hY : stopPrepareApr0HopState X strat tok 0 = Y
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
  have hp : v.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]
    exact hP
  have hvread (n : Nat) : v.readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hj n).trans (stopSkim_readSlot hI n)
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success 0 v hf.2.base.pb0] at hresolve
  obtain ⟨hresolved, hw⟩ := ContractResult.success.inj hresolve
  subst resolved
  subst w
  have h0gt : decide ((0 : Uint256) > 1) = false := by decide
  simp only [h0gt, Bool.and_false, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel isProg2 w2 hprog2
  obtain ⟨hisProg2, hw2⟩ := getStorage_inv hprog2
  subst isProg2
  subst w2
  rw [hf.2.base.pb0] at h
  simp only [bne_self_eq_false] at h
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat 0 >>= _) v = .success () t at h
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareApr0Hop_success (href_of_keep href hk) hf.2 hc
    ((hf.1.addr_eq _).trans hST) hp hprepare
  have hfp := stop_prepare_frame ctx 0 strat ⟨v, hf.2, hf.2.base.strat_eq.symm⟩ v result z hf.2 hprepare
  have hzread (n : Nat) : z.readSlot n = s.readSlot n :=
    ((stopJrnl_readSlot hjp n).trans (stopPrepareApr0Hop_readSlot 0 hf.2.base.this_ne_strat n)).trans (hvread n)
  have hresult : result = ((stopApr0PreparedValues s strat tok).2.2,
      (stopApr0PreparedValues s strat tok).2.1) := by
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ, stopPrepareApr0HopValues_withJ] at hr
    exact hr
  rw [hresult] at h
  peel pending u hpending
  obtain ⟨hvpend, hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  have hzu : Jrnl (stopPrepareApr0HopState v strat tok 0) u := by
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ] at hju
    exact hju.of_withJ
  have hpend : pending = (stopApr0PreparationState s strat tok).storageWords
      (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hvpend]
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ, withJ_storageWords]
    obtain ⟨e1, c1, r1, hvJ⟩ := hj.exists'
    rw [hvJ, stopPrepareApr0HopState_withJ, withJ_storageWords]
    rfl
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
  rw [hvJ, stopPrepareApr0HopState_withJ, hY] at hzu
  exact ⟨u, hzu.of_withJ, h⟩
set_option maxHeartbeats 2500000 in
theorem stopEpoch_apr0_minted_prefix_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :
    ∃ u, Jrnl (stopApr0PrefixState s strat tok) u ∧
      stopS3 ctx apr false strat (stopApr0PreparedValues s strat tok).2.1
        (stopApr0PreparedValues s strat tok).2.2 0 (stopApr0PreparedValues s strat tok).2.2 true
        0
        ((stopApr0PreparationState s strat tok).storageWords
          (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_normal_success hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_apr0_minted_success
    (href_of_keep href (keep_withJ s e c r)) hiu hST hC hP hM h1
  simp only [stopApr0PreparationState_withJ, stopApr0PreparedValues_withJ, withJ_storageWords] at hjv h2
  have hjv' := hjv.of_withJ
  have hk := (keep_stopApr0Preparation hI).of_jrnl hjv'
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv', stopApr0PreparationState_readSlot hI]
    exact hI.base.pb0
  have hstv : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    change wordToAddress _ = strat
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  obtain ⟨w, hjw, h3⟩ := stopS2_minted_noLoss_success (href_of_keep href hk) hiv hstv h2
  have hpend : v.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      (stopApr0PreparationState s strat tok).storageWords
        (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
    rw [hv, withJ_storageWords]
  rw [hpend] at h3
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ] at hjw
  exact ⟨w, hjw.of_withJ, h3⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
