import ParetoCreditVault.Audit.Verity.Source.G2Loss
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0MintPrefix

/-! Nonzero APR0 principal: extend the actual generated loss-preview
composition, without changing the zero-loss summaries or generated bodies. -/
namespace ParetoCreditVault.Audit.Verity.Source.G2LossAPR0
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.Loss1Full
open Cdo Strategy Steps StepsCdo
set_option maxHeartbeats 3000000 in
theorem stopS1_apr0_cash_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (h : stopS1 ctx apr 0 loss false strat s = .success () t) :
    ∃ u, Jrnl (stopApr0PreparationState s strat tok) u ∧
      stopS2 ctx apr loss false strat 0
        (stopApr0PreparedValues s strat tok).2.1 (stopApr0PreparedValues s strat tok).2.2 0
        (stopApr0PreparedValues s strat tok).2.2 false (stopApr0PreparedValues s strat tok).2.2
        ((stopApr0PreparationState s strat tok).storageWords
          (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopApr0PreparationState
  generalize hX : skimState s tok = X
  generalize hY : stopPrepareApr0HopState X strat tok 0 = Y
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, pure_bind_c] at h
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
  cases hresolve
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
  have hm0 : minted = 0 := by
    have hur := (stopJrnl_readSlot hju IdleCDOEpochVariant.isInterestMinted.slot).trans
      (hzread IdleCDOEpochVariant.isInterestMinted.slot)
    exact hmv.trans (hur.trans hM)
  rw [hm0, hpend] at h
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false] at h
  rw [hX] at hj
  obtain ⟨e, c, r, hvJ⟩ := hj.exists'
  rw [hvJ, stopPrepareApr0HopState_withJ, hY] at hzu
  exact ⟨u, hzu.of_withJ, h⟩

set_option maxHeartbeats 3000000 in
theorem stopS1_apr0_minted_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (h : stopS1 ctx apr 0 loss false strat s = .success () t) :
    ∃ u, Jrnl (stopApr0PreparationState s strat tok) u ∧
      stopS2 ctx apr loss false strat 0
        (stopApr0PreparedValues s strat tok).2.1 (stopApr0PreparedValues s strat tok).2.2 0
        (stopApr0PreparedValues s strat tok).2.2 true 0
        ((stopApr0PreparationState s strat tok).storageWords
          (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopApr0PreparationState
  generalize hX : skimState s tok = X
  generalize hY : stopPrepareApr0HopState X strat tok 0 = Y
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, pure_bind_c] at h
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
  cases hresolve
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
theorem cash_allocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    PrefixAllocation (stopApr0PrefixState s strat tok) strat tok loss := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_loss_success hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_apr0_cash_loss_success
    (href_of_keep href (keep_withJ s e c r)) hiu hST hC hP hM h1
  rw [stopApr0PreparationState_withJ] at hjv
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
  have hcv : stratTok v strat IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hp := stopS2_explicitAllocation (href_of_keep href hk) hiv hcv hstv hL h2
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ, prefixAllocation_withJ] at hp
  simpa only [stopApr0PrefixState, stopApr0PreparedValues_withJ, withJ_storageWords] using hp

set_option maxHeartbeats 2500000 in
theorem minted_allocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    PrefixAllocation (stopApr0PrefixState s strat tok) strat tok loss := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_loss_success hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_apr0_minted_loss_success
    (href_of_keep href (keep_withJ s e c r)) hiu hST hC hP hM h1
  rw [stopApr0PreparationState_withJ] at hjv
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
  have hcv : stratTok v strat IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hp := stopS2_explicitAllocation (href_of_keep href hk) hiv hcv hstv hL h2
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ, prefixAllocation_withJ] at hp
  simpa only [stopApr0PrefixState, stopApr0PreparedValues_withJ, withJ_storageWords] using hp

/-- LOSS-1 (under A-INV-FACTS; zero override), with nonzero APR0
principal. Q and A are read at the actual post-preparation prefix. APR0
preparation may add net interest to Q; it is not replaced by entry principal.
The entry ledger identification is included separately. -/
theorem stopEpochWithDuration_allocation (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr duration loss : Uint256} {t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hprincipal : s.storageWords (.contractSlot (strategyOf s).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hloss : loss ≠ 0)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr 0 duration loss s = .success () t) :
    (Loss1Full.pendingBasis s (strategyOf s) (tokenOf s)).val =
      G2Loss.normalQ s + openAPR0Sum s ∧
    PrefixAllocation (stopApr0PrefixState s (strategyOf s) (tokenOf s))
      (strategyOf s) (tokenOf s) loss := by
  obtain ⟨u, hu, _⟩ := stopEpoch_duration_success ctx apr 0 duration loss s t h
  refine ⟨G2Loss.successful_stop_entry_ledger s hi hu, ?_⟩
  have hI := deployment_stopInv hi.deployment
  by_cases hm : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0
  · exact cash_allocation href hI hi.deployment.cdo.stratTok_eq
      hi.deployment.cdo.strat_cdo hprincipal hm hloss hu
  · exact minted_allocation href hI hi.deployment.cdo.stratTok_eq
      hi.deployment.cdo.strat_cdo hprincipal hm hloss hu

end ParetoCreditVault.Audit.Verity.Source.G2LossAPR0
