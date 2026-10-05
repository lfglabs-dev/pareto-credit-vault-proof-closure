import ParetoCreditVault.Audit.Verity.Source.G2LossAPR0
import ParetoCreditVault.Audit.Verity.Source.G2LossOverride

/-! Simultaneous nonzero APR0 principal and fixed override, on the actual
post-preparation loss preview. The original specification is unchanged. -/
namespace ParetoCreditVault.Audit.Verity.Source.G2LossCombined
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.Loss1Full
open Cdo Strategy Steps StepsCdo

def preparation (s : ContractState) (strat tok : Address) (interest : Uint256) : ContractState :=
  stopPrepareApr0HopState (skimState s tok) strat tok interest

def prepared (s : ContractState) (strat tok : Address) (interest : Uint256) : Uint256 × Uint256 × Uint256 :=
  stopPrepareApr0HopValues (skimState s tok) strat tok interest

theorem preparation_withJ (s : ContractState) e c r (strat tok : Address) (interest : Uint256) :
    preparation (withJ s e c r) strat tok interest = withJ (preparation s strat tok interest) e c r := by
  unfold preparation
  rw [skimState_withJ, stopPrepareApr0HopState_withJ]

theorem prepared_withJ (s : ContractState) e c r (strat tok : Address) (interest : Uint256) :
    prepared (withJ s e c r) strat tok interest = prepared s strat tok interest := by
  unfold prepared
  rw [skimState_withJ, stopPrepareApr0HopValues_withJ]

theorem keep_preparation {strat tok aa : Address} {s : ContractState}
    (interest : Uint256) (hI : StopInv strat tok aa s) : AddrKeep s (preparation s strat tok interest) := by
  have hs := keep_stopSkim hI
  have his : StopInv strat tok aa (skimState s tok) :=
    stopInv_of_keep hI hs ((stopSkim_readSlot hI pbSlot).trans hI.base.pb0)
  unfold preparation
  exact hs.trans (keep_stopPrepareApr0Hop interest his)

theorem preparation_readSlot {strat tok aa : Address} {s : ContractState}
    (interest : Uint256) (hI : StopInv strat tok aa s) (n : Nat) :
    (preparation s strat tok interest).readSlot n = s.readSlot n := by
  unfold preparation
  rw [stopPrepareApr0Hop_readSlot interest (by rw [(keep_stopSkim hI).this_eq]; exact hI.base.this_ne_strat)]
  exact stopSkim_readSlot hI n

def combinedPrefix (s : ContractState) (strat tok : Address) (interest : Uint256) : ContractState :=
  stopAccrualState (preparation s strat tok interest) strat
    (prepared s strat tok interest).2.2 (prepared s strat tok interest).2.1

set_option maxHeartbeats 3000000 in
theorem stopS1_cash_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr interest loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (h : stopS1 ctx apr interest loss false strat s = .success () t) :
    ∃ u, Jrnl (preparation s strat tok interest) u ∧
      stopS2 ctx apr loss false strat interest
        (prepared s strat tok interest).2.1 (prepared s strat tok interest).2.2 0
        (prepared s strat tok interest).2.2 false (prepared s strat tok interest).2.2
        ((preparation s strat tok interest).storageWords
          (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold preparation
  generalize hX : skimState s tok = X
  generalize hY : stopPrepareApr0HopState X strat tok interest = Y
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
  rw [stopEpoch_resolveInterest_success interest v hf.2.base.pb0] at hresolve
  cases hresolve
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareApr0Hop_success (href_of_keep href hk) hf.2 hc
    ((hf.1.addr_eq _).trans hST) hp hprepare
  have hfp := stop_prepare_frame ctx interest strat ⟨v, hf.2, hf.2.base.strat_eq.symm⟩ v result z hf.2 hprepare
  have hzread (n : Nat) : z.readSlot n = s.readSlot n :=
    ((stopJrnl_readSlot hjp n).trans (stopPrepareApr0Hop_readSlot interest hf.2.base.this_ne_strat n)).trans (hvread n)
  have hresult : result = ((prepared s strat tok interest).2.2,
      (prepared s strat tok interest).2.1) := by
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ, stopPrepareApr0HopValues_withJ] at hr
    exact hr
  rw [hresult] at h
  peel pending u hpending
  obtain ⟨hvpend, hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  have hzu : Jrnl (stopPrepareApr0HopState v strat tok interest) u := by
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ] at hju
    exact hju.of_withJ
  have hpend : pending = (preparation s strat tok interest).storageWords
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
theorem stopS1_minted_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr interest loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (h : stopS1 ctx apr interest loss false strat s = .success () t) :
    ∃ u, Jrnl (preparation s strat tok interest) u ∧
      stopS2 ctx apr loss false strat interest
        (prepared s strat tok interest).2.1 (prepared s strat tok interest).2.2 0
        (prepared s strat tok interest).2.2 true 0
        ((preparation s strat tok interest).storageWords
          (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold preparation
  generalize hX : skimState s tok = X
  generalize hY : stopPrepareApr0HopState X strat tok interest = Y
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
  rw [stopEpoch_resolveInterest_success interest v hf.2.base.pb0] at hresolve
  cases hresolve
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareApr0Hop_success (href_of_keep href hk) hf.2 hc
    ((hf.1.addr_eq _).trans hST) hp hprepare
  have hfp := stop_prepare_frame ctx interest strat ⟨v, hf.2, hf.2.base.strat_eq.symm⟩ v result z hf.2 hprepare
  have hzread (n : Nat) : z.readSlot n = s.readSlot n :=
    ((stopJrnl_readSlot hjp n).trans (stopPrepareApr0Hop_readSlot interest hf.2.base.this_ne_strat n)).trans (hvread n)
  have hresult : result = ((prepared s strat tok interest).2.2,
      (prepared s strat tok interest).2.1) := by
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ, stopPrepareApr0HopValues_withJ] at hr
    exact hr
  rw [hresult] at h
  peel pending u hpending
  obtain ⟨hvpend, hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  have hzu : Jrnl (stopPrepareApr0HopState v strat tok interest) u := by
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ] at hju
    exact hju.of_withJ
  have hpend : pending = (preparation s strat tok interest).storageWords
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
    {strat tok aa : Address} {interest loss : Uint256} {s t : ContractState}
    (hoverride : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx 0 interest loss s = .success () t) :
    PrefixAllocation (combinedPrefix s strat tok interest) strat tok loss := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := G2LossOverride.stopS0_override_loss_success hoverride hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_cash_loss_success
    (href_of_keep href (keep_withJ s e c r)) hiu hST hC hP hM h1
  rw [preparation_withJ] at hjv
  have hjv' := hjv.of_withJ
  have hk := (keep_preparation interest hI).of_jrnl hjv'
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv', preparation_readSlot interest hI]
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
  have hp := G2LossOverride.stopS2_allocation (href_of_keep href hk) hiv hcv hstv hL h2
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ, prefixAllocation_withJ] at hp
  simpa only [combinedPrefix, prepared_withJ, withJ_storageWords] using hp

set_option maxHeartbeats 2500000 in
theorem minted_allocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest loss : Uint256} {s t : ContractState}
    (hoverride : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx 0 interest loss s = .success () t) :
    PrefixAllocation (combinedPrefix s strat tok interest) strat tok loss := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := G2LossOverride.stopS0_override_loss_success hoverride hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_minted_loss_success
    (href_of_keep href (keep_withJ s e c r)) hiu hST hC hP hM h1
  rw [preparation_withJ] at hjv
  have hjv' := hjv.of_withJ
  have hk := (keep_preparation interest hI).of_jrnl hjv'
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv', preparation_readSlot interest hI]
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
  have hp := G2LossOverride.stopS2_allocation (href_of_keep href hk) hiv hcv hstv hL h2
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ, prefixAllocation_withJ] at hp
  simpa only [combinedPrefix, prepared_withJ, withJ_storageWords] using hp


/-- Both requested nonzero features together; actual generated Q/A after
APR0 preparation and the cash/minted cap branch. -/
theorem stopEpochWithDuration_allocation (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr interest duration loss : Uint256} {t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hprincipal : s.storageWords (.contractSlot (strategyOf s).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hoverride : interest > 1) (hloss : loss ≠ 0)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) :
    PrefixAllocation (combinedPrefix s (strategyOf s) (tokenOf s) interest)
      (strategyOf s) (tokenOf s) loss := by
  have hz := (G2Loss.fixed_override_guard s hi hoverride h).2
  subst apr
  obtain ⟨u, hu, _⟩ := stopEpoch_duration_success ctx 0 interest duration loss s t h
  have hI := deployment_stopInv hi.deployment
  by_cases hm : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0
  · exact cash_allocation hoverride href hI hi.deployment.cdo.stratTok_eq
      hi.deployment.cdo.strat_cdo hprincipal hm hloss hu
  · exact minted_allocation hoverride href hI hi.deployment.cdo.stratTok_eq
      hi.deployment.cdo.strat_cdo hprincipal hm hloss hu

end ParetoCreditVault.Audit.Verity.Source.G2LossCombined
