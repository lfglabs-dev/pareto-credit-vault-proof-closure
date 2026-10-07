import ParetoCreditVault.Audit.Verity.Source.G2Loss
import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideMintPrefix

/-! Fixed APR override: actual allocation on cash and minted generated paths.
The minted cap check is executed and its journal-only frame is reused. -/
namespace ParetoCreditVault.Audit.Verity.Source.G2LossOverride
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.Loss1Full
open Cdo Strategy Steps StepsCdo
set_option maxHeartbeats 2000000 in
theorem stopS0_override_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest loss : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (hI : StopInv strat tok aa s)
    (h : stopS0 ctx 0 interest loss s = .success () t) :
    ∃ u, Jrnl s u ∧ stopS1 ctx 0 interest loss false strat u = .success () t := by
  unfold stopS0 at h
  peel auth s1 hauth
  obtain ⟨rd, hs1⟩ := stopEpoch_authorize_state _ _ hauth
  subst s1
  peel mode s2 hmode
  rw [stopEpoch_mode_success {s with returndata := rd} hI.base.pb0] at hmode
  cases hmode
  gaddrK strategy hstrat
  have hst : strategy = strat := hstrat.trans hI.base.strat_eq
  subst strategy
  peel pendingFees s3 hfees
  obtain ⟨-, hs3⟩ := getStorage_inv hfees
  subst s3
  peel running s4 hrunning
  obtain ⟨-, hs4⟩ := getStorage_inv hrunning
  subst s4
  peel now s5 hnow
  obtain ⟨-, hs5⟩ := blockTimestamp_inv hnow
  subst s5
  peel endDate s6 hendDate
  obtain ⟨-, hs6⟩ := getStorage_inv hendDate
  subst s6
  split at h
  · exact absurd h revertCustomError_not_success
  · peel pending u hpending
    have hne : {s with returndata := rd}.thisAddress ≠
        {s with returndata := rd}.readAddrSlot IdleCDOEpochVariant.strategy.slot := by
      change s.thisAddress ≠ s.readAddrSlot strategySlot
      rw [hI.base.strat_eq]
      exact hI.base.this_ne_strat
    obtain ⟨-, hu⟩ := stopEpoch_pendingInstant_success _ _ _ hne hpending
    peel checked v hchecked
    cases checked
    obtain ⟨-, hv⟩ := stopEpoch_checkNotAllowed_success _ _ _ hchecked
    subst v
    have hne : interest ≠ 1 := by
      intro he
      rw [he] at hi
      exact (by decide : ¬ (1 : Uint256) > 1) hi
    have hz : (interest == 1) = false := beq_eq_false_iff_ne.mpr hne
    simp only [hz, Bool.false_eq_true, pure_bind_c] at h
    peel checkedOverride w hoverride
    obtain ⟨-, hw⟩ := stopEpoch_checkNotAllowed_success _ _ _ hoverride
    subst w
    simp only [if_false] at h
    refine ⟨u, ?_, ?_⟩
    · rw [hu]
      rfl
    · change stopS1 ctx 0 interest loss false (s.readAddrSlot strategySlot) u = .success () t at h
      rw [hI.base.strat_eq] at h
      exact h

set_option maxHeartbeats 3000000 in
theorem stopS1_override_cash_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest loss : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (h : stopS1 ctx 0 interest loss false strat s = .success () t) :
    ∃ u, Jrnl (stopPreparationState s strat tok) u ∧
      stopS2 ctx 0 loss false strat interest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        interest 0 interest false interest
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopPreparationState
  generalize hX : skimState s tok = X
  generalize hY : stopPrepareEmptyState X strat = Y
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
  have hp : v.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 := by
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]
    exact hP
  have hvread (n : Nat) : v.readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hj n).trans (stopSkim_readSlot hI n)
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success interest v hf.2.base.pb0] at hresolve
  cases hresolve
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareEmptyHop_success (href_of_keep href hk) hf.2 hc hp hprepare
  have hfp := stop_prepare_frame ctx interest strat ⟨v, hf.2, hf.2.base.strat_eq.symm⟩ v result z hf.2 hprepare
  have hzread (n : Nat) : z.readSlot n = s.readSlot n :=
    ((stopJrnl_readSlot hjp n).trans (stopPrepareEmpty_readSlot hf.2.base.this_ne_strat n)).trans (hvread n)
  have hresult : result = (interest, s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
    simpa only [if_pos hi, hvread] using hr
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
  have hm0 : minted = 0 := by
    have hur := (stopJrnl_readSlot hju IdleCDOEpochVariant.isInterestMinted.slot).trans
      (hzread IdleCDOEpochVariant.isInterestMinted.slot)
    exact hmv.trans (hur.trans hM)
  rw [hm0, hpend] at h
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false] at h
  rw [hX] at hj
  obtain ⟨e, c, r, hvJ⟩ := hj.exists'
  rw [hvJ, stopPrepareEmptyState_withJ, hY] at hzu
  exact ⟨u, hzu.of_withJ, h⟩


set_option maxHeartbeats 3000000 in
theorem stopS1_override_minted_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest loss : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (h : stopS1 ctx 0 interest loss false strat s = .success () t) :
    ∃ u, Jrnl (stopPreparationState s strat tok) u ∧
      stopS2 ctx 0 loss false strat interest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        interest 0 interest true 0
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopPreparationState
  generalize hX : skimState s tok = X
  generalize hY : stopPrepareEmptyState X strat = Y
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
  have hp : v.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 := by
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]
    exact hP
  have hvread (n : Nat) : v.readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hj n).trans (stopSkim_readSlot hI n)
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success interest v hf.2.base.pb0] at hresolve
  cases hresolve
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareEmptyHop_success (href_of_keep href hk) hf.2 hc hp hprepare
  have hfp := stop_prepare_frame ctx interest strat ⟨v, hf.2, hf.2.base.strat_eq.symm⟩ v result z hf.2 hprepare
  have hzread (n : Nat) : z.readSlot n = s.readSlot n :=
    ((stopJrnl_readSlot hjp n).trans (stopPrepareEmpty_readSlot hf.2.base.this_ne_strat n)).trans (hvread n)
  have hresult : result = (interest, s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
    simpa only [if_pos hi, hvread] using hr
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



/-- General loss-input factorization of the generated mint cap prefix. -/
theorem stopS2_cap_factor (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (apr interest loss pendingFees expected borrowed gross amount pending : Uint256)
    (mint : Bool) :
    stopS2 ctx apr loss false strat interest pendingFees expected borrowed gross mint amount pending PUnit.unit =
      ((if mint && decide (interest > 1) then stopMintCap ctx strat pendingFees gross else (Pure.pure () : Contract Unit)) >>= fun _ =>
        stopS2 ctx apr loss false strat 0 pendingFees expected borrowed gross mint amount pending PUnit.unit) := by
  have h0 : decide ((0 : Uint256) > 1) = false := by decide
  simp only [stopS2, stopMintCap, h0, Bool.and_false, Bool.false_eq_true,
    if_false, pure_bind_c, bind_assoc_c, ite_bind_c]

/-- Loss allocation after any cash or minted cap branch. -/
theorem stopS2_allocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr interest loss pendingFees expected borrowed gross amount pending : Uint256}
    {mint : Bool} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hL : loss ≠ 0)
    (h : stopS2 ctx apr loss false strat interest pendingFees expected borrowed gross mint amount pending
      PUnit.unit s = .success () t) :
    PrefixAllocation (stopAccrualState s strat gross pendingFees) strat tok loss := by
  rw [stopS2_cap_factor] at h
  peel cap u hcap
  cases cap
  have hj : Jrnl s u := by
    split at hcap
    · exact stopMintCap_success href hI hST hcap
    · obtain ⟨_, rfl⟩ := pure_success.mp hcap
      exact Jrnl.refl s
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  subst u
  have hiv := stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  have hp := stopS2_explicitAllocation
    (href_of_keep href (keep_withJ s e c r)) hiv hC hST hL h
  rw [stopAccrualState_withJ, prefixAllocation_withJ] at hp
  exact hp

set_option maxHeartbeats 2500000 in
theorem cash_allocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest loss : Uint256} {s t : ContractState}
    (hoverride : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx 0 interest loss s = .success () t) :
    PrefixAllocation (stopOverridePrefixState s strat tok interest) strat tok loss := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_override_loss_success hoverride hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_override_cash_loss_success
    hoverride (href_of_keep href (keep_withJ s e c r)) hiu hC hP hM h1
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
  have hp := stopS2_allocation (href_of_keep href hk) hiv hcv hstv hL h2
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ, prefixAllocation_withJ] at hp
  simpa only [stopOverridePrefixState, withJ, ContractState.readSlot, ContractState.storage] using hp

set_option maxHeartbeats 2500000 in
theorem minted_allocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest loss : Uint256} {s t : ContractState}
    (hoverride : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx 0 interest loss s = .success () t) :
    PrefixAllocation (stopOverridePrefixState s strat tok interest) strat tok loss := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_override_loss_success hoverride hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_override_minted_loss_success
    hoverride (href_of_keep href (keep_withJ s e c r)) hiu hC hP hM h1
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
  have hp := stopS2_allocation (href_of_keep href hk) hiv hcv hstv hL h2
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ, prefixAllocation_withJ] at hp
  simpa only [stopOverridePrefixState, withJ, ContractState.readSlot, ContractState.storage] using hp

/-- LOSS-1 (under A-INV-FACTS; zero APR0 principal), fixed override >1.
The zero next APR premise follows from the generated guard. -/
theorem stopEpochWithDuration_allocation (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr interest duration loss : Uint256} {t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hprincipal : s.storageWords (.contractSlot (strategyOf s).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hoverride : interest > 1) (hloss : loss ≠ 0)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) :
    PrefixAllocation (stopOverridePrefixState s (strategyOf s) (tokenOf s) interest)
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

end ParetoCreditVault.Audit.Verity.Source.G2LossOverride
