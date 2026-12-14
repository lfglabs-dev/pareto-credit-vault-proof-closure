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
    {strat tok aa : Address} {apr interest loss : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (hI : StopInv strat tok aa s)
    (h : stopS0 ctx apr interest loss s = .success () t) :
    ∃ u, Jrnl s u ∧
      stopS1 ctx apr interest loss false strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) u = .success () t := by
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
  obtain ⟨hpf, hs3⟩ := getStorage_inv hfees
  subst s3
  subst pendingFees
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
    have hne1 : interest ≠ 1 := by
      intro he
      rw [he] at hi
      exact (by decide : ¬ (1 : Uint256) > 1) hi
    have hz : (interest == 1) = false := beq_eq_false_iff_ne.mpr hne1
    simp only [hz, hi, if_true, Bool.false_eq_true, pure_bind_c] at h
    peel sf u1 hsf
    obtain ⟨-, c1, r1, hu1⟩ := stopEpoch_isSingleTrancheFixedRate_success _ u u1 sf (by rw [hu]; exact hne) hsf
    subst u1
    split at h
    · peel exp u2 hexp
      obtain ⟨-, hu2⟩ := getStorage_inv hexp
      subst u2
      split at h
      · peel rev u3 hrev
        exact absurd hrev revertCustomError_not_success
      · peel cur u3 hcur
        obtain ⟨-, hu3⟩ := stopEpoch_getUnscaledApr_success _ _ u3 cur (by rw [hu]; exact hne) hcur
        subst u3
        peel checkedOverride w hoverride
        obtain ⟨-, hw⟩ := stopEpoch_checkNotAllowed_success _ _ _ hoverride
        subst w
        refine ⟨{ withCallsRd u c1 r1 with returndata := [] }, ?_, ?_⟩
        · rw [hu]; rfl
        · change stopS1 ctx apr interest loss false (s.readAddrSlot strategySlot)
            (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
            { withCallsRd u c1 r1 with returndata := [] } = .success () t at h
          rw [hI.base.strat_eq] at h
          exact h
    · split at h
      · peel rev u2 hrev
        exact absurd hrev revertCustomError_not_success
      · peel cur u2 hcur
        obtain ⟨-, hu2⟩ := stopEpoch_getUnscaledApr_success _ _ u2 cur (by rw [hu]; exact hne) hcur
        subst u2
        peel checkedOverride w hoverride
        obtain ⟨-, hw⟩ := stopEpoch_checkNotAllowed_success _ _ _ hoverride
        subst w
        refine ⟨{ withCallsRd u c1 r1 with returndata := [] }, ?_, ?_⟩
        · rw [hu]; rfl
        · change stopS1 ctx apr interest loss false (s.readAddrSlot strategySlot)
            (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
            { withCallsRd u c1 r1 with returndata := [] } = .success () t at h
          rw [hI.base.strat_eq] at h
          exact h

theorem stopS1_override_loss_false {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr interest loss pendingFees : Uint256} {s t : ContractState}
    (hi : interest > 1) (hL : loss ≠ 0)
    (_href : RefinesPareto ctx s.thisAddress strat tok) (_hI : StopInv strat tok aa s)
    (h : stopS1 ctx apr interest loss false strat pendingFees s = .success () t) : False := by
  have hlb : (loss != 0) = true := bne_iff_ne.mpr hL
  have hine0 : interest ≠ 0 := by
    intro he
    rw [he] at hi
    exact (by decide : ¬ (0 : Uint256) > 1) hi
  have hib : (interest != 0) = true := bne_iff_ne.mpr hine0
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, hlb, if_true, pure_bind_c] at h
  peel ignored v hskim
  simp only [hib, IdleCDOEpochVariant._checkNotAllowed, if_true, pure_bind_c] at h
  peel rev w1 hrev
  exact revertCustomError_not_success hrev

set_option maxHeartbeats 3000000 in
theorem stopS1_override_cash_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest loss : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (_hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (_hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (_hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (h : stopS1 ctx 0 interest loss false strat
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) s = .success () t) :
    ∃ u, Jrnl (stopPreparationState s strat tok) u ∧
      stopS2 ctx 0 loss false strat interest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        interest 0 interest false interest
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t :=
  False.elim (stopS1_override_loss_false hi hL href hI h)


set_option maxHeartbeats 3000000 in
theorem stopS1_override_minted_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest loss : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (_hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (_hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (_hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (h : stopS1 ctx 0 interest loss false strat
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) s = .success () t) :
    ∃ u, Jrnl (stopPreparationState s strat tok) u ∧
      stopS2 ctx 0 loss false strat interest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        interest 0 interest true 0
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t :=
  False.elim (stopS1_override_loss_false hi hL href hI h)



/-- General loss-input factorization of `stopS2` (the unified maxApr cap now runs in `stopS1`). -/
theorem stopS2_cap_factor (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (apr interest loss pendingFees expected borrowed gross amount pending : Uint256)
    (mint : Bool) :
    stopS2 ctx apr loss false strat interest pendingFees expected borrowed gross mint amount pending PUnit.unit =
      stopS2 ctx apr loss false strat 0 pendingFees expected borrowed gross mint amount pending PUnit.unit := rfl

/-- Loss allocation after `stopS2`. -/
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
  exact stopS2_explicitAllocation href hI hC hST hL h

set_option maxHeartbeats 2500000 in
theorem cash_allocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest loss : Uint256} {s t : ContractState}
    (hoverride : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (_hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (_hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (_hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (_hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx 0 interest loss s = .success () t) :
    PrefixAllocation (stopOverridePrefixState s strat tok interest) strat tok loss := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_override_loss_success hoverride hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  exact False.elim (stopS1_override_loss_false hoverride hL
    (href_of_keep href (keep_withJ s e c r)) hiu h1)

set_option maxHeartbeats 2500000 in
theorem minted_allocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest loss : Uint256} {s t : ContractState}
    (hoverride : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (_hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (_hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (_hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (_hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx 0 interest loss s = .success () t) :
    PrefixAllocation (stopOverridePrefixState s strat tok interest) strat tok loss := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_override_loss_success hoverride hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  exact False.elim (stopS1_override_loss_false hoverride hL
    (href_of_keep href (keep_withJ s e c r)) hiu h1)

/-- LOSS-1 (under A-INV-FACTS; zero APR0 principal), fixed override >1.
Fixed interest override (`interest > 1`) combined with registered loss (`loss ≠ 0`)
is rejected by `_checkNotAllowed (_interest0 != 0)` in `_stopEpoch`. -/
theorem stopEpochWithDuration_override_loss_reverts (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr interest duration loss : Uint256} {t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hoverride : interest > 1) (hloss : loss ≠ 0) :
    IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s ≠ .success () t := by
  intro h
  obtain ⟨u, hu, _⟩ := stopEpoch_duration_success ctx apr interest duration loss s t h
  have hI := deployment_stopInv hi.deployment
  rw [stopEpoch_segments] at hu
  obtain ⟨w, hjw, h1⟩ := stopS0_override_loss_success hoverride hI hu
  obtain ⟨e, c, r, hw⟩ := hjw.exists'
  subst w
  have hiw : StopInv (strategyOf s) (tokenOf s) (aaOf s) (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  exact stopS1_override_loss_false hoverride hloss (href_of_keep href (keep_withJ s e c r)) hiw h1

theorem stopEpochWithDuration_allocation (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr interest duration loss : Uint256} {t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (_hprincipal : s.storageWords (.contractSlot (strategyOf s).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hoverride : interest > 1) (hloss : loss ≠ 0)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) :
    PrefixAllocation (stopOverridePrefixState s (strategyOf s) (tokenOf s) interest)
      (strategyOf s) (tokenOf s) loss :=
  False.elim (stopEpochWithDuration_override_loss_reverts s hi href hoverride hloss h)

end ParetoCreditVault.Audit.Verity.Source.G2LossOverride
