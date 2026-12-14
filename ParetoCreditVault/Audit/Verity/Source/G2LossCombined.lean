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
  stopPrepareApr0HopState (lossSkimState s tok) strat tok interest

def prepared (s : ContractState) (strat tok : Address) (interest : Uint256) : Uint256 × Uint256 × Uint256 :=
  stopPrepareApr0HopValues (lossSkimState s tok) strat tok interest

theorem preparation_withJ (s : ContractState) e c r (strat tok : Address) (interest : Uint256) :
    preparation (withJ s e c r) strat tok interest = withJ (preparation s strat tok interest) e c r := by
  unfold preparation
  rw [lossSkimState_withJ, stopPrepareApr0HopState_withJ]

theorem prepared_withJ (s : ContractState) e c r (strat tok : Address) (interest : Uint256) :
    prepared (withJ s e c r) strat tok interest = prepared s strat tok interest := by
  unfold prepared
  rw [lossSkimState_withJ, stopPrepareApr0HopValues_withJ]

theorem keep_preparation {strat tok aa : Address} {s : ContractState}
    (interest : Uint256) (hI : StopInv strat tok aa s) : AddrKeep s (preparation s strat tok interest) := by
  have hs := keep_lossSkim hI
  have his : StopInv strat tok aa (lossSkimState s tok) :=
    stopInv_of_keep hI hs (lossSkimState_pb0 hI)
  unfold preparation
  exact hs.trans (keep_stopPrepareApr0Hop interest his)

theorem preparation_readSlot {strat tok aa : Address} {s : ContractState}
    (interest : Uint256) (hI : StopInv strat tok aa s) :
    (preparation s strat tok interest).readSlot pbSlot = 0 := by
  unfold preparation
  have hthis : (lossSkimState s tok).thisAddress = s.thisAddress := (keep_lossSkim hI).this_eq
  rw [stopPrepareApr0Hop_readSlot interest (by rw [hthis]; exact hI.base.this_ne_strat)]
  exact lossSkimState_pb0 hI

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
    (hL : loss ≠ 0)
    (h : stopS1 ctx apr interest loss false strat
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) s = .success () t) :
    ∃ u, Jrnl (preparation s strat tok interest) u ∧
      stopS2 ctx apr loss false strat interest
        (prepared s strat tok interest).2.1 (prepared s strat tok interest).2.2 0
        (prepared s strat tok interest).2.2 false (prepared s strat tok interest).2.2
        ((preparation s strat tok interest).storageWords
          (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  by_cases hi0 : interest = 0
  · subst interest
    exact G2LossAPR0.stopS1_apr0_cash_loss_success href hI hST hC hP hM hL h
  · have hib : (interest != 0) = true := bne_iff_ne.mpr hi0
    have hlb : (loss != 0) = true := bne_iff_ne.mpr hL
    simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, hlb, if_true, pure_bind_c] at h
    peel ignored v hskim
    simp only [hib, IdleCDOEpochVariant._checkNotAllowed, if_true, pure_bind_c] at h
    peel rev w1 hrev
    exact False.elim (revertCustomError_not_success hrev)

set_option maxHeartbeats 3000000 in
theorem stopS1_minted_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr interest loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (h : stopS1 ctx apr interest loss false strat
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) s = .success () t) :
    ∃ u, Jrnl (preparation s strat tok interest) u ∧
      stopS2 ctx apr loss false strat interest
        (prepared s strat tok interest).2.1 (prepared s strat tok interest).2.2 0
        (prepared s strat tok interest).2.2 true 0
        ((preparation s strat tok interest).storageWords
          (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  by_cases hi0 : interest = 0
  · subst interest
    exact G2LossAPR0.stopS1_apr0_minted_loss_success href hI hST hC hP hM hL h
  · have hib : (interest != 0) = true := bne_iff_ne.mpr hi0
    have hlb : (loss != 0) = true := bne_iff_ne.mpr hL
    simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, hlb, if_true, pure_bind_c] at h
    peel ignored v hskim
    simp only [hib, IdleCDOEpochVariant._checkNotAllowed, if_true, pure_bind_c] at h
    peel rev w1 hrev
    exact False.elim (revertCustomError_not_success hrev)

set_option maxHeartbeats 2500000 in
theorem cash_allocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest loss : Uint256} {s t : ContractState}
    (hoverride : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (_hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (_hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (_hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (_hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx 0 interest loss s = .success () t) :
    PrefixAllocation (combinedPrefix s strat tok interest) strat tok loss := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := G2LossOverride.stopS0_override_loss_success hoverride hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  exact False.elim (G2LossOverride.stopS1_override_loss_false hoverride hL
    (href_of_keep href (keep_withJ s e c r)) hiu h1)

set_option maxHeartbeats 2500000 in
theorem minted_allocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest loss : Uint256} {s t : ContractState}
    (hoverride : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (_hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (_hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (_hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (_hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx 0 interest loss s = .success () t) :
    PrefixAllocation (combinedPrefix s strat tok interest) strat tok loss := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := G2LossOverride.stopS0_override_loss_success hoverride hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  exact False.elim (G2LossOverride.stopS1_override_loss_false hoverride hL
    (href_of_keep href (keep_withJ s e c r)) hiu h1)


/-- Both requested nonzero features together; actual generated Q/A after
APR0 preparation and the cash/minted cap branch. -/
theorem stopEpochWithDuration_allocation (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr interest duration loss : Uint256} {t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (_hprincipal : s.storageWords (.contractSlot (strategyOf s).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hoverride : interest > 1) (hloss : loss ≠ 0)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) :
    PrefixAllocation (combinedPrefix s (strategyOf s) (tokenOf s) interest)
      (strategyOf s) (tokenOf s) loss :=
  False.elim (G2LossOverride.stopEpochWithDuration_override_loss_reverts s hi href hoverride hloss h)

end ParetoCreditVault.Audit.Verity.Source.G2LossCombined
