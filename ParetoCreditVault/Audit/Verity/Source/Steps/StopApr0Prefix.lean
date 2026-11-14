import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Entry
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem stopApr0PreparationState_withJ (s : ContractState) e c r (strat tok : Address) :
    stopApr0PreparationState (withJ s e c r) strat tok =
      withJ (stopApr0PreparationState s strat tok) e c r := by
  unfold stopApr0PreparationState
  rw [skimState_withJ, stopPrepareApr0HopState_withJ]

theorem stopApr0PreparedValues_withJ (s : ContractState) e c r (strat tok : Address) :
    stopApr0PreparedValues (withJ s e c r) strat tok = stopApr0PreparedValues s strat tok := by
  unfold stopApr0PreparedValues
  rw [skimState_withJ, stopPrepareApr0HopValues_withJ]

theorem keep_stopApr0Preparation {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : AddrKeep s (stopApr0PreparationState s strat tok) := by
  have hs := keep_stopSkim hI
  have his : StopInv strat tok aa (skimState s tok) :=
    stopInv_of_keep hI hs ((stopSkim_readSlot hI pbSlot).trans hI.base.pb0)
  unfold stopApr0PreparationState
  exact hs.trans (keep_stopPrepareApr0Hop 0 his)

theorem stopApr0PreparationState_readSlot {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) (n : Nat) :
    (stopApr0PreparationState s strat tok).readSlot n = s.readSlot n := by
  unfold stopApr0PreparationState
  rw [stopPrepareApr0Hop_readSlot 0 (by rw [(keep_stopSkim hI).this_eq]; exact hI.base.this_ne_strat)]
  exact stopSkim_readSlot hI n

def stopApr0PrefixState (s : ContractState) (strat tok : Address) : ContractState :=
  stopAccrualState (stopApr0PreparationState s strat tok) strat
    (stopApr0PreparedValues s strat tok).2.2 (stopApr0PreparedValues s strat tok).2.1

set_option maxHeartbeats 2500000 in
theorem stopEpoch_apr0_cash_prefix_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :
    ∃ u, Jrnl (stopApr0PrefixState s strat tok) u ∧
      stopS3 ctx apr false strat (stopApr0PreparedValues s strat tok).2.1
        (stopApr0PreparedValues s strat tok).2.2 0 (stopApr0PreparedValues s strat tok).2.2 false
        (stopApr0PreparedValues s strat tok).2.2
        ((stopApr0PreparationState s strat tok).storageWords
          (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_normal_success hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_apr0_cash_success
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
  obtain ⟨w, hjw, h3⟩ := stopS2_cash_noLoss_success (href_of_keep href hk) hiv hstv h2
  have hpend : v.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      (stopApr0PreparationState s strat tok).storageWords
        (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
    rw [hv, withJ_storageWords]
  rw [hpend] at h3
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ] at hjw
  exact ⟨w, hjw.of_withJ, h3⟩

theorem keep_stopApr0Prefix {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : AddrKeep s (stopApr0PrefixState s strat tok) := by
  unfold stopApr0PrefixState stopAccrualState
  exact (keep_stopApr0Preparation hI).trans ((keep_accrue _ _).trans
    ((AddrKeep.writeSlot _ _ _).trans (AddrKeep.writeSlot _ _ _)))

theorem stopApr0Prefix_pb0 {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : (stopApr0PrefixState s strat tok).readSlot pbSlot = 0 := by
  unfold stopApr0PrefixState stopAccrualState managementAccruedState
  rw [ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide), stopApr0PreparationState_readSlot hI]
  exact hI.base.pb0

theorem stopApr0Prefix_pending (s : ContractState) (strat tok : Address) :
    (stopApr0PrefixState s strat tok).storageWords
      (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      (stopApr0PreparationState s strat tok).storageWords
        (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := rfl

end ParetoCreditVault.Audit.Verity.Source.Steps
