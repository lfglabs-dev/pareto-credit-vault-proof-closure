import ParetoCreditVault.Audit.Verity.Source.Steps.StopEntry
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem stopInv_of_keep {strat tok aa : Address} {s u : ContractState}
    (hI : StopInv strat tok aa s) (hk : AddrKeep s u)
    (hpb : u.readSlot pbSlot = 0) : StopInv strat tok aa u := by
  have ha (n : Nat) : u.readAddrSlot n = s.readAddrSlot n := by
    change wordToAddress _ = wordToAddress _
    rw [hk.keys (.addr n) trivial]
  have hs (n : Nat) : stratTok u strat n = stratTok s strat n := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr n))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm)]
  have hr : CdoRel strat (fun _ => False) s u :=
    ⟨fun n hn => by
      rcases hn with hn | hn
      · contradiction
      · subst n; rw [hpb, hI.base.pb0], ha, hk.this_eq, hs _, hs _⟩
  exact stopInv_of_rel hI hr

theorem stopPreparationState_withJ (s : ContractState) e c r (strat tok : Address) :
    stopPreparationState (withJ s e c r) strat tok =
      withJ (stopPreparationState s strat tok) e c r := by
  unfold stopPreparationState
  rw [skimState_withJ, stopPrepareEmptyState_withJ]

theorem keep_stopPreparation {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : AddrKeep s (stopPreparationState s strat tok) := by
  have hk := keep_stopSkim hI
  unfold stopPreparationState
  apply hk.trans
  apply AddrKeep.hop
  · rw [hk.this_eq]
    exact natne hI.base.this_ne_strat
  · exact AddrKeep.refl _

theorem stopPreparationState_readSlot {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) (n : Nat) :
    (stopPreparationState s strat tok).readSlot n = s.readSlot n := by
  unfold stopPreparationState
  rw [stopPrepareEmpty_readSlot (by rw [(keep_stopSkim hI).this_eq]; exact hI.base.this_ne_strat)]
  exact stopSkim_readSlot hI n

theorem stopPreparationState_stratSlot {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) (n : Nat) :
    (stopPreparationState s strat tok).storageWords (.contractSlot strat.toNat n) =
      s.storageWords (.contractSlot strat.toNat n) := by
  unfold stopPreparationState
  rw [stopPrepareEmpty_stratSlot (by rw [(keep_stopSkim hI).this_eq]; exact hI.base.this_ne_strat)]
  exact stopSkim_stratSlot hI n

def stopNormalCashPrefixState (s : ContractState) (strat tok : Address) : ContractState :=
  stopAccrualState (stopPreparationState s strat tok) strat
    (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)

theorem stopAccrualState_withJ (s : ContractState) e c r (strat : Address)
    (gross pendingFees : Uint256) :
    stopAccrualState (withJ s e c r) strat gross pendingFees =
      withJ (stopAccrualState s strat gross pendingFees) e c r := by
  unfold stopAccrualState
  simp only [managementAccruedState, accruedManagementFees, managementFeeValue,
    withJ_readSlot, withJ_blockTimestamp, writeSlot_withJ, managedValue_withJ]

theorem stopPreparationState_inv {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : StopInv strat tok aa (stopPreparationState s strat tok) := by
  apply stopInv_of_keep hI (keep_stopPreparation hI)
  rw [stopPreparationState_readSlot hI]
  exact hI.base.pb0

set_option maxHeartbeats 2500000 in
theorem stopEpoch_normal_cash_prefix_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :
    ∃ u, Jrnl (stopNormalCashPrefixState s strat tok) u ∧
      stopS3 ctx apr false strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) 0
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) false
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_normal_success hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_normal_cash_success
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
  obtain ⟨w, hjw, h3⟩ := stopS2_cash_noLoss_success (href_of_keep href hk) hiv hstv h2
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

theorem keep_stopNormalCashPrefix {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : AddrKeep s (stopNormalCashPrefixState s strat tok) := by
  unfold stopNormalCashPrefixState stopAccrualState
  exact (keep_stopPreparation hI).trans ((keep_accrue _ _).trans
    ((AddrKeep.writeSlot _ _ _).trans (AddrKeep.writeSlot _ _ _)))

theorem stopNormalCashPrefix_pb0 {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : (stopNormalCashPrefixState s strat tok).readSlot pbSlot = 0 := by
  unfold stopNormalCashPrefixState stopAccrualState managementAccruedState
  rw [ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide), stopPreparationState_readSlot hI]
  exact hI.base.pb0

theorem stopNormalCashPrefix_pending {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) :
    (stopNormalCashPrefixState s strat tok).storageWords
      (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
  change (stopPreparationState s strat tok).storageWords
    (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) = _
  exact stopPreparationState_stratSlot hI _

theorem stopPullState_withJ (s : ContractState) e c r (strat : Address) (amount : Uint256) :
    stopPullState (withJ s e c r) strat amount = withJ (stopPullState s strat amount) e c [] := by
  unfold stopPullState
  dsimp only
  have he : {(withJ s e c r) with sender := (withJ s e c r).thisAddress, msgValue := (0 : Uint256), returndata := []} =
    withJ {s with sender := s.thisAddress, msgValue := (0 : Uint256), returndata := []} e c [] := rfl
  rw [he, strategyBorrowerValue_withJ, withJ_thisAddress, underlyingsFromState_withJ]
  rfl

theorem stopPulledCashState_withJ (s : ContractState) e c r (strat tok : Address)
    (apr pendingFees gross amount : Uint256) :
    stopPulledCashState (withJ s e c r) strat tok apr pendingFees gross amount =
      withJ (stopPulledCashState s strat tok apr pendingFees gross amount) e c [] := by
  unfold stopPulledCashState
  rw [stopPullState_withJ, stopCashTailState_withJ]

/-- Exact normal cash post-state, with the borrower pull included. -/
def stopNormalCashState (s : ContractState) (strat tok : Address) (apr : Uint256) : ContractState :=
  stopPulledCashState (stopNormalCashPrefixState s strat tok) strat tok apr
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
    (EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))

/-- A normal path is the successful, rather than default-catching, borrower CALL.
Journals are abstracted by the storage summaries, so readiness is stated for every
journal representation of the exact pre-pull state. -/
def StopNormalCashPullReady (ctx : Contracts.ExecutableCallContext) (s : ContractState)
    (strat tok : Address) : Prop :=
  ∀ e c r, ∃ u, Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx
    (EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))))
    (withJ (stopNormalCashPrefixState s strat tok) e c r) = .success () u

set_option maxHeartbeats 3000000 in
theorem stopEpoch_normal_cash_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopNormalCashPullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :
    Jrnl (stopNormalCashState s strat tok apr) t := by
  obtain ⟨v, hjv, h3⟩ := stopEpoch_normal_cash_prefix_success href hI hST hC hP hM h
  have hk := (keep_stopNormalCashPrefix hI).of_jrnl hjv
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv, stopNormalCashPrefix_pb0 hI]
  have hstv : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    change wordToAddress _ = strat
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  have hcv : stratTok v strat IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hutv : strat ≠ stratTok v strat IdleCreditVault.underlyingToken.slot := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.underlyingToken.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm)]
    exact hUT
  have hpending : v.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    obtain ⟨e, c, r, hv⟩ := hjv.exists'
    rw [hv, withJ_storageWords]
    exact stopNormalCashPrefix_pending hI
  obtain ⟨e, c, r, hv⟩ := hjv.exists'
  obtain ⟨u, hpull⟩ := hReady e c r
  rw [← hv] at hpull
  rw [← hpending] at hpull h3
  have hout := stopS3_cash_success (href_of_keep href hk) hiv hstv hcv hutv hpull h3
  rw [hpending] at hout
  rw [hv, stopPulledCashState_withJ] at hout
  exact hout.of_withJ

end ParetoCreditVault.Audit.Verity.Source.Steps
