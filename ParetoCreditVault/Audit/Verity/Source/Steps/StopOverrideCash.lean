import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideEntry
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem keep_stopOverridePrefix {strat tok aa : Address} {s : ContractState}
    (interest : Uint256) (hI : StopInv strat tok aa s) : AddrKeep s (stopOverridePrefixState s strat tok interest) := by
  unfold stopOverridePrefixState stopAccrualState
  exact (keep_stopPreparation hI).trans ((keep_accrue _ _).trans
    ((AddrKeep.writeSlot _ _ _).trans (AddrKeep.writeSlot _ _ _)))

theorem stopOverridePrefix_pb0 {strat tok aa : Address} {s : ContractState}
    (interest : Uint256) (hI : StopInv strat tok aa s) : (stopOverridePrefixState s strat tok interest).readSlot pbSlot = 0 := by
  unfold stopOverridePrefixState stopAccrualState managementAccruedState
  rw [ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide), stopPreparationState_readSlot hI]
  exact hI.base.pb0

theorem stopOverridePrefix_pending {strat tok aa : Address} {s : ContractState}
    (interest : Uint256) (hI : StopInv strat tok aa s) :
    (stopOverridePrefixState s strat tok interest).storageWords
      (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
  change (stopPreparationState s strat tok).storageWords
    (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) = _
  exact stopPreparationState_stratSlot hI _

def stopOverrideCashState (s : ContractState) (strat tok : Address) (interest : Uint256) : ContractState :=
  stopPulledCashState (stopOverridePrefixState s strat tok interest) strat tok 0
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) interest
    (EVM.Uint256.add interest
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))

/-- Successful non-default borrower pull with the supplied cash interest. -/
def StopOverrideCashPullReady (ctx : Contracts.ExecutableCallContext) (s : ContractState)
    (strat tok : Address) (interest : Uint256) : Prop :=
  ∀ e c r, ∃ u, Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx
    (EVM.Uint256.add interest
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))))
    (withJ (stopOverridePrefixState s strat tok interest) e c r) = .success () u

set_option maxHeartbeats 3000000 in
theorem stopEpoch_override_cash_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopOverrideCashPullReady ctx s strat tok interest)
    (h : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t) :
    Jrnl (stopOverrideCashState s strat tok interest) t := by
  obtain ⟨v, hjv, h3⟩ := stopEpoch_override_cash_prefix_success hi href hI hST hC hP hM h
  have hk := (keep_stopOverridePrefix interest hI).of_jrnl hjv
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv, stopOverridePrefix_pb0 interest hI]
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
    exact stopOverridePrefix_pending interest hI
  obtain ⟨e, c, r, hv⟩ := hjv.exists'
  obtain ⟨u, hpull⟩ := hReady e c r
  rw [← hv] at hpull
  rw [← hpending] at hpull h3
  have hout := stopS3_cash_success (href_of_keep href hk) hiv hstv hcv hutv hpull h3
  rw [hpending] at hout
  rw [hv, stopPulledCashState_withJ] at hout
  exact hout.of_withJ

end ParetoCreditVault.Audit.Verity.Source.Steps
