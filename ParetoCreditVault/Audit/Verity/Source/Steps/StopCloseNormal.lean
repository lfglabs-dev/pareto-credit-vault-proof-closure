import ParetoCreditVault.Audit.Verity.Source.Steps.StopClosePull
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem keep_stopClosePrefix {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : AddrKeep s (stopClosePrefixState s strat tok) := by
  unfold stopClosePrefixState stopAccrualState
  exact (keep_stopPreparation hI).trans ((keep_accrue _ _).trans
    ((AddrKeep.writeSlot _ _ _).trans (AddrKeep.writeSlot _ _ _)))

theorem stopClosePrefix_pb0 {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : (stopClosePrefixState s strat tok).readSlot pbSlot = 0 := by
  unfold stopClosePrefixState stopAccrualState managementAccruedState
  rw [ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide), stopPreparationState_readSlot hI]
  exact hI.base.pb0

theorem stopClosePrefix_pending {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) :
    (stopClosePrefixState s strat tok).storageWords
      (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
  change (stopPreparationState s strat tok).storageWords
    (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) = _
  exact stopPreparationState_stratSlot hI _

theorem stopPulledCloseState_withJ (s : ContractState) e c r (strat tok : Address)
    (apr pendingFees borrowed gross amount : Uint256) :
    stopPulledCloseState (withJ s e c r) strat tok apr pendingFees borrowed gross amount =
      withJ (stopPulledCloseState s strat tok apr pendingFees borrowed gross amount) e c [] := by
  unfold stopPulledCloseState
  rw [stopPullState_withJ, stopCloseTailState_withJ]

def stopCloseExpected (s : ContractState) (strat tok : Address) : Uint256 :=
  EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) (stopCloseBorrowed s strat tok)

def stopCloseState (s : ContractState) (strat tok : Address) (apr : Uint256) : ContractState :=
  stopPulledCloseState (stopClosePrefixState s strat tok) strat tok apr
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) (stopCloseBorrowed s strat tok)
    (stopCloseGross s strat tok)
    (EVM.Uint256.add (stopCloseExpected s strat tok)
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))

/-- Non-default closing CALL, quantified over the abstracted journals. -/
def StopClosePullReady (ctx : Contracts.ExecutableCallContext) (s : ContractState)
    (strat tok : Address) : Prop :=
  ∀ e c r, ∃ u, Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx
    (EVM.Uint256.add (stopCloseExpected s strat tok)
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))))
    (withJ (stopClosePrefixState s strat tok) e c r) = .success () u

set_option maxHeartbeats 3000000 in
theorem stopEpoch_close_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hReady : StopClosePullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 1 0 s = .success () t) :
    Jrnl (stopCloseState s strat tok apr) t := by
  obtain ⟨v, hjv, h3⟩ := stopEpoch_close_prefix_success href hI hST hC hP h
  have hk := (keep_stopClosePrefix hI).of_jrnl hjv
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv, stopClosePrefix_pb0 hI]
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
    exact stopClosePrefix_pending hI
  obtain ⟨e, c, r, hv⟩ := hjv.exists'
  obtain ⟨u, hpull⟩ := hReady e c r
  change Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx
    (EVM.Uint256.add (EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
      (stopCloseBorrowed s strat tok))
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))))
    (withJ (stopClosePrefixState s strat tok) e c r) = .success () u at hpull
  rw [← hv] at hpull
  rw [← hpending] at hpull h3
  have hout := stopS3_close_success (href_of_keep href hk) hiv hstv hcv hutv hpull h3
  rw [hpending] at hout
  rw [hv, stopPulledCloseState_withJ] at hout
  exact hout.of_withJ

end ParetoCreditVault.Audit.Verity.Source.Steps
