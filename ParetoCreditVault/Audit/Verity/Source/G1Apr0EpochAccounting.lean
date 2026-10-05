import ParetoCreditVault.Audit.Verity.Source.G1Apr0Epoch

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Steps StepsCdo Cdo Strategy Invariant Apr0Full Steps.StopValuesSupport

/-- Cash accounting and fee transfers preserve scalar slots outside the
actual accounting write set. In particular running and borrower mode survive. -/
theorem cashAccounting_readSlot_frame {s : ContractState} {strat tok aa : Address}
    (gross pendingFees : Uint256) (hI : StopInv strat tok aa s) (n : Nat)
    (hacc : ¬ AccW (.slot n)) (hfees : n ≠ IdleCDOEpochVariant.unclaimedFees.slot) :
    (stopCashAccountingState s strat tok gross pendingFees).readSlot n = s.readSlot n := by
  have hk := keep_updateAccounting sdEpoch keep_sdEpoch s strat tok
  unfold stopCashAccountingState
  rw [ContractState.readSlot_writeSlot_other _ hfees,stopTransferFeeState_readSlot]
  · exact updateAccounting_sw sdEpoch sdEpoch_sw s strat tok (.slot n) hacc
  · rw [hk.this_eq]
    change s.thisAddress ≠ wordToAddress _
    rw [hk.keys (.addr tokenAddrSlot) trivial]
    change s.thisAddress ≠ s.readAddrSlot tokenSlot
    rw [hI.base.tok_eq]
    exact hI.base.this_ne_tok

/-- Complete generated cash S6 accounting-to-finish epoch advancement.
Running and intermediate wiring at S7 are derived from actual accounting,
rather than supplied as mid-segment premises. -/
theorem generated_running_cash_accounting_tail_epoch_nat
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr pendingFees expected borrowed gross : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hrunning : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0)
    (h : stopS6 ctx apr false strat pendingFees expected borrowed gross false 0 s = .success () t) :
    (strategySlot t strat 216).val = (strategySlot s strat 216).val + 1 := by
  rw [stopS6_cash_factor] at h
  peel fees w hacct
  obtain ⟨hfees,hj⟩ := stopCashAccounting_success href hI hST hacct
  have hnt : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := by
    change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
    rw [hI.base.tok_eq]
    exact natne hI.base.this_ne_tok
  have hk := (keep_stopCashAccounting s strat tok gross pendingFees hnt).of_jrnl hj
  have hwi : StopInv strat tok aa w := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hj,cashAccounting_readSlot_frame gross pendingFees hI pbSlot
      (by unfold AccW; decide) (by decide)]
    exact hI.base.pb0
  have hwr : w.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
    rw [stopJrnl_readSlot hj,cashAccounting_readSlot_frame gross pendingFees hI
      IdleCDOEpochVariant.isEpochRunning.slot (by unfold AccW; decide) (by decide)]
    exact hrunning
  have hwc : stratTok w strat IdleCreditVault.idleCDO.slot = w.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (natne hI.base.this_ne_strat.symm),hk.this_eq]
    exact hC
  have hwut : strat ≠ stratTok w strat IdleCreditVault.underlyingToken.slot := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.underlyingToken.slot))
      (natne hI.base.this_ne_strat.symm)]
    exact hUT
  have he := generated_running_cash_stop_tail_epoch_nat (href_of_keep href hk) hwi hwc hwut hwr h
  have hwe : strategySlot w strat 216 = strategySlot s strat 216 := by
    change w.storageWords _ = _
    rw [hj]
    exact cashAccounting_strategySlot s strat tok gross pendingFees hI.base.this_ne_strat 216
  simpa only [hwe] using he

/-- Collection preserves scalar words parked for another contract. -/
theorem collectFull_parked_scalar_frame (s : ContractState) (c : Address) (n : Nat)
    (hne : c ≠ s.thisAddress) :
    (stopCollectFullState s).storageWords (.contractSlot c.toNat n) =
      s.storageWords (.contractSlot c.toNat n) := by
  simp only [stopCollectFullState]
  split
  · have hp := hopEffect_sw (s := s.writeSlot IdleCreditVault.pendingWithdraws.slot 0)
      (callee := s.readAddrSlot IdleCreditVault.underlyingToken.slot)
      (f := fun w => erc20TransferFromState w (s.readAddrSlot IdleCreditVault.idleCDO.slot)
        s.thisAddress (s.readSlot IdleCreditVault.pendingWithdraws.slot))
      (.contractSlot c.toNat n) (by simpa [OwnAlias] using natne hne) trivial
      (by
        by_cases hc : c.toNat = (s.readAddrSlot IdleCreditVault.underlyingToken.slot).toNat
        all_goals apply erc20TransferFromState_sw <;> simp [toInner, hc])
    simpa [ContractState.writeSlot] using hp
  · simp [ContractState.writeSlot]

/-- The strategy collection hop preserves every CDO scalar word. -/
theorem collectHop_readSlot_frame (s : ContractState) (strat : Address) (n : Nat)
    (hne : s.thisAddress ≠ strat) :
    (stopCollectFullHopState s strat).readSlot n = s.readSlot n := by
  unfold stopCollectFullHopState ContractState.readSlot
  apply hopEffect_sw (.slot n) (by simp [OwnAlias]) trivial
  simp only [toInner]
  apply collectFull_parked_scalar_frame
  simpa [ContractState.enterHop, ContractState.switchSlotWorld] using hne

/-- Actual collection and fee funding preserve all CDO scalar words. -/
theorem cashFunding_readSlot_frame {s : ContractState} {strat tok aa : Address}
    (pendingFees : Uint256) (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) (n : Nat) :
    (stopCashFundingState s strat pendingFees).readSlot n = s.readSlot n := by
  have hk := keep_stopCollectFullHop hI hUT
  unfold stopCashFundingState
  rw [stopTransferFeeState_readSlot]
  · exact collectHop_readSlot_frame s strat n hI.base.this_ne_strat
  · rw [hk.this_eq]
    change s.thisAddress ≠ wordToAddress _
    rw [hk.keys (.addr tokenAddrSlot) trivial]
    change s.thisAddress ≠ s.readAddrSlot tokenSlot
    rw [hI.base.tok_eq]
    exact hI.base.this_ne_tok

/-- Successful generated S5 collection, funding, accounting and finish advance
strategy epoch by exactly one as a natural number, with no wrap premise. -/
theorem generated_running_cash_funding_tail_epoch_nat
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr pendingFees expected borrowed gross : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hrunning : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0)
    (h : stopS5 ctx apr false strat pendingFees expected borrowed gross false
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 0 s =
      .success () t) :
    (strategySlot t strat 216).val = (strategySlot s strat 216).val + 1 := by
  rw [stopS5_cash_factor] at h
  peel ignored w hfund
  cases ignored
  have hj := stopCashFunding_success hI hUT hfund
  have hf := stopCashFunding_frame ctx strat
    (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees
    ⟨s, hI, hI.base.strat_eq.symm⟩ s () w hI hfund
  have hk := (keep_stopCashFunding pendingFees hI hUT).of_jrnl hj
  have hwr : w.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
    rw [stopJrnl_readSlot hj,cashFunding_readSlot_frame pendingFees hI hUT]
    exact hrunning
  have hwc : stratTok w strat IdleCreditVault.idleCDO.slot = w.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (natne hI.base.this_ne_strat.symm),hk.this_eq]
    exact hC
  have hwut : strat ≠ stratTok w strat IdleCreditVault.underlyingToken.slot := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.underlyingToken.slot))
      (natne hI.base.this_ne_strat.symm)]
    exact hUT
  have he := generated_running_cash_accounting_tail_epoch_nat (href_of_keep href hk) hf.2
    ((hf.1.addr_eq _).trans hST) hwc hwut hwr h
  have hwe : strategySlot w strat 216 = strategySlot s strat 216 := by
    change w.storageWords _ = _
    rw [hj]
    change strategySlot (stopCashFundingState s strat pendingFees) strat 216 = _
    have hc := keep_stopCollectFullHop hI hUT
    unfold stopCashFundingState
    rw [transferFee_strategySlot _ strat _ (by rw [hc.this_eq]; exact hI.base.this_ne_strat)]
    exact collectHop_other s strat hUT 216 (by decide)
  simpa only [hwe] using he

/-- Actual borrower funding preserves every CDO scalar word. -/
theorem stopPull_readSlot_frame (s : ContractState) (strat : Address)
    (amount : Uint256) (n : Nat) :
    (stopPullState s strat amount).readSlot n = s.readSlot n := by
  unfold stopPullState ContractState.readSlot
  dsimp only
  exact underlyingsFrom_frame _ _ _ _ (.slot n)
    (by simp [OwnAlias]) (by simp [WfKey]) (by simp)

/-- Nondefault generated cash S3 advances the strategy epoch exactly once.
Borrower funding success and all intermediate running/wiring facts are derived. -/
theorem generated_running_nondefault_cash_pull_tail_epoch_nat
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr pendingFees expected borrowed gross amount : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hrunning : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (h : stopS3 ctx apr false strat pendingFees expected borrowed gross false amount
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 s = .success () t) :
    (strategySlot t strat 216).val = (strategySlot s strat 216).val + 1 := by
  have h4 := stopS3_pb0_success hI.base.pb0 h
  obtain ⟨u,hp⟩ := generated_nondefault_stop_funding_success hI.base.pb0 hnd h4
  have h5 := stopS4_pull_success hp h4
  have hj := stopPull_success hI hp
  have hk := (keep_stopPull _ hI).of_jrnl hj
  have hf := stop_selfCall (stop_getFunds_frame ctx _) s () u hI hp
  have hc : stratTok u strat IdleCreditVault.idleCDO.slot = u.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (natne hI.base.this_ne_strat.symm),hk.this_eq]
    exact hC
  have hut : strat ≠ stratTok u strat IdleCreditVault.underlyingToken.slot := by
    rw [hf.1.tok2]
    exact hUT
  have hst : u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat :=
    (hf.1.addr_eq _).trans hST
  have hpending : u.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hj]
    exact stopPull_pending _ hI
  rw [← hpending] at h5
  have hur : u.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
    rw [stopJrnl_readSlot hj,stopPull_readSlot_frame]
    exact hrunning
  have he := generated_running_cash_funding_tail_epoch_nat (href_of_keep href hk)
    hf.2 hst hc hut hur h5
  have hue : strategySlot u strat 216 = strategySlot s strat 216 := by
    change u.storageWords _ = _
    rw [hj]
    unfold stopPullState
    dsimp only
    apply stopUnderlyingsFrom_contractSlot
    · change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
      rw [hI.base.tok_eq]
      exact natne hI.base.this_ne_tok
    · exact natne hI.base.this_ne_strat.symm
    · change strat.toNat ≠ (s.readAddrSlot tokenSlot).toNat
      rw [hI.base.tok_eq]
      exact natne hI.base.tok_ne_strat.symm
  simpa only [hue] using he

/-- Cash preparation continuation advances epoch exactly once through actual accrual,
funding, collection, accounting and finish, from a running input. -/
theorem generated_running_nondefault_prepared_stop_epoch_nat
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr interest pendingFees expected borrowed gross amount pending : Uint256}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hrunning : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (h : stopS2 ctx apr 0 false strat interest pendingFees expected borrowed gross false amount pending
      PUnit.unit s = .success () t) :
    (strategySlot t strat 216).val = (strategySlot s strat 216).val + 1 := by
  obtain ⟨w,hj,hsuffix⟩ := stopS2_cash_noLoss_success href hI hST h
  have hk0 : AddrKeep s (stopAccrualState s strat gross pendingFees) := by
    unfold stopAccrualState
    exact (keep_accrue _ _).trans ((AddrKeep.writeSlot _ _ _).trans (AddrKeep.writeSlot _ _ _))
  have hk := hk0.of_jrnl hj
  have hwi : StopInv strat tok aa w := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hj]
    unfold stopAccrualState managementAccruedState
    simpa [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
      pbSlot,IdleCDOEpochVariant.expectedEpochInterest,IdleCDOEpochVariant.pendingWithdrawFees,
      unclaimedFeesSlot,latestHarvestBlockSlot,IdleCDOEpochVariant.isProgrammableBorrower,
      IdleCDOCreditVault.unclaimedFees,IdleCDOCreditVault.latestHarvestBlock] using hI.base.pb0
  have hwst : w.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    change wordToAddress _ = strat
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  have hwc : stratTok w strat IdleCreditVault.idleCDO.slot = w.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (natne hI.base.this_ne_strat.symm),hk.this_eq]
    exact hC
  have hwut : strat ≠ stratTok w strat IdleCreditVault.underlyingToken.slot := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.underlyingToken.slot))
      (natne hI.base.this_ne_strat.symm)]
    exact hUT
  have hwp : w.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hj]
    rfl
  rw [← hwp] at hsuffix
  have hwr : w.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
    rw [stopJrnl_readSlot hj]
    unfold stopAccrualState managementAccruedState
    simpa [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
      IdleCDOEpochVariant.expectedEpochInterest,IdleCDOEpochVariant.pendingWithdrawFees,
      unclaimedFeesSlot,latestHarvestBlockSlot,IdleCDOEpochVariant.isEpochRunning,
      IdleCDOCreditVault.unclaimedFees,IdleCDOCreditVault.latestHarvestBlock] using hrunning
  have he := generated_running_nondefault_cash_pull_tail_epoch_nat
    (href_of_keep href hk) hwi hwst hwc hwut hwr hnd hsuffix
  have hwe : strategySlot w strat 216 = strategySlot s strat 216 := by
    change w.storageWords _ = _
    rw [hj]
    rfl
  simpa only [hwe] using he

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
