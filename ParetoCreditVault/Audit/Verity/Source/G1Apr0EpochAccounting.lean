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
  unfold stopCashAccountingState
  rw [ContractState.readSlot_writeSlot_other _ hfees,stopTransferFeeState_readSlot]
  · refine (updateAccounting_sw sdEpoch sdEpoch_sw _ strat tok (.slot n) hacc).trans ?_
    first | rfl | exact ContractState.readSlot_writeSlot_other _ hfees _
  · rw [(keep_updateAccounting sdEpoch keep_sdEpoch _ strat tok).this_eq]
    change s.thisAddress ≠ wordToAddress _
    rw [(keep_updateAccounting sdEpoch keep_sdEpoch _ strat tok).keys (.addr tokenAddrSlot) trivial]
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
    (pendingFees gross : Uint256) (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) (n : Nat)
    (hn : n ≠ IdleCDOEpochVariant.unclaimedFees.slot) :
    (stopCashFundingState s strat pendingFees gross).readSlot n = s.readSlot n := by
  have hk := keep_stopCollectFullHop hI hUT
  unfold stopCashFundingState
  rw [stopPerfChargeState_readSlot _ _ _ _ hn]
  unfold stopCashPayState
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
    (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees gross
    ⟨s, hI, hI.base.strat_eq.symm⟩ s () w hI hfund
  have hk := (keep_stopCashFunding pendingFees gross hI hUT).of_jrnl hj
  have hwr : w.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
    rw [stopJrnl_readSlot hj,cashFunding_readSlot_frame pendingFees gross hI hUT _ (by decide)]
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
    change strategySlot (stopCashFundingState s strat pendingFees gross) strat 216 = _
    have hc := keep_stopCollectFullHop hI hUT
    unfold stopCashFundingState stopPerfChargeState
    rw [writeSlot_strategySlot]
    unfold stopCashPayState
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
      unclaimedFeesSlot,latestHarvestBlockSlot,pendingManagementFeesSlot,
      IdleCDOEpochVariant.isProgrammableBorrower,IdleCDOEpochVariant.pendingManagementFees,
      IdleCDOCreditVault.unclaimedFees,IdleCDOCreditVault.latestHarvestBlock,
      IdleCDOCreditVault.pendingManagementFees] using hI.base.pb0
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
      unclaimedFeesSlot,latestHarvestBlockSlot,pendingManagementFeesSlot,
      IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.pendingManagementFees,
      IdleCDOCreditVault.unclaimedFees,IdleCDOCreditVault.latestHarvestBlock,
      IdleCDOCreditVault.pendingManagementFees] using hrunning
  have he := generated_running_nondefault_cash_pull_tail_epoch_nat
    (href_of_keep href hk) hwi hwst hwc hwut hwr hnd hsuffix
  have hwe : strategySlot w strat 216 = strategySlot s strat 216 := by
    change w.storageWords _ = _
    rw [hj]
    rfl
  simpa only [hwe] using he

theorem stopS1_running_nonempty_cash_epoch_nat
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {interest pendingFees : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hrunning : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (h : stopS1 ctx 0 interest 0 false strat pendingFees s = .success () t) :
    (strategySlot t strat 216).val = (strategySlot s strat 216).val + 1 := by
  have hne0 : ((0 : Uint256) != 0) = false := by decide
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, hne0, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel ignored v0 hskim
  have hj0 := stopSkim_success href hI hskim
  have hf0 := stop_skim_frame (strat := strat) (tok := tok) (aa := aa) ctx s ignored v0 hI hskim
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success interest v0 hf0.2.base.pb0] at hresolve
  cases hresolve
  obtain ⟨v, hjcap, h⟩ := stopS1_cap_skip h
  obtain ⟨ec, cc, rc, rfl⟩ := hjcap.exists'
  have hj : Jrnl (skimState s tok) (withJ v0 ec cc rc) := by
    obtain ⟨e, c, r, hvJ⟩ := hj0.exists'
    rw [hvJ]; rfl
  have hiv : StopInv strat tok aa (withJ v0 ec cc rc) :=
    stopInv_of_keep hf0.2 (keep_withJ v0 ec cc rc) hf0.2.base.pb0
  have hk := (keep_stopSkim hI).of_jrnl hj
  have hc : stratTok (withJ v0 ec cc rc) strat IdleCreditVault.idleCDO.slot = (withJ v0 ec cc rc).thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hp : (withJ v0 ec cc rc).storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
    obtain ⟨e,c,r,hv⟩ := hj.exists'
    rw [hv, withJ_storageWords, stopSkim_stratSlot hI]
    exact hP
  have hst : (withJ v0 ec cc rc).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    unfold ContractState.readAddrSlot ContractState.storageAddr
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  have hvread (n : Nat) : (withJ v0 ec cc rc).readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hj n).trans (stopSkim_readSlot hI n)
  peel isProg2 w2 hprog2
  obtain ⟨rfl, hw2⟩ := getStorage_inv hprog2; subst w2
  rw [hiv.base.pb0] at h
  simp only [bne_self_eq_false] at h
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat interest >>= _) (withJ v0 ec cc rc) = .success () t at h
  peel result z hprepare
  obtain ⟨hr,hjp⟩ := stopPrepareApr0Hop_success (href_of_keep href hk) hiv hc hst hp hprepare
  have hfp := stop_prepare_frame ctx interest strat ⟨_,hiv,hiv.base.strat_eq.symm⟩ _ result z hiv hprepare
  rw [hr] at h
  peel pending u hpending
  obtain ⟨hvpend,hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  simp only [Bool.false_eq_true, if_false] at h
  peel minted u1 hminted
  obtain ⟨hmv,hu1⟩ := getStorage_inv hminted
  subst u1
  have hzread (n : Nat) : z.readSlot n = s.readSlot n :=
    ((stopJrnl_readSlot hjp n).trans (stopPrepareApr0Hop_readSlot interest hiv.base.this_ne_strat n)).trans (hvread n)
  have hm0 : minted = 0 :=
    hmv.trans ((stopJrnl_readSlot hju _).trans ((hzread _).trans hM))
  rw [hm0] at h
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false] at h

  have hku := (AddrKeep.refl z).of_jrnl hju
  have hui := stopInv_of_keep hfp.2 hku ((stopJrnl_readSlot hju _).trans hfp.2.base.pb0)
  have hkp := (keep_stopPrepareApr0Hop interest hiv).of_jrnl hjp
  have hksu := hk.trans (hkp.trans hku)
  have hust : u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    change wordToAddress _ = strat
    rw [hksu.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  have huc : stratTok u strat IdleCreditVault.idleCDO.slot = u.thisAddress := by
    unfold stratTok
    rw [hksu.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (natne hI.base.this_ne_strat.symm),hksu.this_eq]
    exact hC
  have huut : strat ≠ stratTok u strat IdleCreditVault.underlyingToken.slot := by
    unfold stratTok
    rw [hksu.keys (.scoped strat.toNat (.addr IdleCreditVault.underlyingToken.slot))
      (natne hI.base.this_ne_strat.symm)]
    exact hUT
  have hur : u.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
    rw [stopJrnl_readSlot hju, hzread]
    exact hrunning
  have he := generated_running_nondefault_prepared_stop_epoch_nat
    (href_of_keep href hksu) hui hust huc huut hur hnd h
  have hze : strategySlot z strat 216 = strategySlot (withJ v0 ec cc rc) strat 216 := by
    change z.storageWords _ = _
    rw [hjp]
    unfold stopPrepareApr0HopState hopEffect
    rw [withJ_storageWords]
    rw [ClaimCore.exitHop_contractSlot_callee (withJ v0 ec cc rc) _ (withJ v0 ec cc rc).thisAddress strat
      (natne hiv.base.this_ne_strat)]
    unfold apr0PreparationState apr0AllocationState apr0CommitState
    dsimp only
    split <;> simp [ContractState.readSlot, ContractState.storage,
      ContractState.writeSlot, ContractState.writeMapUint,
      IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.pendingWithdraws]
    all_goals exact ClaimCore.enterHop_slot (withJ v0 ec cc rc) (withJ v0 ec cc rc).thisAddress strat 216
  have hue : strategySlot u strat 216 = strategySlot s strat 216 := by
    change u.storageWords _ = _
    rw [hju]
    change strategySlot z strat 216 = strategySlot s strat 216
    rw [hze]
    change (withJ v0 ec cc rc).storageWords _ = _
    rw [hj]
    exact stopSkim_stratSlot hI 216
  simpa only [hue] using he

/-- Actual public nonempty nondefault cash override stop advances the strategy
epoch exactly once; running is derived from public success. -/
theorem public_override_nonempty_cash_epoch_nat
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256} {s t : ContractState}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hcall : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
    (strategySlot t (strategyOf s) 216).val =
      (strategySlot s (strategyOf s) 216).val + 1 := by
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  have h : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t := by
    simpa only [IdleCDOEpochVariant.stopEpoch] using hcall
  rw [stopEpoch_segments] at h
  obtain ⟨hrunning,x,hjx,h1⟩ := stopS0_override_running_success hInterest hI h
  obtain ⟨e,c,r,hx⟩ := hjx.exists'
  subst x
  have hix := stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  have hC : stratTok s (strategyOf s) IdleCreditVault.idleCDO.slot = s.thisAddress :=
    hi.deployment.cdo.strat_cdo
  have hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strategyOf s :=
    hi.deployment.cdo.stratTok_eq
  have hUT : strategyOf s ≠ stratTok s (strategyOf s) IdleCreditVault.underlyingToken.slot := by
    change strategyOf s ≠ wordToAddress (s.storageWords (.scoped (strategyOf s).toNat (.addr 204)))
    rw [hi.deployment.cdo.strat_tok]
    exact hi.deployment.cdo.strat_ne_tok
  have he := stopS1_running_nonempty_cash_epoch_nat
    (href_of_keep href (keep_withJ s e c r)) hix hC hST hUT hP hM hrunning hnd h1
  simpa only [StopValuesSupport.strategySlot, withJ_storageWords] using he

/-- The actual preparation effect changes only its current epoch rate key. -/
theorem preparation_hop_other_rate_frame {v z : ContractState} {strat tok : Address}
    (interest e : Uint256)
    (hz : Jrnl (stopPrepareApr0HopState v strat tok interest) z)
    (he : e ≠ epoch (v.enterHop v.thisAddress strat)) :
    strategyRate z strat e = strategyRate v strat e := by
  change z.storageWords _ = _
  rw [hz]
  change strategyRate (stopPrepareApr0HopState v strat tok interest) strat e = _
  unfold stopPrepareApr0HopState
  rw [hop_strategyRate]
  change (apr0CommitState (v.enterHop v.thisAddress strat)
    ((v.enterHop v.thisAddress strat).readSlot 218)
    (stopPrepareApr0HopValues v strat tok interest).1).readMapUint 220 e = _
  unfold apr0CommitState
  split <;> simp [ContractState.readMapUint, ContractState.writeSlot,
    ContractState.writeMapUint, ContractState.storageMapUint,
    IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.pendingWithdraws,
    IdleCreditVault.epochNumber, IdleCreditVault.apr0RateByEpoch, epoch] at he ⊢
  all_goals aesop

/-- A complete generated nondefault cash override stop preserves every rate
key other than the original epoch, including all historical keys. -/
theorem public_override_nonempty_cash_other_rate_frame
    {ctx : Contracts.ExecutableCallContext} {interest e : Uint256} {s t : ContractState}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (he : e ≠ epoch (strategyView s))
    (hcall : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
    strategyRate t (strategyOf s) e = strategyRate s (strategyOf s) e := by
  obtain ⟨v,z,hv,hprepare,hbucket,hepoch,hfinal⟩ :=
    public_override_preparation_bucket_and_final_rate hi hInterest hn href hP hM hnd hcall
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  have hk := (keep_stopSkim hI).of_jrnl hv
  have hvi := stopInv_of_keep hI hk
    (((stopJrnl_readSlot hv _).trans (stopSkim_readSlot hI _)).trans hI.base.pb0)
  have hc : stratTok v (strategyOf s) IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped (strategyOf s).toNat (.addr IdleCreditVault.idleCDO.slot))
      (natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hi.deployment.cdo.strat_cdo
  have hst : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strategyOf s := by
    change wordToAddress _ = _
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hi.deployment.cdo.stratTok_eq
  have hp : v.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
    rw [hv]
    exact (stopSkim_stratSlot hI _).trans_ne hP
  have hz := (stopPrepareApr0Hop_success (href_of_keep href hk) hvi hc hst hp hprepare).2
  have hother := preparation_hop_other_rate_frame interest e hz (by rw [hepoch]; exact he)
  rw [hfinal e, hother]
  change v.storageWords _ = _
  rw [hv]
  exact underlying_strategyRate s (strategyOf s) _ _ _ hI.base.this_ne_strat

/-- Transaction-boundary freshness survives the nonempty cash override stop.
A default final state satisfies the guard; otherwise exact epoch advancement
places the only written key strictly below the final current epoch. -/
theorem public_override_nonempty_cash_preserves_Apr0RateFresh
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256} {s t : ContractState}
    (hi : InvInterface.InvFacts s) (hf : Apr0RateFresh s)
    (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hcall : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
    Apr0RateFresh t := by
  intro hnd e hge
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  have hstop : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t := by
    simpa only [IdleCDOEpochVariant.stopEpoch] using hcall
  have hrel := (stopEpoch_frame ctx (strategyOf s) (tokenOf s) (aaOf s) 0 interest 0)
    s () t hI hstop
  have hstrategy : strategyOf t = strategyOf s := by
    change t.readAddrSlot IdleCDOEpochVariant.strategy.slot = _
    exact hrel.2.base.strat_eq
  have hep := public_override_nonempty_cash_epoch_nat hi hInterest href hP hM hnd hcall
  have htEpoch : epoch (strategyView t) = strategySlot t (strategyOf s) 216 := by
    simp [epoch, strategyView, hstrategy, ContractState.readSlot, ContractState.storage,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StopValuesSupport.strategySlot]
  have hsEpoch : epoch (strategyView s) = strategySlot s (strategyOf s) 216 := rfl
  rw [htEpoch, hep, ← hsEpoch] at hge
  have he : e ≠ epoch (strategyView s) := by
    intro heq
    rw [heq] at hge
    omega
  have hr := public_override_nonempty_cash_other_rate_frame hi hInterest hn href hP hM hnd he hcall
  have htRate : (strategyView t).readMapUint 220 e = strategyRate t (strategyOf s) e := by
    simp [strategyView, hstrategy, ContractState.readMapUint, ContractState.storageMapUint,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      strategyRate, StorageKey.isPlainNonSlot, IdleCreditVault.apr0RateByEpoch]
  rw [htRate, hr]
  exact hf hn e (by omega)

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
