import ParetoCreditVault.Audit.Verity.Source.G1Apr0EpochAccounting
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open Steps.StopValuesSupport Steps Apr0Full Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

/-- A parked strategy APR0 receipt word, with all offsets included. -/
def strategyAccountWord (s : ContractState) (strat user : Address) (offset : Nat) : Uint256 :=
  s.storageWords (.scoped strat.toNat (.mapChain 219 [user.toNat] offset))

theorem hop_strategyAccountWord (s : ContractState) (strat : Address) (f : ContractState → ContractState) (user : Address) (offset : Nat) :
    strategyAccountWord (hopEffect s strat f) strat user offset =
      (f (s.enterHop s.thisAddress strat)).readMapChain 219 [user.toNat] offset := by
  exact ContractState.exitHop_scoped_callee s _ s.thisAddress strat _ (by rfl)

theorem writeSlot_strategyAccountWord (s : ContractState) (strat : Address) (user : Address) (offset : Nat) (m : Nat) (v : Uint256) :
    strategyAccountWord (s.writeSlot m v) strat user offset = strategyAccountWord s strat user offset := by
  simp [strategyAccountWord, ContractState.writeSlot]

theorem flags_strategyAccountWord (s : ContractState) (strat : Address) (user : Address) (offset : Nat) :
    strategyAccountWord (stopCashFlagsState s) strat user offset = strategyAccountWord s strat user offset := by
  simp only [stopCashFlagsState]
  split <;> simp only [writeSlot_strategyAccountWord]

theorem setApr_account (s : ContractState) (strat : Address) (apr : Uint256) (user : Address) (offset : Nat) :
    strategyAccountWord (stopSetScaledAprState s strat apr) strat user offset = strategyAccountWord s strat user offset := by
  unfold stopSetScaledAprState
  rw [hop_strategyAccountWord]
  simp [stopAprState, ContractState.readMapChain, ContractState.storageMapChain,
    ContractState.writeSlot, ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords, strategyAccountWord]

theorem deposit_account (s : ContractState) (strat : Address) (amount : Uint256) (user : Address) (offset : Nat) :
    strategyAccountWord (stopStrategyDepositState s strat amount) strat user offset = strategyAccountWord s strat user offset := by
  unfold stopStrategyDepositState
  rw [hop_strategyAccountWord]
  have hp := strategyDepositState_sw (s.enterHop s.thisAddress strat) amount
    (.mapChain 219 [user.toNat] offset) (by simp [OwnAlias]) trivial
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  exact hp

theorem finish_account (s : ContractState) (strat : Address) (apr net deposit : Uint256) (user : Address) (offset : Nat) :
    strategyAccountWord (stopFinishWithDepositState s strat apr net deposit) strat user offset = strategyAccountWord s strat user offset := by
  unfold stopFinishWithDepositState
  rw [flags_strategyAccountWord, setApr_account, writeSlot_strategyAccountWord, deposit_account, writeSlot_strategyAccountWord]

theorem underlying_strategyAccountWord (s : ContractState) (strat dst : Address) (amount : Uint256) (user : Address) (offset : Nat)
    (hne : s.thisAddress ≠ strat) :
    strategyAccountWord (underlyingsToState s dst amount) strat user offset = strategyAccountWord s strat user offset := by
  unfold underlyingsToState strategyAccountWord
  split
  · rfl
  · apply hopEffect_sw (.scoped strat.toNat (.mapChain 219 [user.toNat] offset))
      (by simp [OwnAlias, natne hne.symm]) (by simp [HopKey, StorageKey.isPlainNonSlot])
    by_cases hc : strat.toNat = (s.readAddrSlot tokenAddrSlot).toNat
    all_goals simp only [toInner, hc, if_true, if_false]
    all_goals apply erc20TransferState_sw <;> simp

theorem transferFee_strategyAccountWord (s : ContractState) (strat : Address) (amount : Uint256) (user : Address) (offset : Nat)
    (hne : s.thisAddress ≠ strat) :
    strategyAccountWord (stopTransferFeeState s amount) strat user offset = strategyAccountWord s strat user offset := by
  unfold stopTransferFeeState
  dsimp only
  rw [underlying_strategyAccountWord _ strat _ _ user offset (by rw [stopUnderlyingsTo_thisAddress]; exact hne),
    underlying_strategyAccountWord _ strat _ _ user offset hne]

theorem accounting_strategyAccountWord (s : ContractState) (strat tok : Address) (user : Address) (offset : Nat) :
    strategyAccountWord (updateAccountingState sdEpoch s strat tok) strat user offset = strategyAccountWord s strat user offset := by
  apply updateAccounting_sw sdEpoch sdEpoch_sw
  simp [AccW]

theorem cashAccounting_strategyAccountWord (s : ContractState) (strat tok : Address) (gross pendingFees : Uint256) (user : Address) (offset : Nat)
    (hne : s.thisAddress ≠ strat) :
    strategyAccountWord (stopCashAccountingState s strat tok gross pendingFees) strat user offset = strategyAccountWord s strat user offset := by
  unfold stopCashAccountingState
  rw [writeSlot_strategyAccountWord, transferFee_strategyAccountWord]
  · simp only [accounting_strategyAccountWord, writeSlot_strategyAccountWord]
  · rw [(keep_updateAccounting sdEpoch keep_sdEpoch _ strat tok).this_eq]
    exact hne

theorem collectFull_account (s : ContractState) (user : Address) (offset : Nat) :
    (stopCollectFullState s).readMapChain 219 [user.toNat] offset =
      s.readMapChain 219 [user.toNat] offset := by
  simp only [stopCollectFullState]
  split
  · have hp := hopEffect_sw (s := s.writeSlot IdleCreditVault.pendingWithdraws.slot 0)
      (callee := s.readAddrSlot IdleCreditVault.underlyingToken.slot)
      (f := fun w => erc20TransferFromState w (s.readAddrSlot IdleCreditVault.idleCDO.slot) s.thisAddress
        (s.readSlot IdleCreditVault.pendingWithdraws.slot))
      (.mapChain 219 [user.toNat] offset) (by simp [OwnAlias]) trivial
      (by apply erc20TransferFromState_sw <;> simp [toInner])
    exact hp
  · simp [ContractState.readMapChain, ContractState.storageMapChain, ContractState.writeSlot]

theorem collectHop_account (s : ContractState) (strat : Address) (user : Address) (offset : Nat) :
    strategyAccountWord (stopCollectFullHopState s strat) strat user offset = strategyAccountWord s strat user offset := by
  unfold stopCollectFullHopState
  rw [hop_strategyAccountWord, collectFull_account]
  rfl
theorem cashTail_account_frame {strat tok aa : Address} {s : ContractState}
    (apr pendingFees gross : Uint256) (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (user : Address) (offset : Nat) :
    strategyAccountWord (stopCashTailState s strat tok apr pendingFees gross) strat user offset =
      strategyAccountWord s strat user offset := by
  have hf := keep_stopCashFunding pendingFees gross hI hUT
  have hc := keep_stopCollectFullHop hI hUT
  unfold stopCashTailState
  rw [stopCashFinishState_eq, finish_account]
  unfold stopCashSettlementState
  rw [cashAccounting_strategyAccountWord _ _ _ _ _ user offset
    (by rw [hf.this_eq]; exact hI.base.this_ne_strat)]
  unfold stopCashFundingState stopPerfChargeState
  rw [writeSlot_strategyAccountWord]
  unfold stopCashPayState
  rw [transferFee_strategyAccountWord _ strat _ user offset
    (by rw [hc.this_eq]; exact hI.base.this_ne_strat)]
  exact collectHop_account s strat user offset

theorem underlyingsFrom_strategy_account_frame (s : ContractState) (strat src dst : Address)
    (amount : Uint256) (user : Address) (offset : Nat) (hne : s.thisAddress ≠ strat) :
    strategyAccountWord (underlyingsFromState s src dst amount) strat user offset =
      strategyAccountWord s strat user offset := by
  unfold underlyingsFromState strategyAccountWord
  split
  · rfl
  · apply hopEffect_sw (.scoped strat.toNat (.mapChain 219 [user.toNat] offset))
      (by simp [OwnAlias, natne hne.symm]) (by simp [HopKey, StorageKey.isPlainNonSlot])
    by_cases hc : strat.toNat = (s.readAddrSlot tokenAddrSlot).toNat
    all_goals simp only [toInner, hc, if_true, if_false]
    all_goals apply erc20TransferFromState_sw <;> simp

/-- Actual successful self-call funding preserves every strategy APR0 rate. -/
theorem generated_stop_pull_account_frame {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {amount : Uint256} {s u : ContractState}
    (hI : StopInv strat tok aa s)
    (hp : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx amount) s = .success () u) :
    ∀ (user : Address) (offset : Nat), strategyAccountWord u strat user offset = strategyAccountWord s strat user offset := by
  have hj := stopPull_success hI hp
  intro user offset
  have hw : u.storageWords = (stopPullState s strat amount).storageWords := by rw [hj]
  change u.storageWords _ = s.storageWords _
  rw [hw]
  change strategyAccountWord (stopPullState s strat amount) strat user offset = strategyAccountWord s strat user offset
  unfold stopPullState
  exact underlyingsFrom_strategy_account_frame _ strat _ _ amount user offset hI.base.this_ne_strat

/-- The complete generated funded cash suffix preserves every account word,
including the preparation user offset. Collection, fees, accounting, strategy
deposit and APR updates are included. The successful funding branch is explicit. -/
theorem generated_funded_cash_stop_suffix_account_frame
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr pendingFees expected borrowed gross amount : Uint256} {s u t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hp : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx
      (EVM.Uint256.add amount
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) s = .success () u)
    (h : stopS3 ctx apr false strat pendingFees expected borrowed gross false amount
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 s = .success () t) :
    ∀ (user : Address) (offset : Nat), strategyAccountWord t strat user offset = strategyAccountWord s strat user offset := by
  have h4 := stopS3_pb0_success hI.base.pb0 h
  have h5 := stopS4_pull_success hp h4
  have hj := stopPull_success hI hp
  have hk := (keep_stopPull _ hI).of_jrnl hj
  have hf := stop_selfCall (stop_getFunds_frame ctx _) s () u hI hp
  have hc : stratTok u strat IdleCreditVault.idleCDO.slot = u.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hut : strat ≠ stratTok u strat IdleCreditVault.underlyingToken.slot := by
    rw [hf.1.tok2]
    exact hUT
  have hst : u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat :=
    (hf.1.addr_eq _).trans hST
  have hpending : u.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    obtain ⟨e,c,r,hu⟩ := hj.exists'
    rw [hu,withJ_storageWords]
    exact stopPull_pending _ hI
  rw [← hpending] at h5
  have ht := stopS5_cash_success (href_of_keep href hk) hf.2 hst hc hut h5
  intro user offset
  change t.storageWords _ = s.storageWords _
  rw [ht]
  change strategyAccountWord (stopCashTailState u strat tok apr pendingFees gross) strat user offset = _
  rw [cashTail_account_frame apr pendingFees gross hf.2 hut]
  exact generated_stop_pull_account_frame hI hp user offset

theorem generated_nondefault_cash_stop_suffix_account_frame
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr pendingFees expected borrowed gross amount : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (h : stopS3 ctx apr false strat pendingFees expected borrowed gross false amount
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 s = .success () t) :
    ∀ (user : Address) (offset : Nat), strategyAccountWord t strat user offset = strategyAccountWord s strat user offset := by
  have h4 := stopS3_pb0_success hI.base.pb0 h
  obtain ⟨u,hfund⟩ := generated_nondefault_stop_funding_success hI.base.pb0 hnd h4
  exact generated_funded_cash_stop_suffix_account_frame href hI hST hC hUT hfund h

/-- From the preparation continuation to the real final stop boundary, cash
mode and zero loss preserve all APR0 account words. Nondefault final state discharges
the borrower-funding branch; intermediate wiring is derived from generated
accrual, not supplied as a transport hypothesis. -/
theorem generated_nondefault_prepared_stop_suffix_account_frame
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr interest pendingFees expected borrowed gross amount pending : Uint256}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (h : stopS2 ctx apr 0 false strat interest pendingFees expected borrowed gross false amount pending
      PUnit.unit s = .success () t) :
    ∀ (user : Address) (offset : Nat), strategyAccountWord t strat user offset = strategyAccountWord s strat user offset := by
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
  have hr := generated_nondefault_cash_stop_suffix_account_frame
    (href_of_keep href hk) hwi hwst hwc hwut hnd hsuffix
  intro user offset
  refine (hr user offset).trans ?_
  change w.storageWords _ = s.storageWords _
  rw [hj]
  rfl

/-- Actual nonempty cash preparation and final rate in the same generated
non-closing stop segment. Intermediate address wiring and final funding are
derived; no preparation-to-exit account transport is assumed. -/
theorem stopS1_nonempty_cash_preparation_final_account
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {interest pendingFees : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (h : stopS1 ctx 0 interest 0 false strat pendingFees s = .success () t) :
    ∃ (v z : ContractState),
      Jrnl (skimState s tok) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat interest v =
        .success ((stopPrepareApr0HopValues v strat tok interest).2.2,
          (stopPrepareApr0HopValues v strat tok interest).2.1) z ∧
      (∀ (user : Address) (offset : Nat), strategyAccountWord t strat user offset = strategyAccountWord z strat user offset) := by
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
  have hc : stratTok (withJ v0 ec cc rc) strat IdleCreditVault.idleCDO.slot =
      (withJ v0 ec cc rc).thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hp : (withJ v0 ec cc rc).storageWords
      (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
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
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat interest >>= _)
    (withJ v0 ec cc rc) = .success () t at h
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
  have hfinal := generated_nondefault_prepared_stop_suffix_account_frame
    (href_of_keep href hksu) hui hust huc huut hnd h
  rw [hr] at hprepare
  refine ⟨withJ v0 ec cc rc,z,hj,hprepare,?_⟩
  intro user offset
  refine (hfinal user offset).trans ?_
  change u.storageWords _ = z.storageWords _
  rw [hju]

/-- The actual nonempty preparation inside a successful public cash override
stop has exactly the final stop's account words. This closes preparation-to-exit rate
transport for this generated public branch, without a transport premise. -/
theorem public_override_nonempty_cash_preparation_final_account
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256} {s t : ContractState}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hcall : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
    ∃ (x v z : ContractState),
      Jrnl s x ∧ Jrnl (skimState x (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      (∀ (user : Address) (offset : Nat), strategyAccountWord t (strategyOf s) user offset = strategyAccountWord z (strategyOf s) user offset) := by
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  have h : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t := by
    simpa only [IdleCDOEpochVariant.stopEpoch] using hcall
  rw [stopEpoch_segments] at h
  obtain ⟨x,hjx,h1⟩ := stopS0_override_success hInterest hI h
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
  obtain ⟨v,z,hjv,hprepare,hfinal⟩ := stopS1_nonempty_cash_preparation_final_account
    (href_of_keep href (keep_withJ s e c r)) hix hC hST hUT hP hM hnd h1
  exact ⟨withJ s e c r,v,z,hjx,hjv,hprepare,hfinal⟩

/-- Preparation writes bucket and rate fields, preserving every user receipt word. -/
theorem preparation_hop_account_frame (v : ContractState) (strat tok : Address)
    (interest : Uint256) (user : Address) (offset : Nat) :
    strategyAccountWord (stopPrepareApr0HopState v strat tok interest) strat user offset =
      strategyAccountWord v strat user offset := by
  unfold stopPrepareApr0HopState
  rw [hop_strategyAccountWord]
  change (apr0CommitState (v.enterHop v.thisAddress strat)
    ((v.enterHop v.thisAddress strat).readSlot 218)
    (stopPrepareApr0HopValues v strat tok interest).1).readMapChain 219 [user.toNat] offset = _
  unfold apr0CommitState
  split <;> simp [ContractState.readMapChain, ContractState.storageMapChain,
    ContractState.writeSlot, ContractState.writeMapUint, ContractState.enterHop,
    ContractState.switchSlotWorld, ContractState.withStorageWords, strategyAccountWord]

/-- Complete public nonempty nondefault cash override stop preserves the
principal, stamp and both settled credits of every user. -/
theorem public_override_nonempty_cash_account_frame
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256} {s t : ContractState}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hcall : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
    ∀ (user : Address) (offset : Nat),
      strategyAccountWord t (strategyOf s) user offset =
        strategyAccountWord s (strategyOf s) user offset := by
  obtain ⟨x,v,z,hjx,hjv,hprepare,hfinal⟩ :=
    public_override_nonempty_cash_preparation_final_account hi hInterest href hP hM hnd hcall
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  obtain ⟨logs,c,r,hx⟩ := hjx.exists'
  subst x
  have hix := stopInv_of_keep hI (keep_withJ s logs c r) hI.base.pb0
  have hk := (keep_stopSkim hix).of_jrnl hjv
  have hvi := stopInv_of_keep hix hk
    (((stopJrnl_readSlot hjv _).trans (stopSkim_readSlot hix _)).trans hix.base.pb0)
  have hc : stratTok v (strategyOf s) IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped (strategyOf s).toNat (.addr IdleCreditVault.idleCDO.slot))
      (natne hix.base.this_ne_strat.symm), hk.this_eq]
    exact hi.deployment.cdo.strat_cdo
  have hst : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strategyOf s := by
    change wordToAddress _ = _
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hi.deployment.cdo.stratTok_eq
  have hp : v.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
    rw [hjv]
    exact (stopSkim_stratSlot hix _).trans_ne hP
  have hz := (stopPrepareApr0Hop_success (href_of_keep
    (href_of_keep href (keep_withJ s logs c r)) hk) hvi hc hst hp hprepare).2
  intro user offset
  rw [hfinal user offset]
  change z.storageWords _ = _
  rw [hz]
  change strategyAccountWord (stopPrepareApr0HopState v (strategyOf s) (tokenOf s) interest)
    (strategyOf s) user offset = _
  rw [preparation_hop_account_frame]
  change v.storageWords _ = _
  rw [hjv]
  exact stopSkim_apr0_account_frame hix user offset

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
