import ParetoCreditVault.Audit.Verity.Source.G1Apr0StopAnchor
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCashStrategyValues

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Steps StepsCdo Cdo Strategy Invariant Steps.StopValuesSupport

/-- Underlying token funding cannot write strategy APR0 rate keys. -/
theorem underlyingsFrom_strategy_rate_frame (s : ContractState) (strat src dst : Address)
    (amount epoch : Uint256) (hne : s.thisAddress ≠ strat) :
    strategyRate (underlyingsFromState s src dst amount) strat epoch =
      strategyRate s strat epoch := by
  unfold underlyingsFromState strategyRate
  split
  · rfl
  · apply hopEffect_sw (.scoped strat.toNat (.mapUint IdleCreditVault.apr0RateByEpoch.slot epoch))
      (by simp [OwnAlias, natne hne.symm]) (by simp [HopKey, StorageKey.isPlainNonSlot])
    by_cases hc : strat.toNat = (s.readAddrSlot tokenAddrSlot).toNat
    all_goals simp only [toInner, hc, if_true, if_false]
    all_goals apply erc20TransferFromState_sw <;> simp

/-- Actual successful self-call funding preserves every strategy APR0 rate. -/
theorem generated_stop_pull_rate_frame {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {amount : Uint256} {s u : ContractState}
    (hI : StopInv strat tok aa s)
    (hp : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx amount) s = .success () u) :
    ∀ epoch, strategyRate u strat epoch = strategyRate s strat epoch := by
  have hj := stopPull_success hI hp
  intro epoch
  have hw : u.storageWords = (stopPullState s strat amount).storageWords := by rw [hj]
  change u.storageWords _ = s.storageWords _
  rw [hw]
  change strategyRate (stopPullState s strat amount) strat epoch = strategyRate s strat epoch
  unfold stopPullState
  exact underlyingsFrom_strategy_rate_frame _ strat _ _ amount epoch hI.base.this_ne_strat

/-- The complete generated funded cash suffix preserves every rate key,
including the preparation epoch. Collection, fees, accounting, strategy
deposit and APR updates are included. The successful funding branch is explicit. -/
theorem generated_funded_cash_stop_suffix_rate_frame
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
    ∀ epoch, strategyRate t strat epoch = strategyRate s strat epoch := by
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
  intro epoch
  have hv := cashStrategyEndValues_jrnl
    (cashTail_strategy_values apr pendingFees gross epoch hf.2 hut) ht
  exact hv.2.2.2.2.trans (generated_stop_pull_rate_frame hI hp epoch)

/-- The generated cash accrual segment reaches S3 without changing any APR0
rate key; this links the preparation continuation to the funded suffix frame. -/
theorem generated_cash_accrual_rate_frame
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr interest pendingFees expected borrowed gross amount pending : Uint256}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopS2 ctx apr 0 false strat interest pendingFees expected borrowed gross false amount pending
      PUnit.unit s = .success () t) :
    ∃ u, (∀ epoch, strategyRate u strat epoch = strategyRate s strat epoch) ∧
      stopS3 ctx apr false strat pendingFees expected borrowed gross false amount
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t := by
  obtain ⟨u,hj,hsuffix⟩ := stopS2_cash_noLoss_success href hI hST h
  refine ⟨u,?_,hsuffix⟩
  intro epoch
  have hw : u.storageWords = (stopAccrualState s strat gross pendingFees).storageWords := by rw [hj]
  change u.storageWords _ = s.storageWords _
  rw [hw]
  change strategyRate (stopAccrualState s strat gross pendingFees) strat epoch = strategyRate s strat epoch
  unfold stopAccrualState managementAccruedState
  simp only [writeSlot_strategyRate]

/-- The original generated default handler establishes the default flag.
This is a transition result, independent of the vacuous freshness guard. -/
theorem generated_nonprogrammable_default_handler_flag {ctx : Contracts.ExecutableCallContext}
    {funds : Uint256} {s t : ContractState}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (h : IdleCDOEpochVariant._handleBorrowerDefault ctx funds s = .success () t) :
    t.readSlot IdleCDOEpochVariant.defaulted.slot = 1 := by
  simp only [IdleCDOEpochVariant._handleBorrowerDefault, IdleCDOEpochVariant._pause,
    IdleCDOEpochVariant._msgSender] at h
  vrun
  all_goals simp_all [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
    withEvent,withCallsRd,mapState, IdleCDOEpochVariant.defaulted,
    IdleCDOEpochVariant.isProgrammableBorrower,IdleCDOEpochVariant.isEpochRunning,
    IdleCDOEpochVariant.allowAAWithdrawRequest,IdleCDOEpochVariant.allowBBWithdrawRequest,
    IdleCDOEpochVariant._paused]
  have h := hs
  vrun
  all_goals simp_all [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
    withEvent,withCallsRd,mapState,IdleCDOEpochVariant._paused,IdleCDOEpochVariant.defaulted]

/-- A successful S4 with a nondefault final boundary must have taken the
actual successful borrower-funding branch. Reverting funding runs the default
handler on the pre-state and cannot yield a nondefault boundary. -/
theorem generated_nondefault_stop_funding_success
    {ctx : Contracts.ExecutableCallContext} {strat : Address}
    {apr pendingFees expected borrowed gross amount pending toPull : Uint256}
    {s t : ContractState}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (h : stopS4 ctx apr false strat pendingFees expected borrowed gross false amount pending
      0 0 toPull s = .success () t) :
    ∃ u, Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx toPull) s = .success () u := by
  unfold stopS4 at h
  rcases tryWith_success.mp h with ⟨v,u,hfund,hsuffix⟩ | ⟨msg,u,hrevert,hcatch⟩
  · cases v
    exact ⟨u,hfund⟩
  · have h := hcatch
    peel requested q hadd
    obtain ⟨ha,hq⟩ := addU_success.mp hadd
    subst q
    have hd := generated_nonprogrammable_default_handler_flag hpb h
    rw [hd] at hnd
    exact False.elim ((by decide : (1 : Uint256) ≠ 0) hnd)

/-- Nondefault final boundaries discharge funding success for the complete
cash/no-loss suffix rate frame. No successful-funding premise is needed. -/
theorem generated_nondefault_cash_stop_suffix_rate_frame
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr pendingFees expected borrowed gross amount : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (h : stopS3 ctx apr false strat pendingFees expected borrowed gross false amount
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 s = .success () t) :
    ∀ epoch, strategyRate t strat epoch = strategyRate s strat epoch := by
  have h4 := stopS3_pb0_success hI.base.pb0 h
  obtain ⟨u,hfund⟩ := generated_nondefault_stop_funding_success hI.base.pb0 hnd h4
  exact generated_funded_cash_stop_suffix_rate_frame href hI hST hC hUT hfund h

/-- From the preparation continuation to the real final stop boundary, cash
mode and zero loss preserve all APR0 rates. Nondefault final state discharges
the borrower-funding branch; intermediate wiring is derived from generated
accrual, not supplied as a transport hypothesis. -/
theorem generated_nondefault_prepared_stop_suffix_rate_frame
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
    ∀ epoch, strategyRate t strat epoch = strategyRate s strat epoch := by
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
  have hr := generated_nondefault_cash_stop_suffix_rate_frame
    (href_of_keep href hk) hwi hwst hwc hwut hnd hsuffix
  intro epoch
  refine (hr epoch).trans ?_
  change w.storageWords _ = s.storageWords _
  rw [hj]
  rfl

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
