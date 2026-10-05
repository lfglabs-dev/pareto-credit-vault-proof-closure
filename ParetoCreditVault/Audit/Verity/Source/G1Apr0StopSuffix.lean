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

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
