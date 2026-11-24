import ParetoCreditVault.Audit.Verity.Source.Steps.StopRateCarry
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCashEndValues
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def CashStrategyEndValues (s : ContractState) (strat tok : Address) (apr pendingFees gross epoch : Uint256)
    (t : ContractState) : Prop :=
  let settled := stopCashSettlementState s strat tok pendingFees gross
  strategySlot t strat IdleCreditVault.pendingWithdraws.slot = 0 ∧
  strategySlot t strat IdleCreditVault.unscaledApr.slot = apr ∧
  strategySlot t strat IdleCreditVault.lastApr.slot = stopScaledAprValue apr
    (settled.readSlot IdleCDOEpochVariant.epochDuration.slot) (settled.readSlot IdleCDOEpochVariant.bufferPeriod.slot) ∧
  strategySlot t strat IdleCreditVault.apr0TotalPrincipal.slot = strategySlot s strat IdleCreditVault.apr0TotalPrincipal.slot ∧
  strategyRate t strat epoch = strategyRate s strat epoch

theorem cashTail_strategy_other {strat tok aa : Address} {s : ContractState} (apr pendingFees gross : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (n : Nat) (h1 : n ≠ IdleCreditVault.unscaledApr.slot) (h2 : n ≠ IdleCreditVault.lastApr.slot)
    (h3 : n ≠ 213) (h4 : n ≠ 216) (h5 : n ≠ 103) :
    strategySlot (stopCashTailState s strat tok apr pendingFees gross) strat n =
      strategySlot (stopCollectFullHopState s strat) strat n := by
  have hf := keep_stopCashFunding pendingFees gross hI hUT
  have hc := keep_stopCollectFullHop hI hUT
  unfold stopCashTailState
  rw [stopCashFinishState_eq, finish_other _ _ _ _ _ n h1 h2 h3 h4 h5]
  unfold stopCashSettlementState
  rw [cashAccounting_strategySlot _ _ _ _ _ (by rw [hf.this_eq]; exact hI.base.this_ne_strat) n]
  unfold stopCashFundingState stopPerfChargeState stopCashPayState
  rw [writeSlot_strategySlot, transferFee_strategySlot _ strat _ (by rw [hc.this_eq]; exact hI.base.this_ne_strat) n]

theorem cashTail_strategy_values {strat tok aa : Address} {s : ContractState} (apr pendingFees gross epoch : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    CashStrategyEndValues s strat tok apr pendingFees gross epoch
      (stopCashTailState s strat tok apr pendingFees gross) := by
  have hk := keep_stopCashSettlement pendingFees gross hI hUT
  have hn : (stopCashSettlementState s strat tok pendingFees gross).thisAddress ≠ strat := by
    rw [hk.this_eq]; exact hI.base.this_ne_strat
  have hf := keep_stopCashFunding pendingFees gross hI hUT
  have hc := keep_stopCollectFullHop hI hUT
  unfold CashStrategyEndValues
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cashTail_strategy_other apr pendingFees gross hI hUT _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact collectHop_pending s strat hUT
  · unfold stopCashTailState
    rw [stopCashFinishState_eq]
    exact finish_unscaled _ _ _ _ _
  · unfold stopCashTailState
    rw [stopCashFinishState_eq]
    exact finish_scaled _ _ _ _ _ hn
  · rw [cashTail_strategy_other apr pendingFees gross hI hUT _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact collectHop_other s strat hUT _ (by decide)
  · unfold stopCashTailState
    rw [stopCashFinishState_eq, finish_rate]
    unfold stopCashSettlementState
    rw [cashAccounting_strategyRate _ _ _ _ _ epoch (by rw [hf.this_eq]; exact hI.base.this_ne_strat)]
    unfold stopCashFundingState stopPerfChargeState stopCashPayState
    rw [writeSlot_strategyRate, transferFee_strategyRate _ strat _ epoch (by rw [hc.this_eq]; exact hI.base.this_ne_strat)]
    exact collectHop_rate s strat epoch

theorem cashStrategyEndValues_jrnl {s X t : ContractState} {strat tok : Address}
    {apr pendingFees gross epoch : Uint256}
    (hv : CashStrategyEndValues s strat tok apr pendingFees gross epoch X) (hj : Jrnl X t) :
    CashStrategyEndValues s strat tok apr pendingFees gross epoch t := by
  have sw (k : StorageKey) : t.storageWords k = X.storageWords k := by
    rw [hj]
  unfold CashStrategyEndValues at hv ⊢
  dsimp only at hv ⊢
  exact ⟨(sw _).trans hv.1, (sw _).trans hv.2.1, (sw _).trans hv.2.2.1,
    (sw _).trans hv.2.2.2.1, (sw _).trans hv.2.2.2.2⟩
end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
