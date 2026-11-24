import ParetoCreditVault.Audit.Verity.Source.Steps.StopRateCarry
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseEndValues
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def CloseStrategyEndValues (s : ContractState) (strat tok : Address) (apr pendingFees borrowed gross epoch : Uint256)
    (t : ContractState) : Prop :=
  let settled := stopCloseSettlementState s strat tok pendingFees borrowed gross
  strategySlot t strat IdleCreditVault.pendingWithdraws.slot = 0 ∧
  strategySlot t strat IdleCreditVault.unscaledApr.slot = apr ∧
  strategySlot t strat IdleCreditVault.lastApr.slot = stopScaledAprValue apr
    (settled.readSlot IdleCDOEpochVariant.epochDuration.slot) (settled.readSlot IdleCDOEpochVariant.bufferPeriod.slot) ∧
  strategySlot t strat IdleCreditVault.apr0TotalPrincipal.slot = strategySlot s strat IdleCreditVault.apr0TotalPrincipal.slot ∧
  strategyRate t strat epoch = strategyRate s strat epoch

theorem closeTail_strategy_other {strat tok aa : Address} {s : ContractState} (apr pendingFees borrowed gross : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (n : Nat) (h1 : n ≠ IdleCreditVault.unscaledApr.slot) (h2 : n ≠ IdleCreditVault.lastApr.slot)
    (h3 : n ≠ 213) (h4 : n ≠ 216) (h5 : n ≠ 103) :
    strategySlot (stopCloseTailState s strat tok apr pendingFees borrowed gross) strat n =
      strategySlot (stopCollectFullHopState s strat) strat n := by
  have hf := keep_stopCloseFunding pendingFees borrowed gross hI hUT
  have hc := keep_stopCollectFullHop hI hUT
  unfold stopCloseTailState
  rw [closeFinish_strategySlot, finish_other _ _ _ _ _ n h1 h2 h3 h4 h5]
  unfold stopCloseSettlementState
  rw [cashAccounting_strategySlot _ _ _ _ _ (by rw [hf.this_eq]; exact hI.base.this_ne_strat) n]
  unfold stopCloseFundingState stopPerfChargeState
  rw [writeSlot_strategySlot, underlying_strategySlot _ strat _ _ (by
    rw [(keep_stopCashPay pendingFees hI hUT).this_eq]; exact hI.base.this_ne_strat) n]
  unfold stopCashPayState
  rw [transferFee_strategySlot _ strat _ (by rw [hc.this_eq]; exact hI.base.this_ne_strat) n]

theorem closeTail_strategy_values {strat tok aa : Address} {s : ContractState} (apr pendingFees borrowed gross epoch : Uint256)
    (hI : StopInv strat tok aa s) (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    CloseStrategyEndValues s strat tok apr pendingFees borrowed gross epoch
      (stopCloseTailState s strat tok apr pendingFees borrowed gross) := by
  have hk := keep_stopCloseSettlement pendingFees borrowed gross hI hUT
  have hn : (stopCloseSettlementState s strat tok pendingFees borrowed gross).thisAddress ≠ strat := by
    rw [hk.this_eq]; exact hI.base.this_ne_strat
  have hf := keep_stopCloseFunding pendingFees borrowed gross hI hUT
  have hc := keep_stopCollectFullHop hI hUT
  unfold CloseStrategyEndValues
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [closeTail_strategy_other apr pendingFees borrowed gross hI hUT _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact collectHop_pending s strat hUT
  · unfold stopCloseTailState
    rw [closeFinish_strategySlot]
    exact finish_unscaled _ _ _ _ _
  · unfold stopCloseTailState
    rw [closeFinish_strategySlot]
    exact finish_scaled _ _ _ _ _ hn
  · rw [closeTail_strategy_other apr pendingFees borrowed gross hI hUT _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact collectHop_other s strat hUT _ (by decide)
  · unfold stopCloseTailState
    rw [closeFinish_strategyRate, finish_rate]
    unfold stopCloseSettlementState
    rw [cashAccounting_strategyRate _ _ _ _ _ epoch (by rw [hf.this_eq]; exact hI.base.this_ne_strat)]
    unfold stopCloseFundingState stopPerfChargeState
    rw [writeSlot_strategyRate, underlying_strategyRate _ strat _ _ epoch (by
      rw [(keep_stopCashPay pendingFees hI hUT).this_eq]; exact hI.base.this_ne_strat)]
    unfold stopCashPayState
    rw [transferFee_strategyRate _ strat _ epoch (by rw [hc.this_eq]; exact hI.base.this_ne_strat)]
    exact collectHop_rate s strat epoch

theorem closeStrategyEndValues_jrnl {s X t : ContractState} {strat tok : Address}
    {apr pendingFees borrowed gross epoch : Uint256}
    (hv : CloseStrategyEndValues s strat tok apr pendingFees borrowed gross epoch X) (hj : Jrnl X t) :
    CloseStrategyEndValues s strat tok apr pendingFees borrowed gross epoch t := by
  have sw (k : StorageKey) : t.storageWords k = X.storageWords k := by
    rw [hj]
  unfold CloseStrategyEndValues at hv ⊢
  dsimp only at hv ⊢
  exact ⟨(sw _).trans hv.1, (sw _).trans hv.2.1, (sw _).trans hv.2.2.1,
    (sw _).trans hv.2.2.2.1, (sw _).trans hv.2.2.2.2⟩
end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
