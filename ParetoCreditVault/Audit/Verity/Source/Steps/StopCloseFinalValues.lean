import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseEndValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopScopeCarry
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseStrategyValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideCash
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Cash
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem closeEndValues_jrnl {s X t : ContractState} {strat tok : Address} {apr pendingFees borrowed gross : Uint256}
    (hv : CloseEndValues s strat tok apr pendingFees borrowed gross X) (hj : Jrnl X t) :
    CloseEndValues s strat tok apr pendingFees borrowed gross t := by
  unfold CloseEndValues at hv ⊢
  dsimp only at hv ⊢
  exact ⟨(stopJrnl_readSlot hj _).trans hv.1,
    (stopJrnl_readSlot hj _).trans hv.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.2.2.2.1,
    (stopJrnl_readSlot hj _).trans hv.2.2.2.2.2.2.2⟩
end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo
open StopValuesSupport
theorem stopEpoch_close_values {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hReady : StopClosePullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 1 0 s = .success () t) :

    let pref := stopClosePrefixState s strat tok
    let amount := EVM.Uint256.add (stopCloseExpected s strat tok)
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
    CloseEndValues (stopPullState pref strat amount) strat tok apr
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (stopCloseBorrowed s strat tok) (stopCloseGross s strat tok) t ∧
    CloseStrategyEndValues (stopPullState pref strat amount) strat tok apr
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (stopCloseBorrowed s strat tok) (stopCloseGross s strat tok)
      (strategySlot s strat IdleCreditVault.epochNumber.slot) t := by
  let pref := stopClosePrefixState s strat tok
  let amount := EVM.Uint256.add (stopCloseExpected s strat tok)
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
  have hk := keep_stopClosePrefix hI
  have hip : StopInv strat tok aa pref := stopInv_of_keep hI hk (stopClosePrefix_pb0 hI)
  have hku := keep_stopPull amount hip
  have hiu := pull_stopInv amount hip
  have hut : strat ≠ stratTok (stopPullState pref strat amount) strat IdleCreditVault.underlyingToken.slot := by
    rw [addrKeep_stratTok hku strat hip.base.this_ne_strat,
      addrKeep_stratTok hk strat hI.base.this_ne_strat]
    exact hUT
  have hj := stopEpoch_close_success href hI hST hC hUT hP hReady h
  exact ⟨closeEndValues_jrnl (closeTail_cdo_values apr _ _ _ hiu hut) hj,
    closeStrategyEndValues_jrnl (closeTail_strategy_values apr _ _ _ _ hiu hut) hj⟩
end ParetoCreditVault.Audit.Verity.Source.Steps
