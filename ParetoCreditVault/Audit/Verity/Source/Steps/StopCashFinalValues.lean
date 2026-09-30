import ParetoCreditVault.Audit.Verity.Source.Steps.StopCashEndValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopScopeCarry
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCashStrategyValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideCash
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Cash
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem addrKeep_stratTok {s u : ContractState} (hk : AddrKeep s u) (strat : Address)
    (hne : s.thisAddress ≠ strat) (n : Nat) : stratTok u strat n = stratTok s strat n := by
  unfold stratTok
  rw [hk.keys (.scoped strat.toNat (.addr n)) (natne hne.symm)]

theorem cashEndValues_jrnl {s X t : ContractState} {strat tok : Address} {apr pendingFees gross : Uint256}
    (hv : CashEndValues s strat tok apr pendingFees gross X) (hj : Jrnl X t) :
    CashEndValues s strat tok apr pendingFees gross t := by
  unfold CashEndValues at hv ⊢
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
theorem stopEpoch_normal_cash_values {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopNormalCashPullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :

    let pref := stopNormalCashPrefixState s strat tok
    let amount := EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
    CashEndValues (stopPullState pref strat amount) strat tok apr
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) t ∧
    CashStrategyEndValues (stopPullState pref strat amount) strat tok apr
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
      (strategySlot s strat IdleCreditVault.epochNumber.slot) t := by
  let pref := stopNormalCashPrefixState s strat tok
  let amount := EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
  have hk := keep_stopNormalCashPrefix hI
  have hip : StopInv strat tok aa pref := stopInv_of_keep hI hk (stopNormalCashPrefix_pb0 hI)
  have hku := keep_stopPull amount hip
  have hiu := pull_stopInv amount hip
  have hut : strat ≠ stratTok (stopPullState pref strat amount) strat IdleCreditVault.underlyingToken.slot := by
    rw [addrKeep_stratTok hku strat hip.base.this_ne_strat,
      addrKeep_stratTok hk strat hI.base.this_ne_strat]
    exact hUT
  have hj := stopEpoch_normal_cash_success href hI hST hC hUT hP hM hReady h
  exact ⟨cashEndValues_jrnl (cashTail_cdo_values apr _ _ hiu hut) hj,
    cashStrategyEndValues_jrnl (cashTail_strategy_values apr _ _ _ hiu hut) hj⟩
theorem stopEpoch_override_cash_values {ctx : Contracts.ExecutableCallContext}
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

    let pref := stopOverridePrefixState s strat tok interest
    let amount := EVM.Uint256.add interest (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
    CashEndValues (stopPullState pref strat amount) strat tok 0 (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) (interest) t ∧
    CashStrategyEndValues (stopPullState pref strat amount) strat tok 0 (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) (interest)
      (strategySlot s strat IdleCreditVault.epochNumber.slot) t := by
  let pref := stopOverridePrefixState s strat tok interest
  let amount := EVM.Uint256.add interest (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
  have hk := keep_stopOverridePrefix interest hI
  have hip : StopInv strat tok aa pref := stopInv_of_keep hI hk (stopOverridePrefix_pb0 interest hI)
  have hku := keep_stopPull amount hip
  have hiu := pull_stopInv amount hip
  have hut : strat ≠ stratTok (stopPullState pref strat amount) strat IdleCreditVault.underlyingToken.slot := by
    rw [addrKeep_stratTok hku strat hip.base.this_ne_strat,
      addrKeep_stratTok hk strat hI.base.this_ne_strat]
    exact hUT
  have hj := stopEpoch_override_cash_success hi href hI hST hC hUT hP hM hReady h
  exact ⟨cashEndValues_jrnl (cashTail_cdo_values 0 _ _ hiu hut) hj,
    cashStrategyEndValues_jrnl (cashTail_strategy_values 0 _ _ _ hiu hut) hj⟩

theorem stopEpoch_apr0_cash_values {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopApr0CashPullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :

    let pref := stopApr0PrefixState s strat tok
    let amount := EVM.Uint256.add (stopApr0PreparedValues s strat tok).2.2 ((stopApr0PreparationState s strat tok).storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
    CashEndValues (stopPullState pref strat amount) strat tok apr ((stopApr0PreparedValues s strat tok).2.1) ((stopApr0PreparedValues s strat tok).2.2) t ∧
    CashStrategyEndValues (stopPullState pref strat amount) strat tok apr ((stopApr0PreparedValues s strat tok).2.1) ((stopApr0PreparedValues s strat tok).2.2)
      (strategySlot s strat IdleCreditVault.epochNumber.slot) t := by
  let pref := stopApr0PrefixState s strat tok
  let amount := EVM.Uint256.add (stopApr0PreparedValues s strat tok).2.2 ((stopApr0PreparationState s strat tok).storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
  have hk := keep_stopApr0Prefix hI
  have hip : StopInv strat tok aa pref := stopInv_of_keep hI hk (stopApr0Prefix_pb0 hI)
  have hku := keep_stopPull amount hip
  have hiu := pull_stopInv amount hip
  have hut : strat ≠ stratTok (stopPullState pref strat amount) strat IdleCreditVault.underlyingToken.slot := by
    rw [addrKeep_stratTok hku strat hip.base.this_ne_strat,
      addrKeep_stratTok hk strat hI.base.this_ne_strat]
    exact hUT
  have hj := stopEpoch_apr0_cash_success href hI hST hC hUT hP hM hReady h
  exact ⟨cashEndValues_jrnl (cashTail_cdo_values apr _ _ hiu hut) hj,
    cashStrategyEndValues_jrnl (cashTail_strategy_values apr _ _ _ hiu hut) hj⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
