import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossEndValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCashFinalValues
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo
open StopValuesSupport
theorem stopEpoch_loss_cash_values {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (hReady : StopLossCashPullReady ctx s strat tok loss)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :

    let pref := stopLossCashPrefixState s strat tok
    let preview := stopLossPreviewValue pref strat tok loss
    let amount := stopLossCashPullAmount s strat tok loss
    LossCashEndValues (stopPullState pref strat amount) strat tok apr preview.1
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) preview.2
      (strategySlot s strat IdleCreditVault.epochNumber.slot) t := by
  let pref := stopLossCashPrefixState s strat tok
  let preview := stopLossPreviewValue pref strat tok loss
  let amount := stopLossCashPullAmount s strat tok loss
  have hk := keep_stopLossCashPrefix hI
  have hip : StopInv strat tok aa pref := stopInv_of_keep hI hk (stopLossCashPrefix_pb0 hI)
  have hku := keep_stopPull amount hip
  have hiu := pull_stopInv amount hip
  have hut : strat ≠ stratTok (stopPullState pref strat amount) strat IdleCreditVault.underlyingToken.slot := by
    rw [addrKeep_stratTok hku strat hip.base.this_ne_strat,
      addrKeep_stratTok hk strat hI.base.this_ne_strat]
    exact hUT
  have hj := stopEpoch_loss_cash_success href hI hST hC hUT hP hM hL hReady h
  exact lossCashEndValues_jrnl
    (lossCashTail_values apr preview.1 _ _ preview.2 _ hiu hut) hj

theorem stopEpoch_loss_minted_values {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (hReady : StopLossMintPullReady ctx s strat tok loss)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :

    let pref := stopLossCashPrefixState s strat tok
    let preview := stopLossPreviewValue pref strat tok loss
    let amount := stopLossMintPullAmount s strat tok loss
    LossMintEndValues (stopPullState pref strat amount) strat tok aa apr preview.1
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) preview.2
      (strategySlot s strat IdleCreditVault.epochNumber.slot) t := by
  let pref := stopLossCashPrefixState s strat tok
  let preview := stopLossPreviewValue pref strat tok loss
  let amount := stopLossMintPullAmount s strat tok loss
  have hk := keep_stopLossCashPrefix hI
  have hip : StopInv strat tok aa pref := stopInv_of_keep hI hk (stopLossCashPrefix_pb0 hI)
  have hku := keep_stopPull amount hip
  have hiu := pull_stopInv amount hip
  have hut : strat ≠ stratTok (stopPullState pref strat amount) strat IdleCreditVault.underlyingToken.slot := by
    rw [addrKeep_stratTok hku strat hip.base.this_ne_strat,
      addrKeep_stratTok hk strat hI.base.this_ne_strat]
    exact hUT
  have hj := stopEpoch_loss_minted_success href hI hST hC hUT hP hM hL hReady h
  exact lossMintEndValues_jrnl
    (lossMintTail_values apr preview.1 _ _ preview.2 _ hiu hut) hj

end ParetoCreditVault.Audit.Verity.Source.Steps
