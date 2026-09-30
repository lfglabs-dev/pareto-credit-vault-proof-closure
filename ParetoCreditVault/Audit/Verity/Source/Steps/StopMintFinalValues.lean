import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintEndValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideMint
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Mint
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo
open StopValuesSupport
theorem stopEpoch_normal_minted_values {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopNormalMintPullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :

    let pref := stopNormalCashPrefixState s strat tok
    let amount := EVM.Uint256.add 0 (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
    MintEndValues (stopPullState pref strat amount) strat tok aa apr (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
      (strategySlot s strat IdleCreditVault.epochNumber.slot) t := by
  let pref := stopNormalCashPrefixState s strat tok
  let amount := EVM.Uint256.add 0 (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
  have hk := keep_stopNormalCashPrefix hI
  have hip : StopInv strat tok aa pref := stopInv_of_keep hI hk (stopNormalCashPrefix_pb0 hI)
  have hku := keep_stopPull amount hip
  have hiu := pull_stopInv amount hip
  have hut : strat ≠ stratTok (stopPullState pref strat amount) strat IdleCreditVault.underlyingToken.slot := by
    rw [addrKeep_stratTok hku strat hip.base.this_ne_strat,
      addrKeep_stratTok hk strat hI.base.this_ne_strat]
    exact hUT
  have hj := stopEpoch_normal_minted_success href hI hST hC hUT hP hM hReady h
  exact mintEndValues_jrnl (mintTail_values apr _ _ _ hiu hut) hj
theorem stopEpoch_override_minted_values {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopOverrideMintPullReady ctx s strat tok interest)
    (h : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t) :

    let pref := stopOverridePrefixState s strat tok interest
    let amount := EVM.Uint256.add 0 (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
    MintEndValues (stopPullState pref strat amount) strat tok aa 0 (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) (interest)
      (strategySlot s strat IdleCreditVault.epochNumber.slot) t := by
  let pref := stopOverridePrefixState s strat tok interest
  let amount := EVM.Uint256.add 0 (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
  have hk := keep_stopOverridePrefix interest hI
  have hip : StopInv strat tok aa pref := stopInv_of_keep hI hk (stopOverridePrefix_pb0 interest hI)
  have hku := keep_stopPull amount hip
  have hiu := pull_stopInv amount hip
  have hut : strat ≠ stratTok (stopPullState pref strat amount) strat IdleCreditVault.underlyingToken.slot := by
    rw [addrKeep_stratTok hku strat hip.base.this_ne_strat,
      addrKeep_stratTok hk strat hI.base.this_ne_strat]
    exact hUT
  have hj := stopEpoch_override_minted_success hi href hI hST hC hUT hP hM hReady h
  exact mintEndValues_jrnl (mintTail_values 0 _ _ _ hiu hut) hj
theorem stopEpoch_apr0_minted_values {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopApr0MintPullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :

    let pref := stopApr0PrefixState s strat tok
    let amount := EVM.Uint256.add 0 ((stopApr0PreparationState s strat tok).storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
    MintEndValues (stopPullState pref strat amount) strat tok aa apr ((stopApr0PreparedValues s strat tok).2.1) ((stopApr0PreparedValues s strat tok).2.2)
      (strategySlot s strat IdleCreditVault.epochNumber.slot) t := by
  let pref := stopApr0PrefixState s strat tok
  let amount := EVM.Uint256.add 0 ((stopApr0PreparationState s strat tok).storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))
  have hk := keep_stopApr0Prefix hI
  have hip : StopInv strat tok aa pref := stopInv_of_keep hI hk (stopApr0Prefix_pb0 hI)
  have hku := keep_stopPull amount hip
  have hiu := pull_stopInv amount hip
  have hut : strat ≠ stratTok (stopPullState pref strat amount) strat IdleCreditVault.underlyingToken.slot := by
    rw [addrKeep_stratTok hku strat hip.base.this_ne_strat,
      addrKeep_stratTok hk strat hI.base.this_ne_strat]
    exact hUT
  have hj := stopEpoch_apr0_minted_success href hI hST hC hUT hP hM hReady h
  exact mintEndValues_jrnl (mintTail_values apr _ _ _ hiu hut) hj

end ParetoCreditVault.Audit.Verity.Source.Steps
