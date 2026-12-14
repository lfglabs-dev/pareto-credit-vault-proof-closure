import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideCash
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopMintCap (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (pendingFees interest : Uint256) : Contract Unit :=
  stopUnifiedCap ctx strat pendingFees interest

theorem stopS2_minted_cap_factor (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (apr interest pendingFees expected borrowed gross amount pending : Uint256)
    (_hi : interest > 1) :
    stopS2 ctx apr 0 false strat interest pendingFees expected borrowed gross true amount pending PUnit.unit =
      stopS2 ctx apr 0 false strat 0 pendingFees expected borrowed gross true amount pending PUnit.unit := rfl

theorem stopMintCap_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {pendingFees interest : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopMintCap ctx strat pendingFees interest s = .success () t) : Jrnl s t :=
  stopUnifiedCap_success href hI hST h

theorem stopS2_override_minted_noLoss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr interest pendingFees expected borrowed gross amount pending : Uint256}
    {s t : ContractState}
    (_hi : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopS2 ctx apr 0 false strat interest pendingFees expected borrowed gross true amount pending
      PUnit.unit s = .success () t) :
    ∃ u, Jrnl (stopAccrualState s strat gross pendingFees) u ∧
      stopS3 ctx apr false strat pendingFees expected borrowed gross true amount
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t :=
  stopS2_minted_noLoss_success (pending := pending) href hI hST h

end ParetoCreditVault.Audit.Verity.Source.Steps
