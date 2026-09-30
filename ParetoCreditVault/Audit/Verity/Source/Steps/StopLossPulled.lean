import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossTail
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossPull
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopLossPulledCashState (s : ContractState) (strat tok : Address)
    (apr pending pendingFees gross loss toPull : Uint256) : ContractState :=
  stopLossCashTailState (stopPullState s strat toPull) strat tok apr pending pendingFees gross loss

set_option maxHeartbeats 1500000 in
theorem stopS3_loss_cash_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross amount pending loss : Uint256}
    {s u t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hp : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx (EVM.Uint256.add amount pending)) s =
      .success () u)
    (h : stopS3 ctx apr false strat pendingFees expected borrowed gross false amount pending loss s = .success () t) :
    Jrnl (stopLossPulledCashState s strat tok apr pending pendingFees gross loss
      (EVM.Uint256.add amount pending)) t := by
  obtain ⟨hj, hr, hiu, h5⟩ := stopS3_loss_pull_success hI hp h
  have hk := (keep_stopPull _ hI).of_jrnl hj
  have hc : stratTok u strat IdleCreditVault.idleCDO.slot = u.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hut : strat ≠ stratTok u strat IdleCreditVault.underlyingToken.slot := by
    rw [hr.tok2]
    exact hUT
  have hst : u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := (hr.addr_eq _).trans hST
  have hout := stopS5_loss_cash_success (href_of_keep href hk) hiu hst hc hut h5
  unfold stopLossPulledCashState
  generalize hX : stopPullState s strat (EVM.Uint256.add amount pending) = X
  rw [hX] at hj
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopLossCashTailState_withJ] at hout
  exact hout.of_withJ

theorem stopLossPulledCashState_withJ (s : ContractState) e c r (strat tok : Address)
    (apr pending pendingFees gross loss toPull : Uint256) :
    stopLossPulledCashState (withJ s e c r) strat tok apr pending pendingFees gross loss toPull =
      withJ (stopLossPulledCashState s strat tok apr pending pendingFees gross loss toPull) e c [] := by
  unfold stopLossPulledCashState
  rw [stopPullState_withJ, stopLossCashTailState_withJ]

def stopLossPulledMintState (s : ContractState) (strat tok aa : Address)
    (apr pending pendingFees gross loss toPull : Uint256) : ContractState :=
  stopLossMintTailState (stopPullState s strat toPull) strat tok aa apr pending pendingFees gross loss

set_option maxHeartbeats 1500000 in
theorem stopS3_loss_minted_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross amount pending loss : Uint256}
    {s u t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hp : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx (EVM.Uint256.add amount pending)) s =
      .success () u)
    (h : stopS3 ctx apr false strat pendingFees expected borrowed gross true amount pending loss s = .success () t) :
    Jrnl (stopLossPulledMintState s strat tok aa apr pending pendingFees gross loss
      (EVM.Uint256.add amount pending)) t := by
  obtain ⟨hj, hr, hiu, h5⟩ := stopS3_loss_pull_success hI hp h
  have hk := (keep_stopPull _ hI).of_jrnl hj
  have hc : stratTok u strat IdleCreditVault.idleCDO.slot = u.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hut : strat ≠ stratTok u strat IdleCreditVault.underlyingToken.slot := by
    rw [hr.tok2]
    exact hUT
  have hst : u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := (hr.addr_eq _).trans hST
  have hout := stopS5_loss_minted_success (href_of_keep href hk) hiu hst hc hut h5
  unfold stopLossPulledMintState
  generalize hX : stopPullState s strat (EVM.Uint256.add amount pending) = X
  rw [hX] at hj
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopLossMintTailState_withJ] at hout
  exact hout.of_withJ

theorem stopLossPulledMintState_withJ (s : ContractState) e c r (strat tok aa : Address)
    (apr pending pendingFees gross loss toPull : Uint256) :
    stopLossPulledMintState (withJ s e c r) strat tok aa apr pending pendingFees gross loss toPull =
      withJ (stopLossPulledMintState s strat tok aa apr pending pendingFees gross loss toPull) e c [] := by
  unfold stopLossPulledMintState
  rw [stopPullState_withJ, stopLossMintTailState_withJ]

end ParetoCreditVault.Audit.Verity.Source.Steps
