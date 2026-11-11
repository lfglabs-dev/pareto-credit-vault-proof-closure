import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossPulled
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopLossCashPullAmount (s : ContractState) (strat tok : Address) (loss : Uint256) : Uint256 :=
  EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).1

def stopLossCashState (s : ContractState) (strat tok : Address) (apr loss : Uint256) : ContractState :=
  let pref := stopLossCashPrefixState s strat tok
  let preview := stopLossPreviewValue pref strat tok loss
  stopLossPulledCashState pref strat tok apr preview.1
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) preview.2 (stopLossCashPullAmount s strat tok loss)

/-- Selects the successful borrower CALL for each representation of the exact loss prefix. -/
def StopLossCashPullReady (ctx : Contracts.ExecutableCallContext) (s : ContractState)
    (strat tok : Address) (loss : Uint256) : Prop :=
  ∀ e c r, ∃ u, Contract.selfCall
    (IdleCDOEpochVariant.getFundsFromBorrower ctx (stopLossCashPullAmount s strat tok loss))
    (withJ (stopLossCashPrefixState s strat tok) e c r) = .success () u

set_option maxHeartbeats 2500000 in
theorem stopEpoch_loss_cash_success {ctx : Contracts.ExecutableCallContext}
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
    Jrnl (stopLossCashState s strat tok apr loss) t := by
  obtain ⟨v, hjv, h3⟩ := stopEpoch_loss_cash_prefix_success href hI hST hC hP hM hL h
  have hk := (keep_stopLossCashPrefix hI).of_jrnl hjv
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv, stopLossCashPrefix_pb0 hI]
  have hstv : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    change wordToAddress _ = strat
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  have hcv : stratTok v strat IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hutv : strat ≠ stratTok v strat IdleCreditVault.underlyingToken.slot := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.underlyingToken.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm)]
    exact hUT
  obtain ⟨e, c, r, hv⟩ := hjv.exists'
  obtain ⟨u, hpull⟩ := hReady e c r
  rw [← hv] at hpull
  unfold stopLossCashPullAmount at hpull
  have hout := stopS3_loss_cash_success (href_of_keep href hk) hiv hstv hcv hutv hpull h3
  rw [hv, stopLossPulledCashState_withJ] at hout
  exact hout.of_withJ


def stopLossMintPullAmount (s : ContractState) (strat tok : Address) (loss : Uint256) : Uint256 :=
  EVM.Uint256.add ((0 : Uint256))
    (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).1

def stopLossMintState (s : ContractState) (strat tok aa : Address) (apr loss : Uint256) : ContractState :=
  let pref := stopLossCashPrefixState s strat tok
  let preview := stopLossPreviewValue pref strat tok loss
  stopLossPulledMintState pref strat tok aa apr preview.1
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) preview.2 (stopLossMintPullAmount s strat tok loss)

/-- Selects the successful borrower CALL for each representation of the exact loss prefix. -/
def StopLossMintPullReady (ctx : Contracts.ExecutableCallContext) (s : ContractState)
    (strat tok : Address) (loss : Uint256) : Prop :=
  ∀ e c r, ∃ u, Contract.selfCall
    (IdleCDOEpochVariant.getFundsFromBorrower ctx (stopLossMintPullAmount s strat tok loss))
    (withJ (stopLossCashPrefixState s strat tok) e c r) = .success () u

set_option maxHeartbeats 2500000 in
theorem stopEpoch_loss_minted_success {ctx : Contracts.ExecutableCallContext}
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
    Jrnl (stopLossMintState s strat tok aa apr loss) t := by
  obtain ⟨v, hjv, h3⟩ := stopEpoch_loss_minted_prefix_success href hI hST hC hP hM hL h
  have hk := (keep_stopLossCashPrefix hI).of_jrnl hjv
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv, stopLossCashPrefix_pb0 hI]
  have hstv : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    change wordToAddress _ = strat
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  have hcv : stratTok v strat IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hutv : strat ≠ stratTok v strat IdleCreditVault.underlyingToken.slot := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.underlyingToken.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm)]
    exact hUT
  obtain ⟨e, c, r, hv⟩ := hjv.exists'
  obtain ⟨u, hpull⟩ := hReady e c r
  rw [← hv] at hpull
  unfold stopLossMintPullAmount at hpull
  have hout := stopS3_loss_minted_success (href_of_keep href hk) hiv hstv hcv hutv hpull h3
  rw [hv, stopLossPulledMintState_withJ] at hout
  exact hout.of_withJ

end ParetoCreditVault.Audit.Verity.Source.Steps
