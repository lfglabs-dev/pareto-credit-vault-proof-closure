import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Prefix
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopApr0CashState (s : ContractState) (strat tok : Address) (apr : Uint256) : ContractState :=
  stopPulledCashState (stopApr0PrefixState s strat tok) strat tok apr
    (stopApr0PreparedValues s strat tok).2.1 (stopApr0PreparedValues s strat tok).2.2
    (EVM.Uint256.add (stopApr0PreparedValues s strat tok).2.2
      ((stopApr0PreparationState s strat tok).storageWords
        (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))

/-- Successful borrower CALL funding APR0-adjusted active interest and pending withdrawals. -/
def StopApr0CashPullReady (ctx : Contracts.ExecutableCallContext) (s : ContractState)
    (strat tok : Address) : Prop :=
  ∀ e c r, ∃ u, Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx
    (EVM.Uint256.add (stopApr0PreparedValues s strat tok).2.2
      ((stopApr0PreparationState s strat tok).storageWords
        (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))))
    (withJ (stopApr0PrefixState s strat tok) e c r) = .success () u

set_option maxHeartbeats 3000000 in
theorem stopEpoch_apr0_cash_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopApr0CashPullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :
    Jrnl (stopApr0CashState s strat tok apr) t := by
  obtain ⟨v, hjv, h3⟩ := stopEpoch_apr0_cash_prefix_success href hI hST hC hP hM h
  have hk := (keep_stopApr0Prefix hI).of_jrnl hjv
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv, stopApr0Prefix_pb0 hI]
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
  have hpending : v.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      (stopApr0PreparationState s strat tok).storageWords
        (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    obtain ⟨e, c, r, hv⟩ := hjv.exists'
    rw [hv, withJ_storageWords]
    exact stopApr0Prefix_pending s strat tok
  obtain ⟨e, c, r, hv⟩ := hjv.exists'
  obtain ⟨u, hpull⟩ := hReady e c r
  rw [← hv] at hpull
  rw [← hpending] at hpull h3
  have hout := stopS3_cash_success (href_of_keep href hk) hiv hstv hcv hutv hpull h3
  rw [hpending] at hout
  rw [hv, stopPulledCashState_withJ] at hout
  exact hout.of_withJ

end ParetoCreditVault.Audit.Verity.Source.Steps
