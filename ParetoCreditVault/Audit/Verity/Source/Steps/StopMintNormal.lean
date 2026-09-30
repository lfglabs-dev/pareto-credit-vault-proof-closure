import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintCompose
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintPrefix
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem stopMintTailState_withJ (s : ContractState) e c r (strat tok aa : Address)
    (apr pendingFees gross : Uint256) :
    stopMintTailState (withJ s e c r) strat tok aa apr pendingFees gross =
      withJ (stopMintTailState s strat tok aa apr pendingFees gross) e c r := by
  unfold stopMintTailState
  rw [stopMintFundingState_withJ, stopMintAccountingFinishState_withJ]

def stopPulledMintState (s : ContractState) (strat tok aa : Address)
    (apr pendingFees gross amount : Uint256) : ContractState :=
  stopMintTailState (stopPullState s strat amount) strat tok aa apr pendingFees gross

/-- On a successful borrower pull, the generated try/catch runs S5 on its post-state. -/
theorem stopS4_minted_pull_success {ctx : Contracts.ExecutableCallContext}
    {apr pendingFees expected borrowed gross amount pending toPull : Uint256} {strat : Address}
    {s u t : ContractState}
    (hp : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx toPull) s = .success () u)
    (h : stopS4 ctx apr false strat pendingFees expected borrowed gross true amount pending 0 0 toPull s =
      .success () t) :
    stopS5 ctx apr false strat pendingFees expected borrowed gross true pending 0 0 u = .success () t := by
  unfold stopS4 at h
  rcases tryWith_success.mp h with ⟨v, w, hw, ht⟩ | ⟨msg, w, hw, ht⟩
  · rw [hp] at hw
    cases hw
    exact ht
  · rw [hp] at hw
    contradiction

/-- The non-programmable pre-pull stage computes exactly expected plus pending funding. -/
theorem stopS3_minted_pb0_success {ctx : Contracts.ExecutableCallContext}
    {apr pendingFees expected borrowed gross amount pending : Uint256} {strat : Address}
    {s t : ContractState}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (h : stopS3 ctx apr false strat pendingFees expected borrowed gross true amount pending 0 s = .success () t) :
    stopS4 ctx apr false strat pendingFees expected borrowed gross true amount pending 0 0
      (EVM.Uint256.add amount pending) s = .success () t := by
  unfold stopS3 at h
  peel pb s1 hread
  obtain ⟨hv, hs1⟩ := getStorage_inv hread
  subst s1
  subst pb
  simp only [hpb, bne_self_eq_false, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel toPull u hadd
  obtain ⟨ha, hu⟩ := addU_success.mp hadd
  subst u
  have hv := request_add_value ha
  subst toPull
  simpa only [bne_self_eq_false, Bool.false_eq_true, if_false] using h

set_option maxHeartbeats 2000000 in
theorem stopS3_minted_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross amount : Uint256}
    {s u t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hp : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx
      (EVM.Uint256.add amount
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) s = .success () u)
    (h : stopS3 ctx apr false strat pendingFees expected borrowed gross true amount
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 s = .success () t) :
    Jrnl (stopPulledMintState s strat tok aa apr pendingFees gross
      (EVM.Uint256.add amount
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) t := by
  have h4 := stopS3_minted_pb0_success hI.base.pb0 h
  have h5 := stopS4_minted_pull_success hp h4
  have hj := stopPull_success hI hp
  have hk := (keep_stopPull _ hI).of_jrnl hj
  have hf := stop_selfCall (stop_getFunds_frame ctx _) s () u hI hp
  have hc : stratTok u strat IdleCreditVault.idleCDO.slot = u.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hut : strat ≠ stratTok u strat IdleCreditVault.underlyingToken.slot := by
    rw [hf.1.tok2]
    exact hUT
  have hst : u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat :=
    (hf.1.addr_eq _).trans hST
  have hpending : u.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    obtain ⟨e, c, r, hu⟩ := hj.exists'
    rw [hu, withJ_storageWords]
    exact stopPull_pending _ hI
  rw [← hpending] at h5
  have hout := stopS5_minted_success (href_of_keep href hk) hf.2 hst hc hut h5
  unfold stopPulledMintState
  generalize hX : stopPullState s strat
    (EVM.Uint256.add amount
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))) = X
  rw [hX] at hj
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopMintTailState_withJ] at hout
  exact hout.of_withJ


theorem stopPulledMintState_withJ (s : ContractState) e c r (strat tok aa : Address)
    (apr pendingFees gross amount : Uint256) :
    stopPulledMintState (withJ s e c r) strat tok aa apr pendingFees gross amount =
      withJ (stopPulledMintState s strat tok aa apr pendingFees gross amount) e c [] := by
  unfold stopPulledMintState
  rw [stopPullState_withJ, stopMintTailState_withJ]

def stopNormalMintState (s : ContractState) (strat tok aa : Address) (apr : Uint256) : ContractState :=
  stopPulledMintState (stopNormalCashPrefixState s strat tok) strat tok aa apr
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
    (EVM.Uint256.add 0
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))

/-- Successful non-default borrower CALL on the minted path: interest is minted,
so only pending withdrawals are pulled. Readiness covers the abstracted journals. -/
def StopNormalMintPullReady (ctx : Contracts.ExecutableCallContext) (s : ContractState)
    (strat tok : Address) : Prop :=
  ∀ e c r, ∃ u, Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx
    (EVM.Uint256.add 0
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))))
    (withJ (stopNormalCashPrefixState s strat tok) e c r) = .success () u

set_option maxHeartbeats 3000000 in
theorem stopEpoch_normal_minted_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopNormalMintPullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :
    Jrnl (stopNormalMintState s strat tok aa apr) t := by
  obtain ⟨v, hjv, h3⟩ := stopEpoch_normal_minted_prefix_success href hI hST hC hP hM h
  have hk := (keep_stopNormalCashPrefix hI).of_jrnl hjv
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv, stopNormalCashPrefix_pb0 hI]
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
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    obtain ⟨e, c, r, hv⟩ := hjv.exists'
    rw [hv, withJ_storageWords]
    exact stopNormalCashPrefix_pending hI
  obtain ⟨e, c, r, hv⟩ := hjv.exists'
  obtain ⟨u, hpull⟩ := hReady e c r
  rw [← hv] at hpull
  rw [← hpending] at hpull h3
  have hout := stopS3_minted_success (href_of_keep href hk) hiv hstv hcv hutv hpull h3
  rw [hpending] at hout
  rw [hv, stopPulledMintState_withJ] at hout
  exact hout.of_withJ


end ParetoCreditVault.Audit.Verity.Source.Steps
