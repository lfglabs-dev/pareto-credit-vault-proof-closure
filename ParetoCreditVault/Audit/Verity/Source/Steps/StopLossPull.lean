import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossPrefix
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem stopS3_loss_pb0_success {ctx : Contracts.ExecutableCallContext}
    {apr pendingFees expected borrowed gross amount pending loss : Uint256} {strat : Address} {mint : Bool}
    {s t : ContractState}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (h : stopS3 ctx apr false strat pendingFees expected borrowed gross mint amount pending loss s = .success () t) :
    stopS4 ctx apr false strat pendingFees expected borrowed gross mint amount pending loss 0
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

theorem stopS4_loss_pull_success {ctx : Contracts.ExecutableCallContext}
    {apr pendingFees expected borrowed gross amount pending loss toPull : Uint256} {strat : Address} {mint : Bool}
    {s u t : ContractState}
    (hp : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx toPull) s = .success () u)
    (h : stopS4 ctx apr false strat pendingFees expected borrowed gross mint amount pending loss 0 toPull s =
      .success () t) :
    stopS5 ctx apr false strat pendingFees expected borrowed gross mint pending loss 0 u = .success () t := by
  unfold stopS4 at h
  rcases tryWith_success.mp h with ⟨v, w, hw, ht⟩ | ⟨msg, w, hw, ht⟩
  · rw [hp] at hw
    cases hw
    exact ht
  · rw [hp] at hw
    contradiction

theorem stopS3_loss_pull_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross amount pending loss : Uint256}
    {mint : Bool} {s u t : ContractState}
    (hI : StopInv strat tok aa s)
    (hp : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx (EVM.Uint256.add amount pending)) s =
      .success () u)
    (h : stopS3 ctx apr false strat pendingFees expected borrowed gross mint amount pending loss s = .success () t) :
    Jrnl (stopPullState s strat (EVM.Uint256.add amount pending)) u ∧
      (stopFrm strat tok aa stopKeep).R s u ∧ StopInv strat tok aa u ∧
      stopS5 ctx apr false strat pendingFees expected borrowed gross mint pending loss 0 u = .success () t := by
  have h4 := stopS3_loss_pb0_success hI.base.pb0 h
  have h5 := stopS4_loss_pull_success hp h4
  have hf := stop_selfCall (stop_getFunds_frame ctx _) s () u hI hp
  exact ⟨stopPull_success hI hp, hf.1, hf.2, h5⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
