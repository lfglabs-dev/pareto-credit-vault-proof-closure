import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossBasis
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Hop
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def lossPreviewValue (s : ContractState) (cdo strat tok : Address) (loss : Uint256) : Uint256 × Uint256 :=
  let pending := s.readSlot IdleCreditVault.pendingWithdraws.slot
  if loss == 0 then (pending, loss)
  else if pending == 0 then (0, loss)
  else
    let active := lossActiveBasisValue s cdo strat tok
    let total := EVM.Uint256.add active pending
    let pendingLoss := EVM.Uint256.div (EVM.Uint256.mul loss pending) total
    (EVM.Uint256.sub pending pendingLoss, EVM.Uint256.sub loss pendingLoss)

set_option maxHeartbeats 1500000 in
theorem lossPreview_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {loss : Uint256} {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hC : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.token.slot = tok)
    (h : IdleCreditVault.previewLossAdjustedWithdrawFunds ctx loss s = .success result t) :
    result = lossPreviewValue s cdo strat tok loss ∧ Frame s t := by
  simp only [IdleCreditVault.previewLossAdjustedWithdrawFunds, pure_bind_c] at h
  unfold lossPreviewValue
  peel pending s1 hpending
  obtain ⟨hpv, hs1⟩ := getStorage_inv hpending
  subst s1
  rw [hpv] at h
  split at h
  · rename_i hl
    rw [if_pos hl]
    obtain ⟨hr, ht⟩ := pure_success.mp h
    exact ⟨hr.symm, s.calls, s.returndata, ht.symm⟩
  · rename_i hl
    rw [if_neg hl]
    gaddrK cd hcd
    rw [hC] at hcd
    subst cd
    peel active u hactive
    obtain ⟨hav, c, r, hu⟩ := lossActiveBasis_value href hne hC hcs hct hst hST hTok hactive
    subst u
    rw [hav] at h
    split at h
    · rename_i hp
      rw [if_pos hp]
      split at h
      · obtain ⟨x, u, hx, _⟩ := bind_success.mp h
        exact absurd hx revertCustomError_not_success
      · obtain ⟨hr, ht⟩ := pure_success.mp h
        exact ⟨hr.symm, c, r, ht.symm⟩
    · rename_i hp
      rw [if_neg hp]
      peel initialized u1 hinit
      obtain ⟨-, hu1⟩ := getStorage_inv hinit
      subst u1
      split at h
      · obtain ⟨x, u, hx, _⟩ := bind_success.mp h
        exact absurd hx revertCustomError_not_success
      · peel total u2 htotal
        obtain ⟨ha, hu2⟩ := addU_success.mp htotal
        subst u2
        have hav := request_add_value ha
        rw [hav] at h
        split at h
        · obtain ⟨x, u, hx, _⟩ := bind_success.mp h
          exact absurd hx revertCustomError_not_success
        · peel prod u3 hprod
          obtain ⟨hm, hu3⟩ := mulU_success.mp hprod
          subst u3
          have hmv := request_mul_value hm
          rw [hmv] at h
          peel pendingLoss u4 hpl
          obtain ⟨hd, hu4⟩ := divU_success.mp hpl
          subst u4
          have hdv := request_div_value hd
          rw [hdv] at h
          peel pendingToFund u5 hpf
          obtain ⟨hs, hu5⟩ := subU_success.mp hpf
          subst u5
          have hsv := request_sub_value hs
          rw [hsv] at h
          peel activeLoss u6 hal
          obtain ⟨halSafe, hu6⟩ := subU_success.mp hal
          subst u6
          have halv := request_sub_value halSafe
          rw [halv] at h
          obtain ⟨hr, ht⟩ := pure_success.mp h
          exact ⟨hr.symm, c, r, ht.symm⟩

theorem lossPreviewValue_withJ (s : ContractState) e c r (cdo strat tok : Address) (loss : Uint256) :
    lossPreviewValue (withJ s e c r) cdo strat tok loss = lossPreviewValue s cdo strat tok loss := rfl

def stopLossPreviewValue (s : ContractState) (strat tok : Address) (loss : Uint256) : Uint256 × Uint256 :=
  lossPreviewValue (s.enterHop s.thisAddress strat) s.thisAddress strat tok loss

set_option maxHeartbeats 1500000 in
theorem stopLossPreview_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {loss : Uint256} {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds ctx strat loss s = .success result t) :
    result = stopLossPreviewValue s strat tok loss ∧ Jrnl s t := by
  unfold IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds at h
  peel value u hhop
  obtain ⟨hv, ht⟩ := pure_success.mp h
  subst result
  subst t
  obtain ⟨post, hb, hu⟩ := (hopCallView_success hI.base.this_ne_strat).mp hhop
  have hc : (s.enterHop s.thisAddress strat).readAddrSlot IdleCreditVault.idleCDO.slot = s.thisAddress := hC
  have hst : ((s.enterHop s.thisAddress strat).enterHop strat s.thisAddress).readAddrSlot
      IdleCDOEpochVariant.strategyToken.slot = strat := by
    rw [stopHop_back_readAddrSlot]
    exact hST
  have htk : ((s.enterHop s.thisAddress strat).enterHop strat s.thisAddress).readAddrSlot
      IdleCDOEpochVariant.token.slot = tok := by
    rw [stopHop_back_readAddrSlot]
    exact hI.base.tok_eq
  obtain ⟨hr, hf⟩ := lossPreview_value href hI.base.this_ne_strat.symm hc hI.base.this_ne_strat
    hI.base.this_ne_tok hI.base.tok_ne_strat.symm hst htk hb
  refine ⟨hr, ?_⟩
  rw [hu]
  rfl

end ParetoCreditVault.Audit.Verity.Source.Steps
