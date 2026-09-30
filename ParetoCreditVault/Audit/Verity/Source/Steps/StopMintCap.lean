import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideCash
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopMintCap (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (pendingFees gross : Uint256) : Contract Unit := do
  let maxApr ← IdleCDOEpochVariant._strategyMaxApr strat
  if maxApr != 0 then
    let value ← IdleCDOEpochVariant.getContractValue ctx
    let cap ← IdleCDOEpochVariant._calcInterestWithApr value maxApr
    let bound ← Verity.Stdlib.Math.AddPanic.addPanic cap pendingFees
    IdleCDOEpochVariant._checkNotAllowed (decide (gross > bound))
  else Pure.pure ()

set_option maxHeartbeats 1000000 in
theorem stopS2_minted_cap_factor (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (apr interest pendingFees expected borrowed gross amount pending : Uint256)
    (hi : interest > 1) :
    stopS2 ctx apr 0 false strat interest pendingFees expected borrowed gross true amount pending PUnit.unit =
      (stopMintCap ctx strat pendingFees gross >>= fun _ =>
        stopS2 ctx apr 0 false strat 0 pendingFees expected borrowed gross true amount pending PUnit.unit) := by
  have h0 : decide ((0 : Uint256) > 1) = false := by decide
  simp only [stopS2, stopMintCap, hi, decide_true, Bool.true_and, Bool.and_false, h0,
    Bool.false_eq_true, if_true, if_false, pure_bind_c, bind_assoc_c, ite_bind_c]

theorem stopMintCap_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {pendingFees gross : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopMintCap ctx strat pendingFees gross s = .success () t) : Jrnl s t := by
  unfold stopMintCap at h
  peel maxApr u hmax
  unfold IdleCDOEpochVariant._strategyMaxApr at hmax
  obtain ⟨m, v, hm, hret⟩ := bind_success.mp hmax
  obtain ⟨-, hj⟩ := viewHop_read (f := fun v => v.readSlot IdleCreditVault.maxApr.slot)
    (fun v => rfl) hI.base.this_ne_strat hm
  obtain ⟨-, hu⟩ := pure_success.mp hret
  subst u
  obtain ⟨e, c, r, hv⟩ := hj.exists'
  subst v
  split at h
  · peel value w hvalue
    obtain ⟨-, hf⟩ := contractValue_value (ctx := ctx) (s := withJ s e c r) (cdo := s.thisAddress) href hI.base.this_ne_strat
      hI.base.this_ne_tok hI.base.tok_ne_strat.symm hST hI.base.tok_eq hvalue
    peel cap w1 hcap
    obtain ⟨-, hw1⟩ := calcInterestWithApr_value hcap
    subst w1
    peel bound w2 hbound
    obtain ⟨-, hw2⟩ := addU_success.mp hbound
    subst w2
    obtain ⟨-, ht⟩ := stopEpoch_checkNotAllowed_success _ _ _ h
    subst t
    exact (frame_jrnl hf).of_withJ
  · obtain ⟨-, ht⟩ := pure_success.mp h
    subst t
    exact Jrnl.of_withJ (Jrnl.refl _)

theorem stopS2_override_minted_noLoss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr interest pendingFees expected borrowed gross amount pending : Uint256}
    {s t : ContractState}
    (hi : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopS2 ctx apr 0 false strat interest pendingFees expected borrowed gross true amount pending
      PUnit.unit s = .success () t) :
    ∃ u, Jrnl (stopAccrualState s strat gross pendingFees) u ∧
      stopS3 ctx apr false strat pendingFees expected borrowed gross true amount
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t := by
  rw [stopS2_minted_cap_factor ctx strat apr interest pendingFees expected borrowed gross amount pending hi] at h
  peel checked v hcap
  cases checked
  have hj := stopMintCap_success href hI hST hcap
  obtain ⟨e, c, r, hv⟩ := hj.exists'
  subst v
  have hiv := stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨u, hju, h3⟩ := stopS2_minted_noLoss_success
    (href_of_keep href (keep_withJ s e c r)) hiv hST h
  rw [stopAccrualState_withJ] at hju
  exact ⟨u, hju.of_withJ, h3⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
