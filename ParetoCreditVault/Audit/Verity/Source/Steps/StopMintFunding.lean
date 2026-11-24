import ParetoCreditVault.Audit.Verity.Source.Steps.StopNormal
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopMintInterest (ctx : Contracts.ExecutableCallContext) (strat : Address) (gross : Uint256) : Contract Unit :=
  if gross != 0 then IdleCDOEpochVariant._strategyMintStrategyTokens ctx strat gross else Pure.pure ()

def stopMintInterestState (s : ContractState) (strat : Address) (gross : Uint256) : ContractState :=
  if gross != 0 then hopEffect s strat (fun w => strategyMint w w.sender gross) else s

theorem stopMintInterest_success {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {gross : Uint256} {s t : ContractState} (hI : StopInv strat tok aa s)
    (h : stopMintInterest ctx strat gross s = .success () t) : Jrnl (stopMintInterestState s strat gross) t := by
  unfold stopMintInterest stopMintInterestState at *
  split at h
  · rename_i hn
    rw [if_pos hn]
    unfold IdleCDOEpochVariant._strategyMintStrategyTokens at h
    exact hopCall_effect' hI.base.this_ne_strat
      (fun post returned hp => (strategy_mintStrategyTokens_success hp).2) h
  · rename_i hz
    rw [if_neg hz]
    obtain ⟨-, ht⟩ := pure_success.mp h
    subst t
    exact Jrnl.refl _

def stopMintFunding (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (pending pendingFees gross : Uint256) : Contract Unit := do
  IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx strat pending
  stopPerfCharge gross pendingFees
  stopMintInterest ctx strat gross
  let fees ← getStorage IdleCDOEpochVariant.unclaimedFees
  let total ← Verity.Stdlib.Math.AddPanic.addPanic fees pendingFees
  setStorage IdleCDOEpochVariant.unclaimedFees total

def stopMintFundingState (s : ContractState) (strat : Address) (pendingFees gross : Uint256) : ContractState :=
  let collected := stopPerfChargeState (stopCollectFullHopState s strat) gross pendingFees
  let minted := stopMintInterestState collected strat gross
  minted.writeSlot IdleCDOEpochVariant.unclaimedFees.slot
    (EVM.Uint256.add (minted.readSlot IdleCDOEpochVariant.unclaimedFees.slot) pendingFees)

set_option maxHeartbeats 1000000 in
theorem stopS5_minted_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross pending : Uint256) :
    stopS5 ctx apr false strat pendingFees expected borrowed gross true pending 0 0 =
      (stopMintFunding ctx strat pending pendingFees gross >>= fun _ =>
        stopS6 ctx apr false strat pendingFees expected borrowed gross true 0) := by
  simp only [stopS5, stopMintFunding, stopMintInterest, stopPerfCharge, Bool.false_eq_true,
    Bool.true_and, bne_self_eq_false, if_false, if_true, pure_bind_c, bind_assoc_c, ite_bind_c]

theorem stopMintInterestState_withJ (s : ContractState) e c r (strat : Address) (gross : Uint256) :
    stopMintInterestState (withJ s e c r) strat gross = withJ (stopMintInterestState s strat gross) e c r := by
  unfold stopMintInterestState
  split
  · exact hopEffect_withJ (fun X e c r => by simp only [withJ_sender, strategyMint_withJ]) s e c r strat
  · rfl

set_option maxHeartbeats 1500000 in
theorem stopMintFunding_success {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {pendingFees gross : Uint256} {s t : ContractState} (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopMintFunding ctx strat
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees gross s =
      .success () t) : Jrnl (stopMintFundingState s strat pendingFees gross) t := by
  unfold stopMintFundingState
  dsimp only
  generalize hX : stopPerfChargeState (stopCollectFullHopState s strat) gross pendingFees = X
  generalize hY : stopMintInterestState X strat gross = Y
  unfold stopMintFunding at h
  peel collected v0 hcollect
  cases collected
  have hj0 := stopCollectFullHop_success hI hUT hcollect
  have hf0 := stop_collect_frame ctx
    (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) strat
    ⟨s, hI, hI.base.strat_eq.symm⟩ s () v0 hI hcollect
  peel charged v hcharge
  cases charged
  have hj := stopPerfCharge_jrnl hj0 hcharge
  have hf := stopPerfCharge_frame (strat := strat) (tok := tok) (aa := aa) gross pendingFees
    v0 () v hf0.2 hcharge
  peel minted u hmint
  cases minted
  have hjm := stopMintInterest_success hf.2 hmint
  rw [hX] at hj
  obtain ⟨e, c, r, hv⟩ := hj.exists'
  rw [hv, stopMintInterestState_withJ, hY] at hjm
  have hju : Jrnl Y u := hjm.of_withJ
  peel fees v1 hfees
  obtain ⟨hfval, hv1⟩ := getStorage_inv hfees
  subst v1
  have hfeesval : fees = Y.readSlot IdleCDOEpochVariant.unclaimedFees.slot :=
    hfval.trans (stopJrnl_readSlot hju _)
  rw [hfeesval] at h
  peel total v2 htotal
  obtain ⟨ha, hv2⟩ := addU_success.mp htotal
  subst v2
  have htotalval := request_add_value ha
  have ht := setStorage_inv h
  subst t
  rw [htotalval]
  exact hju.write _ _

end ParetoCreditVault.Audit.Verity.Source.Steps
