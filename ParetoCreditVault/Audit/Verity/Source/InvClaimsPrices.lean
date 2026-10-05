import ParetoCreditVault.Audit.Verity.Source.InvClaimsComponents

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsComponents
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Claims leave the fresh tranche token worlds and the caller's price words intact. -/
theorem claimTokenFrame_prices {s t : ContractState}
    (hi : ClosureInvD s)
    (hf : StrategyTokenFrame (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) t) :
    EmptyOrCheckpoint (s.exitHop t s.thisAddress (strategyOf s))
      (aaOf (s.exitHop t s.thisAddress (strategyOf s)))
      IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot ∧
    EmptyOrCheckpoint (s.exitHop t s.thisAddress (strategyOf s))
      (bbOf (s.exitHop t s.thisAddress (strategyOf s)))
      IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot ∧
    FeeBound (s.exitHop t s.thisAddress (strategyOf s)) := by
  let out := s.exitHop t s.thisAddress (strategyOf s)
  have hd := hi.1.1.1.1
  have hn := natne hd.deployment.cdo.ne_strat
  have ha : AddrKeep s out := by
    have hh := AddrKeep.hop (f := fun _ => t) hn hf.addr
    exact ⟨rfl,rfl,hh.keys⟩
  have haa : aaOf out = aaOf s := congrArg wordToAddress (ha.keys (.addr 214) trivial)
  have hbb : bbOf out = bbOf s := congrArg wordToAddress (ha.keys (.addr 215) trivial)
  have hs (n : Nat) : out.readSlot n = s.readSlot n := strategyToken_exit_callerSlot hd hf n
  have hsu (tr : Address) (hc : s.thisAddress ≠ tr)
      (hst : tr ≠ strategyOf s) (ht : tr ≠ tokenOf s) :
      Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
    have ho : out.thisAddress = s.thisAddress := rfl
    simp only [Price1Proof.supplyOf, ho, if_neg hc]
    change out.storageWords (.contractSlot tr.toNat 2) = s.storageWords (.contractSlot tr.toNat 2)
    rw [exitHop_contractSlot_other_word s t _ _ _ _ (natne hc.symm) (natne hst),
      hf.parked _ (by simp [Fixed, natne hst, natne ht]),
      enterHop_contractSlot_other s _ _ _ _ (natne hc.symm) (natne hst)]
  have hsa := hsu _ hd.deployment.cdo.ne_aa hd.deployment.tranche_fresh.2.1
    hd.deployment.tranche_fresh.1
  have hsb := hsu _ hd.deployment.cdo.ne_bb hd.deployment.tranche_fresh.2.2.2
    hd.deployment.tranche_fresh.2.2.1
  change EmptyOrCheckpoint out (aaOf out) _ _ ∧ EmptyOrCheckpoint out (bbOf out) _ _ ∧ FeeBound out
  refine ⟨?_,?_,?_⟩
  · simpa only [haa, EmptyOrCheckpoint, Checkpoint, hsa, hs] using hi.1.1.1.2.aa
  · simpa only [hbb, EmptyOrCheckpoint, Checkpoint, hsb, hs] using hi.1.1.1.2.bb
  · simpa only [FeeBound, hs] using hi.1.1.1.2.fee

theorem strategy_claim_prices {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount : Uint256}
    (hi : ClosureInvD s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount t) :
    EmptyOrCheckpoint (s.exitHop t s.thisAddress (strategyOf s))
      (aaOf (s.exitHop t s.thisAddress (strategyOf s)))
      IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot ∧
    EmptyOrCheckpoint (s.exitHop t s.thisAddress (strategyOf s))
      (bbOf (s.exitHop t s.thisAddress (strategyOf s)))
      IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot ∧
    FeeBound (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf,_⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s)
    ctx user _ amount t (strategyTokenState_enter hi.1.1.1.1) h
  exact claimTokenFrame_prices hi hf

theorem cdo_claim_prices {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit}
    (hi : ClosureInvD s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) :
    EmptyOrCheckpoint t (aaOf t) IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot ∧
    EmptyOrCheckpoint t (bbOf t) IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot ∧
    FeeBound t := by
  obtain ⟨amount,q,hq,rfl⟩ := cdo_claimWithdrawRequest_hop hi h
  exact strategy_claim_prices hi hq

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsComponents
