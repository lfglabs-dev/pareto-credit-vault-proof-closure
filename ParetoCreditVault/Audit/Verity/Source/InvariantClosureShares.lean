import ParetoCreditVault.Audit.Verity.Source.InvariantDefaultPhaseRequests

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem defaultPhaseFrame_of_cdoShareFrame {s t : ContractState}
    (hi : InvD s) (hf : CdoShareFrame s t) : DefaultPhaseFrame s t := by
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  have hn := natne hi.1.deployment.cdo.ne_strat.symm
  have hs (n : Nat) (hne : n ≠ 103) :
      t.storageWords (.contractSlot (strategyOf t).toNat n) =
        s.storageWords (.contractSlot (strategyOf s).toNat n) := by
    rw [hst]; exact hf.slots _ n hn hne
  exact ⟨by simp only [recoveryFinalized,hs 225 (by decide +kernel)],
    hs 216 (by decide +kernel),hs 224 (by decide +kernel),
    hf.scalar _,hf.scalar _,hf.scalar _⟩

theorem closureInvD_of_cdoShareFrame {s t : ContractState} (hi : ClosureInvD s)
    (hd : DeployState t) (hf : CdoShareFrame s t) : ClosureInvD t := by
  have ho := invD_of_cdoShareFrame_strong hi.1.1.1 hd hf
  refine ⟨⟨⟨ho,trancheConsistency_of_cdoShareFrame hi.1.1.1 hi.1.1.2 hf⟩,
    hi.1.2.transport (defaultPhaseFrame_of_cdoShareFrame hi.1.1.1 hf)⟩,?_⟩
  exact (lossPriceInvD_of_cdoShareFrame ⟨hi.1.1.1,hi.2⟩ hd hf).2

theorem mintStrategyTokens_preserves_ClosureInvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : ClosureInvD s)
    (h : IdleCreditVault.mintStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    ClosureInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := mintStrategyTokens_preserves_DeployState hi.1.1.1.1 h
  have hj := (Steps.strategy_mintStrategyTokens_success h).2
  have hj' : Steps.Jrnl
      (Steps.strategyMint (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) t := hj
  have ha := (Steps.keep_strategyMint _ _ _).of_jrnl hj'
  apply closureInvD_of_cdoShareFrame hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.1.1.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj'.sw]
  simp only [Steps.strategyMint, mapState_storageWords, ContractState.storageWords_writeMap]
  rw [if_neg (by simpa [ContractState.enterHop] using hm)]
  rw [ContractState.storageWords_writeSlot, if_neg (by simpa using hn)]

theorem burnStrategyTokens_preserves_ClosureInvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : ClosureInvD s)
    (h : IdleCreditVault.burnStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    ClosureInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := burnStrategyTokens_preserves_DeployState hi.1.1.1.1 h
  have hj := (Steps.strategy_burnStrategyTokens_success h).2
  have ha' : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s))
      (Steps.strategyBurn (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) :=
    (Steps.AddrKeep.mapState _ _ _ _).trans (Steps.AddrKeep.writeSlot _ _ _)
  have ha := ha'.of_jrnl hj
  apply closureInvD_of_cdoShareFrame hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.1.1.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj.sw]
  simp only [Steps.strategyBurn, ContractState.storageWords_writeSlot]
  rw [if_neg (by simpa using hn)]
  rw [mapState_storageWords, ContractState.storageWords_writeMap,
    if_neg (by simpa [ContractState.enterHop] using hm)]
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DefaultPhaseWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem strategyMint_closure_nonvacuous : ∃ s t v, ClosureInvD s ∧
    IdleCreditVault.mintStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    ClosureInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,t,h⟩ := ok_of_okB strengthenedMint_succeeds
  have hr := run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,ordinary_ClosureInvD,hr,
    mintStrategyTokens_preserves_ClosureInvD ordinary_ClosureInvD hr⟩

theorem strategyBurn_closure_nonvacuous : ∃ s t v, ClosureInvD s ∧
    IdleCreditVault.burnStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    ClosureInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,t,h⟩ := ok_of_okB strengthenedBurn_succeeds
  have hr := run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,ordinary_ClosureInvD,hr,
    burnStrategyTokens_preserves_ClosureInvD ordinary_ClosureInvD hr⟩

theorem cdoShareFrame_closure_nonvacuous : ∃ s t, ClosureInvD s ∧ DeployState t ∧
    CdoShareFrame s t ∧ DefaultPhaseFrame s t ∧ ClosureInvD t := by
  have hi := ordinary_ClosureInvD
  have hf : CdoShareFrame DepositNonvacuity.before DepositNonvacuity.before :=
    ⟨Steps.AddrKeep.refl _,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  exact ⟨DepositNonvacuity.before,DepositNonvacuity.before,hi,hi.1.1.1.1,hf,
    defaultPhaseFrame_of_cdoShareFrame hi.1.1.1 hf,closureInvD_of_cdoShareFrame hi hi.1.1.1.1 hf⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.DefaultPhaseWitness
