import ParetoCreditVault.Audit.Verity.Source.InvariantTrancheConsistency


namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Steps Cdo

theorem trancheConsistency_of_cdoShareFrame {s t : ContractState}
    (hi : InvD s) (ht : TrancheConsistency s) (hf : CdoShareFrame s t) :
    TrancheConsistency t := by
  have haa : aaOf t = aaOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
  have hc (tr : Address) (hn : s.thisAddress ≠ tr) (hp : TokenConsistency s tr 0 2) :
      TokenConsistency t tr 0 2 := by
    constructor
    · have hm (u : Address) : t.storageWords (.scoped tr.toNat (.map 0 u)) =
          s.storageWords (.scoped tr.toNat (.map 0 u)) :=
        hf.maps _ _ (Steps.natne hn.symm) rfl (by simp)
      have hs := hf.slots tr.toNat 2 (Steps.natne hn.symm) (by decide +kernel)
      simpa only [hm,hs] using hp.balances_le_supply
    · exact (t.storageWords (.contractSlot tr.toNat 2)).isLt
  rw [show TrancheConsistency t ↔
      TokenConsistency t (aaOf t) 0 2 ∧ TokenConsistency t (bbOf t) 0 2 from
      ⟨fun h => ⟨h.aa,h.bb⟩,fun h => ⟨h.1,h.2⟩⟩,haa,hbb]
  exact ⟨hc _ hi.1.deployment.cdo.ne_aa ht.aa,hc _ hi.1.deployment.cdo.ne_bb ht.bb⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
theorem mintStrategyTokens_preserves_TrancheInvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : TrancheInvD s)
    (h : IdleCreditVault.mintStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := mintStrategyTokens_preserves_DeployState hi.1.1 h
  have hj := (Steps.strategy_mintStrategyTokens_success h).2
  have hj' : Steps.Jrnl
      (Steps.strategyMint (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) t := hj
  have ha := (Steps.keep_strategyMint _ _ _).of_jrnl hj'
  refine ⟨mintStrategyTokens_preserves_InvD hi.1 h,trancheConsistency_of_cdoShareFrame hi.1 hi.2 ?_⟩
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj'.sw]
  simp only [Steps.strategyMint, mapState_storageWords, ContractState.storageWords_writeMap]
  rw [if_neg (by simpa [ContractState.enterHop] using hm)]
  rw [ContractState.storageWords_writeSlot, if_neg (by simpa using hn)]

theorem burnStrategyTokens_preserves_TrancheInvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : TrancheInvD s)
    (h : IdleCreditVault.burnStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := burnStrategyTokens_preserves_DeployState hi.1.1 h
  have hj := (Steps.strategy_burnStrategyTokens_success h).2
  have ha' : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s))
      (Steps.strategyBurn (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) :=
    (Steps.AddrKeep.mapState _ _ _ _).trans (Steps.AddrKeep.writeSlot _ _ _)
  have ha := ha'.of_jrnl hj
  refine ⟨burnStrategyTokens_preserves_InvD hi.1 h,trancheConsistency_of_cdoShareFrame hi.1 hi.2 ?_⟩
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj.sw]
  simp only [Steps.strategyBurn, ContractState.storageWords_writeSlot]
  rw [if_neg (by simpa using hn)]
  rw [mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa [ContractState.enterHop] using hm)]


end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem ordinary_TrancheInvD : TrancheInvD DepositNonvacuity.before := by
  refine ⟨DepositNonvacuity.before_InvD,?_,?_⟩
  · have ha : aaOf DepositNonvacuity.before = aa := by decide +kernel
    rw [ha]
    apply tokenConsistency_of_single_balance (addressIndex user) 1000000000
    · intro u
      have hu := address_eq_index u user
      have haa : aa.toNat = 1 := by decide +kernel
      have hbb : bb.toNat = 2 := by decide +kernel
      have hss : strat.toNat = 3 := by decide +kernel
      have htt : tok.toNat = 4 := by decide +kernel
      have hcc : cdo.toNat = 7 := by decide +kernel
      simp [DepositNonvacuity.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
        Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
        ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,
        haa,hbb,hss,htt,hcc,hu]
      split <;> rfl
    · decide +kernel
  · have hb : bbOf DepositNonvacuity.before = bb := by decide +kernel
    rw [hb]
    apply Deployment.tokenConsistency_of_zero_balances
    intro u
    have haa : aa.toNat = 1 := by decide +kernel
    have hbb : bb.toNat = 2 := by decide +kernel
    have hss : strat.toNat = 3 := by decide +kernel
    have htt : tok.toNat = 4 := by decide +kernel
    have hcc : cdo.toNat = 7 := by decide +kernel
    simp [DepositNonvacuity.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
      Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
      ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,
      haa,hbb,hss,htt,hcc]

theorem strategyMint_nonvacuous : ∃ s t v, TrancheInvD s ∧
    IdleCreditVault.mintStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,t,h⟩ := ok_of_okB strengthenedMint_succeeds
  have hr := run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,ordinary_TrancheInvD,hr,
    mintStrategyTokens_preserves_TrancheInvD ordinary_TrancheInvD hr⟩

theorem strategyBurn_nonvacuous : ∃ s t v, TrancheInvD s ∧
    IdleCreditVault.burnStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,t,h⟩ := ok_of_okB strengthenedBurn_succeeds
  have hr := run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,ordinary_TrancheInvD,hr,
    burnStrategyTokens_preserves_TrancheInvD ordinary_TrancheInvD hr⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source

theorem tranche_frame_nonvacuous : ∃ s t, InvD s ∧ TrancheConsistency s ∧
    CdoShareFrame s t ∧ TrancheConsistency t := by
  have hi := ordinary_TrancheInvD
  have hf : CdoShareFrame DepositNonvacuity.before DepositNonvacuity.before :=
    ⟨Steps.AddrKeep.refl _,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  exact ⟨DepositNonvacuity.before,DepositNonvacuity.before,hi.1,hi.2,hf,
    trancheConsistency_of_cdoShareFrame hi.1 hi.2 hf⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness
