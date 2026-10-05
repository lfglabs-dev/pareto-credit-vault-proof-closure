import ParetoCreditVault.Audit.Verity.Source.InvClaimsFrame

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before := (ClaimNonvacuity.before false).writeSlot IdleCDOEpochVariant._paused.slot 1

theorem before_TrancheInvD : TrancheInvD before := by
  refine ⟨invD_pause_repair (ClaimNonvacuity.before_Phase4InvD false) (by decide +kernel),?_,?_⟩
  all_goals
    have hslots (c : Address) (hct : c ≠ strat) :
        before.storageWords (.contractSlot c.toNat 2) =
          DepositNonvacuity.before.storageWords (.contractSlot c.toNat 2) := by
      simp [before,ClaimNonvacuity.before,DepositNonvacuity.before,
        Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,
        ContractState.withStorageWords,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
        Links.writeScopedAddr,ContractState.writeAddrSlot,Verity.defaultState,
        show strat.toNat = 3 from by decide +kernel,
        show tok.toNat = 4 from by decide +kernel]
    have hmaps (c : Address) (hct : c ≠ tok) (hcs : c ≠ strat) (u : Address) :
        before.storageWords (.scoped c.toNat (.map 0 u)) =
          DepositNonvacuity.before.storageWords (.scoped c.toNat (.map 0 u)) := by
      have hcsn : c.toNat ≠ 3 := by simpa only [show strat.toNat = 3 from by decide +kernel] using natne hcs
      have hcn : c.toNat ≠ 4 := by simpa only [show tok.toNat = 4 from by decide +kernel] using natne hct
      simp [before,ClaimNonvacuity.before,DepositNonvacuity.before,
        Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,
        ContractState.withStorageWords,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
        Links.writeScopedAddr,ContractState.writeAddrSlot,Verity.defaultState,
        show strat.toNat = 3 from by decide +kernel,
        show tok.toNat = 4 from by decide +kernel, hcn,hcsn]
    first
    | have haa : aaOf before = aa := by decide +kernel
      have hoaa : aaOf DepositNonvacuity.before = aa := by decide +kernel
      rw [haa]
      constructor
      · have hp := TrancheWitness.ordinary_TrancheInvD.2.aa.balances_le_supply
        rw [hoaa] at hp
        simpa only [hslots aa (by decide +kernel),hmaps aa (by decide +kernel) (by decide +kernel)] using hp
      · exact (before.storageWords (.contractSlot aa.toNat 2)).isLt
    | have hbb : bbOf before = bb := by decide +kernel
      have hobb : bbOf DepositNonvacuity.before = bb := by decide +kernel
      rw [hbb]
      constructor
      · have hp := TrancheWitness.ordinary_TrancheInvD.2.bb.balances_le_supply
        rw [hobb] at hp
        simpa only [hslots bb (by decide +kernel),hmaps bb (by decide +kernel) (by decide +kernel)] using hp
      · exact (before.storageWords (.contractSlot bb.toNat 2)).isLt


theorem before_ClosureInvD : ClosureInvD before := by
  have hd : before.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
  have hf : ¬ recoveryFinalized before := by unfold recoveryFinalized; decide +kernel
  have hp : DefaultPhase before :=
    ⟨fun h => False.elim (hf h),fun h => False.elim (hf h),
      fun h => False.elim (h hd),fun h _ => False.elim (h hd)⟩
  refine ⟨⟨before_TrancheInvD,hp⟩,lossPriceEpochs_of_zero ?_⟩
  have hs : strategyOf before = strat := by decide +kernel
  have hsn : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  intro e
  rw [hs]
  simp [before,ClaimNonvacuity.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
    ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hsn,ht,hc,ha,hb]

theorem strategy_phase_nonvacuous : ∃ s t amount, ClosureInvD s ∧ amount ≠ 0 ∧
    IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount t ∧
    DefaultPhaseFrame s (s.exitHop t s.thisAddress (strategyOf s)) ∧
    DefaultPhase (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hok : okB ((IdleCreditVault.claimWithdrawRequest ctx user).run
    (before.enterHop before.thisAddress (strategyOf before))) = true := by decide +kernel
  obtain ⟨amount,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  have hv : (match (IdleCreditVault.claimWithdrawRequest ctx user).run
      (before.enterHop before.thisAddress (strategyOf before)) with
      | .success a _ => a | .revert _ _ => 0) = 200 := by decide +kernel
  rw [h] at hv
  dsimp only at hv
  have hn : amount ≠ 0 := by rw [hv]; decide +kernel
  exact ⟨before,t,amount,before_ClosureInvD,hn,hr,
    strategy_claimWithdrawRequest_defaultPhaseFrame before_ClosureInvD.1.1.1 hr,
    strategy_claimWithdrawRequest_preserves_DefaultPhase before_ClosureInvD hr⟩

theorem strategy_components_nonvacuous : ∃ s t amount, ClosureInvD s ∧ amount ≠ 0 ∧
    IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount t ∧
    DefaultPhase (s.exitHop t s.thisAddress (strategyOf s)) ∧
    TrancheConsistency (s.exitHop t s.thisAddress (strategyOf s)) ∧
    RunningPaused (s.exitHop t s.thisAddress (strategyOf s)) ∧
    LossPriceEpochs (s.exitHop t s.thisAddress (strategyOf s)) ∧
    ReserveBound (s.exitHop t s.thisAddress (strategyOf s)) ∧
    APR0StampRange (s.exitHop t s.thisAddress (strategyOf s)) ∧
    ClosedPoolAPR0 (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨s,t,amount,hi,hn,h,hf,hp⟩ := strategy_phase_nonvacuous
  exact ⟨s,t,amount,hi,hn,h,hp,
    strategy_claimWithdrawRequest_preserves_TrancheConsistency hi h,
    strategy_claimWithdrawRequest_preserves_RunningPaused hi h,
    strategy_claimWithdrawRequest_preserves_lossPriceEpochs ⟨hi.1.1.1,hi.2⟩ h,
    NormalClaimClosure.strategy_claimWithdrawRequest_preserves_reserve hi.1.1.1.phase4 h,
    NormalClaimClosure.strategy_claimWithdrawRequest_preserves_stamp hi.1.1.1.phase4 h,
    NormalClaimClosure.strategy_claimWithdrawRequest_preserves_closedPool hi.1.1.1.phase4 h⟩

theorem cdo_components_nonvacuous : ∃ s t q amount, ClosureInvD s ∧ amount ≠ 0 ∧
    IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t ∧
    IdleCreditVault.claimWithdrawRequest ctx s.sender
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount q ∧
    t = s.exitHop q s.thisAddress (strategyOf s) ∧
    DefaultPhase t ∧ TrancheConsistency t ∧ RunningPaused t ∧ LossPriceEpochs t := by
  have hok : okB ((IdleCDOEpochVariant.claimWithdrawRequest ctx).run before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  cases v
  have hr := run_success_iff.mp h
  obtain ⟨amount,q,hq,he⟩ := cdo_claimWithdrawRequest_hop before_ClosureInvD hr
  have hu : before.sender = user := by decide +kernel
  have hv : (match (IdleCreditVault.claimWithdrawRequest ctx before.sender).run
      (before.enterHop before.thisAddress (strategyOf before)) with
      | .success a _ => a | .revert _ _ => 0) = 200 := by decide +kernel
  rw [run_success_iff.mpr hq] at hv
  dsimp only at hv
  have hn : amount ≠ 0 := by rw [hv]; decide +kernel
  exact ⟨before,t,q,amount,before_ClosureInvD,hn,hr,hq,he,
    cdo_claimWithdrawRequest_preserves_DefaultPhase before_ClosureInvD hr,
    cdo_claimWithdrawRequest_preserves_TrancheConsistency before_ClosureInvD hr,
    cdo_claimWithdrawRequest_preserves_RunningPaused before_ClosureInvD hr,
    cdo_claimWithdrawRequest_preserves_lossPriceEpochs ⟨before_ClosureInvD.1.1.1,before_ClosureInvD.2⟩ hr⟩

theorem strategy_transport_nonvacuous : ∃ s t amount, ClosureInvD s ∧ amount ≠ 0 ∧
    IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount t ∧
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) ∧
    StrategyTokenFrame (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) t ∧
    t.readSlot 2 = (s.enterHop s.thisAddress (strategyOf s)).readSlot 2 ∧
    (∀ u, t.storageWords (.map 0 u) =
      (s.enterHop s.thisAddress (strategyOf s)).storageWords (.map 0 u)) ∧
    TrancheConsistency (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨s,t,amount,hi,hn,h,_,_⟩ := strategy_phase_nonvacuous
  obtain ⟨hf,_⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
    _ amount t (strategyTokenState_enter hi.1.1.1.1) h
  have wi := strategyTokenState_enter hi.1.1.1.1
  have hSU : (s.enterHop s.thisAddress (strategyOf s)).thisAddress.toNat ≠
      ((s.enterHop s.thisAddress (strategyOf s)).readAddrSlot 204).toNat := by
    rw [wi.this_eq,wi.underlying_eq]; exact wi.ne_token
  have hs : t.readSlot 2 = (s.enterHop s.thisAddress (strategyOf s)).readSlot 2 := by
    apply claimWithdrawRequest_frame hSU h (.slot 2) (Or.inl rfl)
    all_goals simp [FundedKey,PostDefaultKey,DefaultedKey,LossAdjustedKey]
  have hm (u : Address) : t.storageWords (.map 0 u) =
      (s.enterHop s.thisAddress (strategyOf s)).storageWords (.map 0 u) := by
    apply claimWithdrawRequest_frame hSU h (.map 0 u) (Or.inr rfl)
    all_goals simp [FundedKey,PostDefaultKey,DefaultedKey,LossAdjustedKey]
  have hd := strategy_claimWithdrawRequest_preserves_DeployState hi.1.1.1.1 h
  exact ⟨s,t,amount,hi,hn,h,hd,hf,hs,hm,
    trancheConsistency_of_claimTokenFrame hi.1.1 hd hf hs hm⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsWitness
