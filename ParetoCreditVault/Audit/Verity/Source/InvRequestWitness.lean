import ParetoCreditVault.Audit.Verity.Source.InvRequestPhase

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before := CdoRequestNonvacuity.before.writeSlot IdleCDOEpochVariant._paused.slot 1

theorem before_TrancheInvD : TrancheInvD before := by
  refine ⟨invD_pause_repair CdoRequestNonvacuity.before_Phase4InvD (by decide +kernel),?_,?_⟩
  · have ha : aaOf before = aa := by decide +kernel
    rw [ha]
    apply tokenConsistency_of_single_balance (addressIndex user) 1000000000000000000
    · intro u
      have hu := address_eq_index u user
      have haa : aa.toNat = 1 := by decide +kernel
      have hbb : bb.toNat = 2 := by decide +kernel
      have hss : strat.toNat = 3 := by decide +kernel
      have htt : tok.toNat = 4 := by decide +kernel
      have hcc : cdo.toNat = 7 := by decide +kernel
      simp [before,CdoRequestNonvacuity.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
        Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
        ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,
        haa,hbb,hss,htt,hcc,hu]
      split <;> rfl
    · decide +kernel
  · have hb : bbOf before = bb := by decide +kernel
    rw [hb]
    apply Deployment.tokenConsistency_of_zero_balances
    intro u
    have haa : aa.toNat = 1 := by decide +kernel
    have hbb : bb.toNat = 2 := by decide +kernel
    have hss : strat.toNat = 3 := by decide +kernel
    have htt : tok.toNat = 4 := by decide +kernel
    have hcc : cdo.toNat = 7 := by decide +kernel
    simp [before,CdoRequestNonvacuity.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
      Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
      ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,
      haa,hbb,hss,htt,hcc]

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
  simp [before,CdoRequestNonvacuity.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
    ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hsn,ht,hc,ha,hb]

theorem request_phaseLoss_nonvacuous : ∃ s t v, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧ CdoDoesNotRequestItself s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    DefaultPhaseFrame s t ∧ DefaultPhase t ∧ LossPriceEpochs t := by
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  have ht : tokenOf before = tok := by decide +kernel
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  have hk : before.readAddrSlot keyringSlot = 0 := by decide +kernel
  have hn : CdoDoesNotRequestItself before := by unfold CdoDoesNotRequestItself; decide +kernel
  have hok : okB ((IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa).run before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  obtain ⟨hf,hp,hl⟩ := cdo_requestWithdraw_preserves_phaseLoss href hk before_ClosureInvD hr
  exact ⟨before,t,v,before_ClosureInvD,href,hk,hn,by decide +kernel,hr,hf,hp,hl⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestWitness
