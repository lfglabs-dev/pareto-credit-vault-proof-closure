import ParetoCreditVault.Audit.Verity.Source.InvariantPreLoss

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem FundedStopNonvacuity.before_Phase4InvD : Phase4InvD FundedStopNonvacuity.before := by
  apply phase4InvD_of_candidate FundedStopNonvacuity.before_CandidateInvD
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hn : strategyOf FundedStopNonvacuity.before = StopWitness.stratAddr := by decide +kernel
    rw [hn]
    have ha : StopWitness.aaAddr.toNat = 5 := by decide +kernel
    have hb : StopWitness.bbAddr.toNat = 6 := by decide +kernel
    have hs : StopWitness.stratAddr.toNat = 3 := by decide +kernel
    have ht : StopWitness.tokAddr.toNat = 4 := by decide +kernel
    have hc : StopWitness.cdoAddr.toNat = 7 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [FundedStopNonvacuity.before,StopFundedWitness.fundedState,StopFundedWitness.word,
      StopWitness.stopState,Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,ha,hb,hs,ht,hc,hbor,
      IdleCreditVault._balances,IdleCreditVault._totalSupply,IdleCreditVault.pendingWithdraws,
      IdleCreditVault.defaultRecoveryInitialized,IdleCreditVault.maxApr,IdleCDOEpochVariant.epochDuration]
  · exact closedPoolAPR0_of_zero FundedStopNonvacuity.before_receipts_zero (by decide +kernel)
theorem FundedDurationNonvacuity.before_Phase4InvD : Phase4InvD FundedDurationNonvacuity.before := by
  apply phase4InvD_of_candidate FundedDurationNonvacuity.before_CandidateInvD
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hn : strategyOf FundedDurationNonvacuity.before = StopWitness.stratAddr := by decide +kernel
    rw [hn]
    have ha : StopWitness.aaAddr.toNat = 5 := by decide +kernel
    have hb : StopWitness.bbAddr.toNat = 6 := by decide +kernel
    have hs : StopWitness.stratAddr.toNat = 3 := by decide +kernel
    have ht : StopWitness.tokAddr.toNat = 4 := by decide +kernel
    have hc : StopWitness.cdoAddr.toNat = 7 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [FundedDurationNonvacuity.before,StopFundedWitness.fundedState,StopFundedWitness.word,
      StopWitness.stopState,Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,ha,hb,hs,ht,hc,hbor,
      IdleCreditVault._balances,IdleCreditVault._totalSupply,IdleCreditVault.pendingWithdraws,
      IdleCreditVault.defaultRecoveryInitialized,IdleCreditVault.maxApr,IdleCDOEpochVariant.epochDuration]
  · exact closedPoolAPR0_of_zero FundedDurationNonvacuity.before_receipts_zero (by decide +kernel)
theorem FundedStopNonvacuity.stop_repaired_nonvacuous : ∃ s t, Phase4InvD s ∧
    IdleCDOEpochVariant.stopEpoch FundedStopNonvacuity.ctx 7 0 s = .success () t :=
  ⟨FundedStopNonvacuity.before,FundedStopNonvacuity.finished,FundedStopNonvacuity.before_Phase4InvD,FundedStopNonvacuity.stop_success⟩
theorem FundedDurationNonvacuity.duration_repaired_nonvacuous : ∃ s t, Phase4InvD s ∧
    IdleCDOEpochVariant.stopEpochWithDuration FundedDurationNonvacuity.ctx 7 0 1 0 s = .success () t :=
  ⟨FundedDurationNonvacuity.before,FundedDurationNonvacuity.durationAfter,FundedDurationNonvacuity.before_Phase4InvD,FundedDurationNonvacuity.duration_success⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant

