import ParetoCreditVault.Audit.Verity.Source.InvariantEpochClaims
import ParetoCreditVault.Audit.Verity.Source.InvariantDuringEpoch

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Steps
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem depositAA_epochWord_frame (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (n : Nat) {s t : ContractState} {v : Uint256}
    (hn : n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot)
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0)
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : t.readSlot n = s.readSlot n := by
  apply epochDepositAA_frame href hw.cdo hkey h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl
  all_goals simp [EpochDepositW,DepositW,AccW,SkimW,IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem depositAA_preserves_RunningEndDate (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : RunningEndDate t := by
  exact RunningEndDate.transport hi
    (depositAA_epochWord_frame ctx amount _ (Or.inl rfl) hw href hkey h)
    (depositAA_epochWord_frame ctx amount _ (Or.inr rfl) hw href hkey h)

theorem depositBB_epochWord_frame (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (n : Nat) {s t : ContractState} {v : Uint256}
    (hn : n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot)
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0)
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : t.readSlot n = s.readSlot n := by
  apply epochDepositBB_frame href hw.cdo hkey h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl
  all_goals simp [EpochDepositW,DepositW,AccW,SkimW,IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem depositBB_preserves_RunningEndDate (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : RunningEndDate t := by
  exact RunningEndDate.transport hi
    (depositBB_epochWord_frame ctx amount _ (Or.inl rfl) hw href hkey h)
    (depositBB_epochWord_frame ctx amount _ (Or.inr rfl) hw href hkey h)

theorem depositDuringEpoch_epochWord_frame (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (tr : Address) (n : Nat) {s t : ContractState} {v : Uint256}
    (hn : n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot)
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0)
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : t.readSlot n = s.readSlot n := by
  apply depositDuringEpoch_frame href hw.cdo hkey h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl
  all_goals simp [DdW,DdW1,AccW,SkimW,IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem depositDuringEpoch_preserves_RunningEndDate (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (tr : Address) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : RunningEndDate t := by
  exact RunningEndDate.transport hi
    (depositDuringEpoch_epochWord_frame ctx amount tr _ (Or.inl rfl) hw href hkey h)
    (depositDuringEpoch_epochWord_frame ctx amount tr _ (Or.inr rfl) hw href hkey h)

theorem requestWithdraw_epochWord_frame (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (tr : Address) (n : Nat) {s t : ContractState} {v : Uint256}
    (hn : n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot)
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : t.readSlot n = s.readSlot n := by
  apply cdo_requestWithdraw_frame href hw.cdo hkey h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl
  all_goals simp [RequestW,AccW,SkimW,BurnW,StratReqW,IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem requestWithdraw_preserves_RunningEndDate (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (tr : Address) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : RunningEndDate t := by
  exact RunningEndDate.transport hi
    (requestWithdraw_epochWord_frame ctx amount tr _ (Or.inl rfl) hw href hkey h)
    (requestWithdraw_epochWord_frame ctx amount tr _ (Or.inr rfl) hw href hkey h)

namespace EpochFinancialWitness
open Steps.Witness

theorem deposit_before_RunningEndDate : RunningEndDate DepositNonvacuity.before :=
  RunningEndDate.of_stopped (by decide +kernel)

theorem depositAA_nonvacuous : ∃ (s t : ContractState) (v : Uint256),
    DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧ RunningEndDate s ∧
    IdleCDOEpochVariant.depositAA ctx 1000000 s = .success v t ∧ RunningEndDate t := by
  have hw := DepositNonvacuity.before_InvD.1.deployment
  have href : RefinesPareto ctx DepositNonvacuity.before.thisAddress
      (strategyOf DepositNonvacuity.before) (tokenOf DepositNonvacuity.before) := by
    have hc : DepositNonvacuity.before.thisAddress = cdo := by decide +kernel
    have hs : strategyOf DepositNonvacuity.before = strat := by decide +kernel
    have ht : tokenOf DepositNonvacuity.before = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hk : DepositNonvacuity.before.readAddrSlot keyringSlot = 0 := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB DepositNonvacuity.epochAA_succeeds
  have h := run_success_iff.mp hr
  exact ⟨DepositNonvacuity.before,t,v,hw,href,hk,deposit_before_RunningEndDate,h,
    depositAA_preserves_RunningEndDate ctx 1000000 hw href hk deposit_before_RunningEndDate h⟩

theorem depositBB_nonvacuous : ∃ (s t : ContractState) (v : Uint256),
    DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧ RunningEndDate s ∧
    IdleCDOEpochVariant.depositBB ctx 1000000 s = .success v t ∧ RunningEndDate t := by
  have hw := DepositNonvacuity.before_InvD.1.deployment
  have href : RefinesPareto ctx DepositNonvacuity.before.thisAddress
      (strategyOf DepositNonvacuity.before) (tokenOf DepositNonvacuity.before) := by
    have hc : DepositNonvacuity.before.thisAddress = cdo := by decide +kernel
    have hs : strategyOf DepositNonvacuity.before = strat := by decide +kernel
    have ht : tokenOf DepositNonvacuity.before = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hk : DepositNonvacuity.before.readAddrSlot keyringSlot = 0 := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB DepositNonvacuity.epochBB_succeeds
  have h := run_success_iff.mp hr
  exact ⟨DepositNonvacuity.before,t,v,hw,href,hk,deposit_before_RunningEndDate,h,
    depositBB_preserves_RunningEndDate ctx 1000000 hw href hk deposit_before_RunningEndDate h⟩

def duringBefore : ContractState := Interest1Stop.tickState EpochEndWitness.started 2000 user

theorem during_before_wiring : DeploymentWiring duringBefore := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem during_nonvacuous : ∃ (s t : ContractState) (v : Uint256),
    DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧ RunningEndDate s ∧
    IdleCDOEpochVariant.depositDuringEpoch ctx 1000000 aa s = .success v t ∧ RunningEndDate t := by
  have hc : duringBefore.thisAddress = cdo := by decide +kernel
  have hs : strategyOf duringBefore = strat := by decide +kernel
  have ht : tokenOf duringBefore = tok := by decide +kernel
  have href : RefinesPareto ctx duringBefore.thisAddress (strategyOf duringBefore) (tokenOf duringBefore) := by
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hk : duringBefore.readAddrSlot keyringSlot = 0 := by decide +kernel
  have hi : RunningEndDate duringBefore := by intro _; decide +kernel
  have hok : okB ((IdleCDOEpochVariant.depositDuringEpoch ctx 1000000 aa).run duringBefore) = true := by
    decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  have h := run_success_iff.mp hr
  exact ⟨duringBefore,t,v,during_before_wiring,href,hk,hi,h,
    depositDuringEpoch_preserves_RunningEndDate ctx 1000000 aa during_before_wiring href hk hi h⟩

theorem request_nonvacuous : ∃ (s t : ContractState) (v : Uint256),
    DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧ RunningEndDate s ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧ RunningEndDate t := by
  have hw := CdoRequestNonvacuity.before_deployState.deployment
  have href : RefinesPareto ctx CdoRequestNonvacuity.before.thisAddress
      (strategyOf CdoRequestNonvacuity.before) (tokenOf CdoRequestNonvacuity.before) := by
    have hc : CdoRequestNonvacuity.before.thisAddress = cdo := by decide +kernel
    have hs : strategyOf CdoRequestNonvacuity.before = strat := by decide +kernel
    have ht : tokenOf CdoRequestNonvacuity.before = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hk : CdoRequestNonvacuity.before.readAddrSlot keyringSlot = 0 := by decide +kernel
  have hi : RunningEndDate CdoRequestNonvacuity.before := by intro _; decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB CdoRequestNonvacuity.succeeds
  have h := run_success_iff.mp hr
  exact ⟨CdoRequestNonvacuity.before,t,v,hw,href,hk,hi,h,
    requestWithdraw_preserves_RunningEndDate ctx 1000000000000000000 aa hw href hk hi h⟩
end EpochFinancialWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
