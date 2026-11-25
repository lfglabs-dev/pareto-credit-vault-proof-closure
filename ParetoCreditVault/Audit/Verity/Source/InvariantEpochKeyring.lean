import ParetoCreditVault.Audit.Verity.Source.InvariantEpochFinancialEntries
import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeInvariant
import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeInvWitnesses

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.EpochKeyring
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem depositAA_epochWord_frame (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) (n : Nat) {s t : ContractState} {v : Uint256}
    (hn : n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot)
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : t.readSlot n = s.readSlot n := by
  apply Keyring.epochDepositAA_frame ctx allowed fails href hw.cdo h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl
  all_goals simp [EpochDepositW,DepositW,AccW,SkimW,IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem depositAA_preserves_RunningEndDate (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : RunningEndDate s)
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : RunningEndDate t := by
  exact RunningEndDate.transport hi
    (depositAA_epochWord_frame ctx allowed fails amount _ (Or.inl rfl) hw href h)
    (depositAA_epochWord_frame ctx allowed fails amount _ (Or.inr rfl) hw href h)

theorem depositBB_epochWord_frame (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) (n : Nat) {s t : ContractState} {v : Uint256}
    (hn : n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot)
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : t.readSlot n = s.readSlot n := by
  apply Keyring.epochDepositBB_frame ctx allowed fails href hw.cdo h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl
  all_goals simp [EpochDepositW,DepositW,AccW,SkimW,IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem depositBB_preserves_RunningEndDate (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : RunningEndDate s)
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : RunningEndDate t := by
  exact RunningEndDate.transport hi
    (depositBB_epochWord_frame ctx allowed fails amount _ (Or.inl rfl) hw href h)
    (depositBB_epochWord_frame ctx allowed fails amount _ (Or.inr rfl) hw href h)

theorem depositDuringEpoch_epochWord_frame (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) (tr : Address) (n : Nat) {s t : ContractState} {v : Uint256}
    (hn : n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot)
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) : t.readSlot n = s.readSlot n := by
  apply Keyring.depositDuringEpoch_frame ctx allowed fails href hw.cdo h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl
  all_goals simp [DdW,DdW1,AccW,SkimW,IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem depositDuringEpoch_preserves_RunningEndDate (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) (tr : Address) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : RunningEndDate s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) : RunningEndDate t := by
  exact RunningEndDate.transport hi
    (depositDuringEpoch_epochWord_frame ctx allowed fails amount tr _ (Or.inl rfl) hw href h)
    (depositDuringEpoch_epochWord_frame ctx allowed fails amount tr _ (Or.inr rfl) hw href h)

theorem requestWithdraw_epochWord_frame (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) (tr : Address) (n : Nat) {s t : ContractState} {v : Uint256}
    (hn : n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot)
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : t.readSlot n = s.readSlot n := by
  apply Keyring.cdo_requestWithdraw_frame ctx allowed fails href hw.cdo h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl
  all_goals simp [RequestW,AccW,SkimW,BurnW,StratReqW,IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem requestWithdraw_preserves_RunningEndDate (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) (tr : Address) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : RunningEndDate s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : RunningEndDate t := by
  exact RunningEndDate.transport hi
    (requestWithdraw_epochWord_frame ctx allowed fails amount tr _ (Or.inl rfl) hw href h)
    (requestWithdraw_epochWord_frame ctx allowed fails amount tr _ (Or.inr rfl) hw href h)

inductive Entry where
  | aa | bb | during | request

def Entry.body (e : Entry) : Contract Uint256 :=
  match e with
  | .aa => IdleCDOEpochVariantKeyring.depositAA Keyring.Witness.yes 1000000
  | .bb => IdleCDOEpochVariantKeyring.depositBB Keyring.Witness.yes 1000000
  | .during => IdleCDOEpochVariantKeyring.depositDuringEpoch Keyring.Witness.yes 1000000 Steps.Witness.aa
  | .request => IdleCDOEpochVariantKeyring.requestWithdraw Keyring.Witness.yes 1000000000000000000 Steps.Witness.aa

def Entry.before (e : Entry) : ContractState := Keyring.Witness.withKeyring <|
  match e with
  | .aa | .bb => DepositNonvacuity.before
  | .during => EpochFinancialWitness.duringBefore
  | .request => CdoRequestNonvacuity.before

theorem entry_wiring (e : Entry) : DeploymentWiring e.before := by
  cases e
  · exact KeyringBridge.config_deployment DepositNonvacuity.before_InvD.1.deployment
  · exact KeyringBridge.config_deployment DepositNonvacuity.before_InvD.1.deployment
  · exact KeyringBridge.config_deployment EpochFinancialWitness.during_before_wiring
  · exact KeyringBridge.config_deployment CdoRequestNonvacuity.before_deployState.deployment

theorem entry_refines (e : Entry) :
    RefinesPareto Steps.Witness.ctx e.before.thisAddress (strategyOf e.before) (tokenOf e.before) := by
  have hc : e.before.thisAddress = Steps.Witness.cdo := by cases e <;> decide +kernel
  have hs : strategyOf e.before = Steps.Witness.strat := by cases e <;> decide +kernel
  have ht : tokenOf e.before = Steps.Witness.tok := by cases e <;> decide +kernel
  rw [hc,hs,ht]
  exact pareto_refines _ _ _

theorem entry_clause (e : Entry) : RunningEndDate e.before := by
  cases e
  · exact RunningEndDate.of_stopped (by decide +kernel)
  · exact RunningEndDate.of_stopped (by decide +kernel)
  · intro _; decide +kernel
  · intro _; decide +kernel

theorem entry_preserves (e : Entry) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : RunningEndDate s) (h : e.body s = .success v t) : RunningEndDate t := by
  cases e
  · exact depositAA_preserves_RunningEndDate _ (fun _ _ => true) (fun _ _ => false) _ hw href hi h
  · exact depositBB_preserves_RunningEndDate _ (fun _ _ => true) (fun _ _ => false) _ hw href hi h
  · exact depositDuringEpoch_preserves_RunningEndDate _ (fun _ _ => true) (fun _ _ => false) _ _ hw href hi h
  · exact requestWithdraw_preserves_RunningEndDate _ (fun _ _ => true) (fun _ _ => false) _ _ hw href hi h

theorem entries_nonvacuous (e : Entry) : ∃ s t v,
    DeploymentWiring s ∧ RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    RunningEndDate s ∧ s.readAddrSlot keyringSlot ≠ 0 ∧
    e.body s = .success v t ∧ RunningEndDate t := by
  have hok : Steps.Witness.okB (e.body.run e.before) = true := by cases e <;> decide +kernel
  obtain ⟨v,t,hr⟩ := Steps.Witness.ok_of_okB hok
  have h := run_success_iff.mp hr
  have hk : e.before.readAddrSlot keyringSlot ≠ 0 := by cases e <;> decide +kernel
  exact ⟨e.before,t,v,entry_wiring e,entry_refines e,entry_clause e,hk,h,
    entry_preserves e (entry_wiring e) (entry_refines e) (entry_clause e) h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant.EpochKeyring
