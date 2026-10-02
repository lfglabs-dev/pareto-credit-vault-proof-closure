import ParetoCreditVault.Audit.Verity.Source.InvariantEpochCdoAuxiliary
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochKeyring
import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeInvariant
import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeInvWitnesses

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.EpochKeyring
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem depositAA_auxWord_frame (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) (n : Nat) {s t : ContractState} {v : Uint256}
    (hn : n = IdleCDOEpochVariant.defaulted.slot ∨ n = IdleCDOEpochVariant.isEpochRunning.slot)
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : t.readSlot n = s.readSlot n := by
  apply Keyring.epochDepositAA_frame ctx allowed fails href hw.cdo h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl
  all_goals simp [EpochDepositW,DepositW,AccW,SkimW,IdleCDOEpochVariant.defaulted,IdleCDOEpochVariant.isEpochRunning,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem depositAA_preserves_DefaultStopped (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : DefaultStopped s)
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : DefaultStopped t := by
  exact DefaultStopped.transport hi
    (depositAA_auxWord_frame ctx allowed fails amount _ (Or.inl rfl) hw href h)
    (depositAA_auxWord_frame ctx allowed fails amount _ (Or.inr rfl) hw href h)

theorem depositBB_auxWord_frame (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) (n : Nat) {s t : ContractState} {v : Uint256}
    (hn : n = IdleCDOEpochVariant.defaulted.slot ∨ n = IdleCDOEpochVariant.isEpochRunning.slot)
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : t.readSlot n = s.readSlot n := by
  apply Keyring.epochDepositBB_frame ctx allowed fails href hw.cdo h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl
  all_goals simp [EpochDepositW,DepositW,AccW,SkimW,IdleCDOEpochVariant.defaulted,IdleCDOEpochVariant.isEpochRunning,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem depositBB_preserves_DefaultStopped (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : DefaultStopped s)
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : DefaultStopped t := by
  exact DefaultStopped.transport hi
    (depositBB_auxWord_frame ctx allowed fails amount _ (Or.inl rfl) hw href h)
    (depositBB_auxWord_frame ctx allowed fails amount _ (Or.inr rfl) hw href h)

theorem depositDuringEpoch_auxWord_frame (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) (tr : Address) (n : Nat) {s t : ContractState} {v : Uint256}
    (hn : n = IdleCDOEpochVariant.defaulted.slot ∨ n = IdleCDOEpochVariant.isEpochRunning.slot)
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) : t.readSlot n = s.readSlot n := by
  apply Keyring.depositDuringEpoch_frame ctx allowed fails href hw.cdo h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl
  all_goals simp [DdW,DdW1,AccW,SkimW,IdleCDOEpochVariant.defaulted,IdleCDOEpochVariant.isEpochRunning,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem depositDuringEpoch_preserves_DefaultStopped (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) (tr : Address) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : DefaultStopped s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) : DefaultStopped t := by
  exact DefaultStopped.transport hi
    (depositDuringEpoch_auxWord_frame ctx allowed fails amount tr _ (Or.inl rfl) hw href h)
    (depositDuringEpoch_auxWord_frame ctx allowed fails amount tr _ (Or.inr rfl) hw href h)

theorem requestWithdraw_auxWord_frame (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) (tr : Address) (n : Nat) {s t : ContractState} {v : Uint256}
    (hn : n = IdleCDOEpochVariant.defaulted.slot ∨ n = IdleCDOEpochVariant.isEpochRunning.slot)
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : t.readSlot n = s.readSlot n := by
  apply Keyring.cdo_requestWithdraw_frame ctx allowed fails href hw.cdo h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl
  all_goals simp [RequestW,AccW,SkimW,BurnW,StratReqW,IdleCDOEpochVariant.defaulted,IdleCDOEpochVariant.isEpochRunning,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem requestWithdraw_preserves_DefaultStopped (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (amount : Uint256) (tr : Address) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : DefaultStopped s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : DefaultStopped t := by
  exact DefaultStopped.transport hi
    (requestWithdraw_auxWord_frame ctx allowed fails amount tr _ (Or.inl rfl) hw href h)
    (requestWithdraw_auxWord_frame ctx allowed fails amount tr _ (Or.inr rfl) hw href h)


theorem entry_aux (e : Entry) : DefaultStopped e.before := by
  intro hd
  have hz : e.before.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by cases e <;> decide +kernel
  exact False.elim (hd hz)

theorem entry_preserves_aux (e : Entry) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : DefaultStopped s) (h : e.body s = .success v t) : DefaultStopped t := by
  cases e
  · exact depositAA_preserves_DefaultStopped _ (fun _ _ => true) (fun _ _ => false) _ hw href hi h
  · exact depositBB_preserves_DefaultStopped _ (fun _ _ => true) (fun _ _ => false) _ hw href hi h
  · exact depositDuringEpoch_preserves_DefaultStopped _ (fun _ _ => true) (fun _ _ => false) _ _ hw href hi h
  · exact requestWithdraw_preserves_DefaultStopped _ (fun _ _ => true) (fun _ _ => false) _ _ hw href hi h

theorem entries_aux_nonvacuous (e : Entry) : ∃ s t v,
    DeploymentWiring s ∧ RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    DefaultStopped s ∧ s.readAddrSlot keyringSlot ≠ 0 ∧
    e.body s = .success v t ∧ DefaultStopped t := by
  have hok : Steps.Witness.okB (e.body.run e.before) = true := by cases e <;> decide +kernel
  obtain ⟨v,t,hr⟩ := Steps.Witness.ok_of_okB hok
  have h := run_success_iff.mp hr
  have hk : e.before.readAddrSlot keyringSlot ≠ 0 := by cases e <;> decide +kernel
  exact ⟨e.before,t,v,entry_wiring e,entry_refines e,entry_aux e,hk,h,
    entry_preserves_aux e (entry_wiring e) (entry_refines e) (entry_aux e) h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant.EpochKeyring
