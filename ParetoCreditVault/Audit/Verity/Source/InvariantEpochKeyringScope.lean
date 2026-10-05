import ParetoCreditVault.Audit.Verity.Source.InvariantEpochKeyring
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStrategyVersions

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def EpochInitializerKey (s : ContractState) (k : StorageKey) : Prop :=
  k = .slot 0 ∨ k = .contractSlot (strategyOf s).toNat 0 ∨ k = .addr IdleCDOEpochVariant.strategy.slot

namespace EpochKeyring

theorem depositAA_initializer_frame (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed)
    (fails : Keyring.Reverts) (amount : Uint256) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t)
    (k : StorageKey) (hk : EpochInitializerKey s k) : t.storageWords k = s.storageWords k := by
  have hne : (strategyOf s).toNat ≠ s.thisAddress.toNat := natne hw.cdo.ne_strat.symm
  rcases hk with rfl | rfl | rfl
  all_goals apply Keyring.epochDepositAA_frame ctx allowed fails href hw.cdo h
  all_goals first
    | simp [OwnAlias,hne,WfKey]
    | (simp [EpochDepositW,DepositW,AccW,SkimW] <;> decide +kernel)

theorem depositAA_preserves_epoch_scope (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed)
    (fails : Keyring.Reverts) (amount : Uint256) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s := by
  have hf := depositAA_initializer_frame ctx allowed fails amount hw href h
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hf _ (Or.inr (Or.inr rfl)))
  refine ⟨KeyringBridge.epochDepositAA_preserves_deployment allowed fails hw href h,
    depositAA_preserves_RunningEndDate ctx allowed fails amount hw href hi h,
    hf _ (Or.inl rfl),?_⟩
  unfold strategyInitializedWord
  rw [hs]
  exact hf _ (Or.inr (Or.inl rfl))

theorem depositBB_initializer_frame (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed)
    (fails : Keyring.Reverts) (amount : Uint256) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t)
    (k : StorageKey) (hk : EpochInitializerKey s k) : t.storageWords k = s.storageWords k := by
  have hne : (strategyOf s).toNat ≠ s.thisAddress.toNat := natne hw.cdo.ne_strat.symm
  rcases hk with rfl | rfl | rfl
  all_goals apply Keyring.epochDepositBB_frame ctx allowed fails href hw.cdo h
  all_goals first
    | simp [OwnAlias,hne,WfKey]
    | (simp [EpochDepositW,DepositW,AccW,SkimW] <;> decide +kernel)

theorem depositBB_preserves_epoch_scope (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed)
    (fails : Keyring.Reverts) (amount : Uint256) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s := by
  have hf := depositBB_initializer_frame ctx allowed fails amount hw href h
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hf _ (Or.inr (Or.inr rfl)))
  refine ⟨KeyringBridge.epochDepositBB_preserves_deployment allowed fails hw href h,
    depositBB_preserves_RunningEndDate ctx allowed fails amount hw href hi h,
    hf _ (Or.inl rfl),?_⟩
  unfold strategyInitializedWord
  rw [hs]
  exact hf _ (Or.inr (Or.inl rfl))

theorem depositDuringEpoch_initializer_frame (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed)
    (fails : Keyring.Reverts) (amount : Uint256) (tr : Address) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t)
    (k : StorageKey) (hk : EpochInitializerKey s k) : t.storageWords k = s.storageWords k := by
  have hne : (strategyOf s).toNat ≠ s.thisAddress.toNat := natne hw.cdo.ne_strat.symm
  rcases hk with rfl | rfl | rfl
  all_goals apply Keyring.depositDuringEpoch_frame ctx allowed fails href hw.cdo h
  all_goals first
    | simp [OwnAlias,hne,WfKey]
    | (simp [DdW,DdW1,AccW,SkimW] <;> decide +kernel)

theorem depositDuringEpoch_preserves_epoch_scope (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed)
    (fails : Keyring.Reverts) (amount : Uint256) (tr : Address) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s := by
  have hf := depositDuringEpoch_initializer_frame ctx allowed fails amount tr hw href h
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hf _ (Or.inr (Or.inr rfl)))
  refine ⟨KeyringBridge.depositDuringEpoch_preserves_deployment allowed fails hw href h,
    depositDuringEpoch_preserves_RunningEndDate ctx allowed fails amount tr hw href hi h,
    hf _ (Or.inl rfl),?_⟩
  unfold strategyInitializedWord
  rw [hs]
  exact hf _ (Or.inr (Or.inl rfl))

theorem requestWithdraw_initializer_frame (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed)
    (fails : Keyring.Reverts) (amount : Uint256) (tr : Address) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t)
    (k : StorageKey) (hk : EpochInitializerKey s k) : t.storageWords k = s.storageWords k := by
  have hne : (strategyOf s).toNat ≠ s.thisAddress.toNat := natne hw.cdo.ne_strat.symm
  rcases hk with rfl | rfl | rfl
  all_goals apply Keyring.cdo_requestWithdraw_frame ctx allowed fails href hw.cdo h
  all_goals first
    | simp [OwnAlias,hne,WfKey]
    | (simp [RequestW,AccW,SkimW,BurnW,StratReqW] <;> decide +kernel)

theorem requestWithdraw_preserves_epoch_scope (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed)
    (fails : Keyring.Reverts) (amount : Uint256) (tr : Address) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s := by
  have hf := requestWithdraw_initializer_frame ctx allowed fails amount tr hw href h
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hf _ (Or.inr (Or.inr rfl)))
  refine ⟨KeyringBridge.cdo_requestWithdraw_preserves_deployment allowed fails hw href h,
    requestWithdraw_preserves_RunningEndDate ctx allowed fails amount tr hw href hi h,
    hf _ (Or.inl rfl),?_⟩
  unfold strategyInitializedWord
  rw [hs]
  exact hf _ (Or.inr (Or.inl rfl))

theorem entry_preserves_epoch_scope (e : Entry) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : RunningEndDate s) (h : e.body s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s := by
  cases e
  · exact depositAA_preserves_epoch_scope _ (fun _ _ => true) (fun _ _ => false) _ hw href hi h
  · exact depositBB_preserves_epoch_scope _ (fun _ _ => true) (fun _ _ => false) _ hw href hi h
  · exact depositDuringEpoch_preserves_epoch_scope _ (fun _ _ => true) (fun _ _ => false) _ _ hw href hi h
  · exact requestWithdraw_preserves_epoch_scope _ (fun _ _ => true) (fun _ _ => false) _ _ hw href hi h

theorem scope_entries_nonvacuous (e : Entry) : ∃ s t v,
    DeploymentWiring s ∧ RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    RunningEndDate s ∧ s.readAddrSlot keyringSlot ≠ 0 ∧ e.body s = .success v t ∧
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s := by
  obtain ⟨s,t,v,hw,href,hi,hkey,h,hpost⟩ := entries_nonvacuous e
  exact ⟨s,t,v,hw,href,hi,hkey,h,entry_preserves_epoch_scope e hw href hi h⟩

end EpochKeyring
end ParetoCreditVault.Audit.Verity.Source.Invariant
