import ParetoCreditVault.Audit.Verity.Source.KeyringBridge

namespace ParetoCreditVault.Audit.Verity.Source.KeyringBridge
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Steps

/-- All three persistent keyring fields. This predicate includes the unused
withdraw flag; admission changes no keyring configuration. -/
def KeyringKey (k : StorageKey) : Prop :=
  k = .addr IdleCDOEpochVariantKeyring.keyring.slot ∨
  k = .slot IdleCDOEpochVariantKeyring.keyringPolicyId.slot ∨
  k = .slot IdleCDOEpochVariantKeyring.keyringAllowWithdraw.slot

theorem epochDepositAA_keyring_slots (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb tr : Address} {s t : ContractState} {amount v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context base allowed fails) amount s = .success v t)
    (k : StorageKey) (hk : KeyringKey k) : t.storageWords k = s.storageWords k := by
  rcases hk with rfl | rfl | rfl
  all_goals
    exact Keyring.epochDepositAA_frame base allowed fails href hw h _
      (by simp [OwnAlias]) (by simp [WfKey])
      (by simp [EpochDepositW, DepositW, AccW, SkimW]<;> decide +kernel)

theorem epochDepositBB_keyring_slots (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb tr : Address} {s t : ContractState} {amount v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context base allowed fails) amount s = .success v t)
    (k : StorageKey) (hk : KeyringKey k) : t.storageWords k = s.storageWords k := by
  rcases hk with rfl | rfl | rfl
  all_goals
    exact Keyring.epochDepositBB_frame base allowed fails href hw h _
      (by simp [OwnAlias]) (by simp [WfKey])
      (by simp [EpochDepositW, DepositW, AccW, SkimW]<;> decide +kernel)

theorem depositDuringEpoch_keyring_slots (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb tr : Address} {s t : ContractState} {amount v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context base allowed fails) amount tr s = .success v t)
    (k : StorageKey) (hk : KeyringKey k) : t.storageWords k = s.storageWords k := by
  rcases hk with rfl | rfl | rfl
  all_goals
    exact Keyring.depositDuringEpoch_frame base allowed fails href hw h _
      (by simp [OwnAlias]) (by simp [WfKey])
      (by simp [DdW, DdW1, AccW, SkimW]<;> decide +kernel)

theorem cdo_requestWithdraw_keyring_slots (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb tr : Address} {s t : ContractState} {amount v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context base allowed fails) amount tr s = .success v t)
    (k : StorageKey) (hk : KeyringKey k) : t.storageWords k = s.storageWords k := by
  rcases hk with rfl | rfl | rfl
  all_goals
    exact Keyring.cdo_requestWithdraw_frame base allowed fails href hw h _
      (by simp [OwnAlias]) (by simp [WfKey])
      (by simp [RequestW, AccW, SkimW, BurnW, StratReqW]<;> decide +kernel)
theorem depositAA_keyring_slots (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {s t : ContractState} {amount v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOCreditVault.depositAA (Keyring.context base allowed fails) amount s = .success v t)
    (k : StorageKey) (hk : KeyringKey k) : t.storageWords k = s.storageWords k := by
  rcases hk with rfl | rfl | rfl
  all_goals
    exact Steps.depositAA_frame (Keyring.context_refines href allowed fails) hw h _
      (by simp [OwnAlias]) (by simp [WfKey])
      (by simp [DepositW, AccW, SkimW]<;> decide +kernel)

theorem depositBB_keyring_slots (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {s t : ContractState} {amount v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOCreditVault.depositBB (Keyring.context base allowed fails) amount s = .success v t)
    (k : StorageKey) (hk : KeyringKey k) : t.storageWords k = s.storageWords k := by
  rcases hk with rfl | rfl | rfl
  all_goals
    exact Steps.depositBB_frame (Keyring.context_refines href allowed fails) hw h _
      (by simp [OwnAlias]) (by simp [WfKey])
      (by simp [DepositW, AccW, SkimW]<;> decide +kernel)

theorem epochDeposit_keyring_slots (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb tr : Address} {s t : ContractState} {amount v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hne : s.thisAddress ≠ tr)
    (h : IdleCDOEpochVariantKeyring._deposit (Keyring.context base allowed fails) amount tr s = .success v t)
    (k : StorageKey) (hk : KeyringKey k) : t.storageWords k = s.storageWords k := by
  rcases hk with rfl | rfl | rfl
  all_goals
    exact Keyring.epochDeposit_frame base allowed fails href hw hne h _
      (by simp [OwnAlias]) (by simp [WfKey])
      (by simp [EpochDepositW, DepositW, AccW, SkimW]<;> decide +kernel)


end ParetoCreditVault.Audit.Verity.Source.KeyringBridge
