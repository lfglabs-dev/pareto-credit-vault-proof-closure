import ParetoCreditVault.Audit.Verity.Source.G1Apr0History

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Invariant Apr0Full Steps Cdo

/-- Original generated public administrative setters. -/
inductive Apr0AdminEntry where
  | epochParams (duration buffer : Uint256)
  | instant (delay delta : Uint256) (disable : Bool)
  | keyring (key : Address) (policy : Uint256)
  | depositDisabled (disabled : Bool)
  | interestMinted (minted : Bool)
  | programmable (enabled : Bool)

def Apr0AdminEntry.body : Apr0AdminEntry → Contract Unit
  | .epochParams duration buffer => IdleCDOEpochVariant.setEpochParams duration buffer
  | .instant delay delta disable => IdleCDOEpochVariant.setInstantWithdrawParams delay delta disable
  | .keyring key policy => IdleCDOEpochVariant.setKeyringParams key policy
  | .depositDisabled disabled => IdleCDOEpochVariant.setIsDepositDuringEpochDisabled disabled
  | .interestMinted minted => IdleCDOEpochVariant.setIsInterestMinted minted
  | .programmable enabled => IdleCDOEpochVariant.setIsProgrammableBorrower enabled

/-- Generated setters only write the listed CDO scalar/address words. -/
def Apr0AdminWrite (k : StorageKey) : Prop :=
  k = .slot 287 ∨ k = .slot 298 ∨ k = .slot 288 ∨ k = .slot 293 ∨ k = .slot 1296001 ∨
  k = .addr 1296003 ∨ k = .slot 297 ∨ k = .slot 301 ∨
  k = .slot 1301001 ∨ k = .slot 240

/-- Success inversion of actual setter bodies, including authorization calls. -/
theorem public_admin_storage_frame (entry : Apr0AdminEntry) {s t : ContractState}
    (h : entry.body s = .success () t) (k : StorageKey) (hk : ¬ Apr0AdminWrite k) :
    t.storageWords k = s.storageWords k := by
  cases entry <;> simp only [Apr0AdminEntry.body,
    IdleCDOEpochVariant.setEpochParams, IdleCDOEpochVariant.setInstantWithdrawParams, IdleCDOEpochVariant.setKeyringParams,
    IdleCDOEpochVariant.setIsDepositDuringEpochDisabled, IdleCDOEpochVariant.setIsInterestMinted,
    IdleCDOEpochVariant.setIsProgrammableBorrower] at h
  all_goals
    peel auth s1 hauth
  all_goals first
    | obtain ⟨rd, rfl⟩ := stopEpoch_authorize_state _ _ hauth
    | obtain rfl := epoch_owner_check_state hauth
  all_goals try simp only [IdleCDOEpochVariant.paused] at h
  all_goals request_run
  all_goals try
    obtain ⟨_, rfl⟩ := checkNotAllowed_success (by assumption)
  all_goals
    simp only [Apr0AdminWrite, not_or] at hk
    simp_all [ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.bufferPeriod,
      IdleCDOEpochVariant.instantWithdrawDelay, IdleCDOEpochVariant.instantWithdrawAprDelta,
      IdleCDOEpochVariant.disableInstantWithdraw, IdleCDOEpochVariant.keyring,
      IdleCDOEpochVariant.keyringPolicyId, IdleCDOEpochVariant.isDepositDuringEpochDisabled,
      IdleCDOEpochVariant.isInterestMinted, IdleCDOEpochVariant.isProgrammableBorrower]

/-- APR0 rates, receipts, epoch and default flag survive each original setter. -/
theorem public_admin_apr0_frames (entry : Apr0AdminEntry) {s t : ContractState}
    (h : entry.body s = .success () t) :
    (∀ e, (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
    (∀ (u : Address) (offset : Nat), (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset) ∧
    epoch (strategyView t) = epoch (strategyView s) ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
  have hf := public_admin_storage_frame entry h
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress
    (hf (.addr 212) (by simp [Apr0AdminWrite]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    simp only [strategyView, ContractState.enterHop_readMapUint, hs]
    exact hf _ (by simp [Apr0AdminWrite])
  · intro u offset
    simp only [strategyView, ContractState.enterHop_readMapChain, hs]
    exact hf _ (by simp [Apr0AdminWrite])
  · simp only [epoch, strategyView, ContractState.enterHop_readSlot, hs]
    exact hf _ (by simp [Apr0AdminWrite])
  · exact hf _ (by simp [Apr0AdminWrite, IdleCDOEpochVariant.defaulted])

/-- Each generated public setter preserves boundary rate freshness. -/
theorem public_admin_preserves_Apr0RateFresh (entry : Apr0AdminEntry) {s t : ContractState}
    (hf : Apr0RateFresh s) (h : entry.body s = .success () t) : Apr0RateFresh t := by
  have hr := public_admin_apr0_frames entry h
  intro hn e he
  rw [hr.2.2.1] at he
  rw [hr.1 e]
  exact hf (hr.2.2.2.symm.trans hn) e he

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
