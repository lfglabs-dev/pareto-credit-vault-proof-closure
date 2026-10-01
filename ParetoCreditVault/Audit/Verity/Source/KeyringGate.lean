import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariantKeyring
import ParetoCreditVault.Audit.Verity.Source.KeyringRefinement
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochOps

namespace ParetoCreditVault.Audit.Verity.Source.Keyring

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec

/-- The generated wrapper respects both the arbitrary answer and the view frame. -/
theorem credential_success (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) (target : Address) (policy : Uint256) (user : Address)
    {s t : ContractState} {v : Bool}
    (h : Cdo.IdleCDOEpochVariantKeyring._keyringCheckCredential
      (context base allowed fails) target policy user s = .success v t) :
    v = allowed policy.val user ∧ Frame s t := by
  unfold Cdo.IdleCDOEpochVariantKeyring._keyringCheckCredential at h
  peel ok st hc
  have ha := typed_answer (by intro b; cases b <;> decide) base allowed fails target policy user _ hc
  have hf := staticCall_frame _ _ _ _ _ _ _ _ _ hc
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  exact ⟨ha, hf⟩

/-- Successful wallet evaluation reads the keyring's arbitrary answer and
preserves all state except the call journal and returndata. -/
theorem wallet_success (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) (user : Address)
    {s t : ContractState} {v : Bool}
    (h : Cdo.IdleCDOEpochVariantKeyring.isWalletAllowed
      (context base allowed fails) user s = .success v t) :
    v = (if s.readAddrSlot Cdo.IdleCDOEpochVariantKeyring.keyring.slot = zeroAddress then true
      else allowed (s.readSlot Cdo.IdleCDOEpochVariantKeyring.keyringPolicyId.slot).val user) ∧
    Frame s t := by
  unfold Cdo.IdleCDOEpochVariantKeyring.isWalletAllowed at h
  gaddrK kr hk
  by_cases hz : kr = zeroAddress
  · subst hz
    rw [if_pos (by simp)] at h
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    exact ⟨by simp [← hk], ⟨s.calls, s.returndata, rfl⟩⟩
  · rw [if_neg (by simpa using hz)] at h
    peelu
    ggetK policy hp
    peel ok st hc
    obtain ⟨ha, hf⟩ := credential_success base allowed fails kr policy user hc
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    refine ⟨?_, hf⟩
    rw [← hk, ← hp, if_neg hz]
    exact ha

/-- The legacy exact-state wallet result holds when the keyring is unset. -/
theorem wallet_zero (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) (user : Address)
    {s t : ContractState} {v : Bool}
    (hk : s.readAddrSlot Cdo.IdleCDOEpochVariantKeyring.keyring.slot = zeroAddress)
    (h : Cdo.IdleCDOEpochVariantKeyring.isWalletAllowed
      (context base allowed fails) user s = .success v t) : v = true ∧ t = s := by
  unfold Cdo.IdleCDOEpochVariantKeyring.isWalletAllowed at h
  gaddrK kr hkr
  have hz : kr = zeroAddress := hkr.trans hk
  subst hz
  simp only [beq_self_eq_true, if_true] at h
  exact ⟨(pure_success.mp h).1.symm, (pure_success.mp h).2.symm⟩

end ParetoCreditVault.Audit.Verity.Source.Keyring
