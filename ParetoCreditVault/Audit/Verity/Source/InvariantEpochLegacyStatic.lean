import ParetoCreditVault.Audit.Verity.Source.KeyringHelpers
namespace ParetoCreditVault.Audit.Verity.Source.LegacyKeyring
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps Keyring
open ParetoCreditVault.Audit.Common.Exec
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem credential_frame (target user : Address) (policy : Uint256) {s t : ContractState} {v : Bool}
    (h : IdleCDOEpochVariant._keyringCheckCredential target policy user s = .success v t) : Frame s t := by
  unfold IdleCDOEpochVariant._keyringCheckCredential at h
  peel ok st hc
  have hf := staticCall_frame _ _ _ _ _ _ _ _ _ hc
  obtain ⟨rfl,rfl⟩ := pure_success.mp h
  exact hf

theorem wallet_frame (user : Address) {s t : ContractState} {v : Bool}
    (h : IdleCDOEpochVariant.isWalletAllowed user s = .success v t) : Frame s t := by
  unfold IdleCDOEpochVariant.isWalletAllowed at h
  gaddrK kr hk
  by_cases hz : kr = zeroAddress
  · subst hz
    rw [if_pos (by simp)] at h
    obtain ⟨rfl,rfl⟩ := pure_success.mp h
    exact frame_refl s
  · rw [if_neg (by simpa using hz)] at h
    peelu
    ggetK policy hp
    peel ok st hc
    have hf := credential_frame kr user policy hc
    obtain ⟨rfl,rfl⟩ := pure_success.mp h
    exact hf
end ParetoCreditVault.Audit.Verity.Source.LegacyKeyring
