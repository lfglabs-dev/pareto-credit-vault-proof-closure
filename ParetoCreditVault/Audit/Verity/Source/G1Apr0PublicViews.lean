import ParetoCreditVault.Audit.Verity.Source.G1Apr0AccountingFrame

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Invariant Apr0Full Steps Cdo

/-- The original wallet query is journal-only even with a nonzero keyring. -/
theorem public_isWalletAllowed_journal {user : Address} {s t : ContractState} {v : Bool}
    (h : IdleCDOEpochVariant.isWalletAllowed user s = .success v t) : Jrnl s t := by
  unfold IdleCDOEpochVariant.isWalletAllowed at h
  gaddrK key hkey
  split at h
  · obtain ⟨_, ht⟩ := pure_success.mp h
    rw [← ht]; exact Jrnl.refl _
  · peelu
    gget policy hpolicy
    peel ok q hcheck
    unfold IdleCDOEpochVariant._keyringCheckCredential at hcheck
    rw [bindM_success] at hcheck
    obtain ⟨result, r, hstatic, hcheck⟩ := hcheck
    obtain ⟨_, ht⟩ := pure_success.mp hcheck
    have hf := staticCall_frame _ _ _ _ _ _ _ _ _ hstatic
    obtain ⟨ca, rd, hr⟩ := hf
    rw [← ht, hr] at h
    obtain ⟨_, ht⟩ := pure_success.mp h
    rw [← ht]
    exact frame_jrnl ⟨ca, rd, rfl⟩

/-- The actual public withdrawal preview does not mutate storage. -/
theorem public_maxWithdrawable_journal {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb tr user : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hne : s.thisAddress ≠ tr)
    (h : IdleCDOEpochVariant.maxWithdrawable ctx user tr s = .success v t) : Jrnl s t := by
  unfold IdleCDOEpochVariant.maxWithdrawable at h
  peel bal s1 hbal
  obtain ⟨_, hj⟩ := userTrancheBal_value hne hbal
  obtain ⟨ev, ca, rd, rfl⟩ := hj.exists'
  peel under s2 hund
  obtain ⟨_, hj⟩ := trancheToUnderlyings_value hund
  obtain ⟨ev, ca, rd, rfl⟩ := (frame_jrnl hj).of_withJ.exists'
  peel now s3 hnow
  obtain ⟨_, ht⟩ := blockTimestamp_inv hnow
  subst s3
  peel harvest s4 hharvest
  obtain ⟨_, ht⟩ := getStorage_inv hharvest
  subst s4
  astepE elapsed helapsed
  peel fee s5 hfee
  obtain ⟨_, hj⟩ := calculateManagementFee_value _ _ hfee
  obtain ⟨ev, ca, rd, rfl⟩ := (frame_jrnl hj).of_withJ.exists'
  astepE net hnet
  peel interest s6 hint
  obtain ⟨_, hj⟩ := calcInterestWithdrawRequest_value (href_of_keep href (keep_withJ _ ev ca rd))
    hw.withJ' hint
  obtain ⟨ev, ca, rd, rfl⟩ := hj.of_withJ.exists'
  peel fees s7 hfees
  obtain ⟨_, hj⟩ := totalWithdrawFees_value hfees
  obtain ⟨ev, ca, rd, rfl⟩ := (frame_jrnl hj).of_withJ.exists'
  astepE gross hgross
  astepE total htotal
  obtain ⟨_, ht⟩ := pure_success.mp h
  rw [← ht]; exact jrnl_withJ _ _ _ _

/-- Journal-only generated calls preserve all APR0 observations. -/
theorem public_journal_apr0_frames {s t : ContractState} (h : Jrnl s t) :
    (∀ e, (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
    (∀ (u : Address) (offset : Nat), (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset) ∧
    epoch (strategyView t) = epoch (strategyView s) ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
  obtain ⟨ev, ca, rd, rfl⟩ := h.exists'
  exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- Journal-only public queries preserve the requested boundary freshness. -/
theorem public_journal_preserves_Apr0RateFresh {s t : ContractState}
    (h : Jrnl s t) (hf : Apr0RateFresh s) : Apr0RateFresh t := by
  obtain ⟨ev, ca, rd, rfl⟩ := h.exists'
  exact hf

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
