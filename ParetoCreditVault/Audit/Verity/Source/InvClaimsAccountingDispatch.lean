import ParetoCreditVault.Audit.Verity.Source.InvClaimsCheckedBasis

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsAccounting
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps APR0Closure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem defaulted_preserves_lossEpochs {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : DefaultedClaimPost s t user amount) (hi : ActiveLossPriceEpochs s) : ActiveLossPriceEpochs t := by
  have he : t.readSlot 216 = s.readSlot 216 :=
    defaultedClaimPost_frame hf (.slot 216) (Or.inl rfl) (by simp [DefaultedKey])
  intro e hn
  have hm := defaultedClaimPost_frame hf (.mapUint 230 e) (Or.inr rfl) (by simp [DefaultedKey])
  change t.storageWords (.mapUint 230 e) ≠ 0 at hn
  rw [hm] at hn
  rw [he]
  exact hi e hn

theorem loss_preserves_cdoWord {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : LossAdjustedClaimPost s t user amount)
    (hCS : (s.readAddrSlot 205).toNat ≠ s.thisAddress.toNat)
    (hCU : (s.readAddrSlot 205).toNat ≠ (s.readAddrSlot 204).toNat) (n : Nat) :
    t.storageWords (.contractSlot (s.readAddrSlot 205).toNat n) =
      s.storageWords (.contractSlot (s.readAddrSlot 205).toNat n) := by
  obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
  have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by
    simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,lossBurnWords,clearedWords]
  rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
  · simp [hm,lossBurnWords,clearedWords]
  · rw [ht.hoc _ _ (by simpa [ha] using hCS) (by simpa [hu] using hCU),hm]
    simp [lossBurnWords,clearedWords]

/-- Accounting composition for the historical-loss then funded execution.
A defaulted closed pool belongs to the finalized dispatcher instead. -/
theorem loss_funded_preserves_phaseAccounting {ctx : Contracts.ExecutableCallContext}
    {s m t : ContractState} {user : Address} {loss amount : Uint256} (d : Uint256)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hCS : (s.readAddrSlot 205).toNat ≠ s.thisAddress.toNat)
    (hCU : (s.readAddrSlot 205).toNat ≠ (s.readAddrSlot 204).toNat)
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hi : ActivePhaseAccounting s d) (hl : ActiveLossPriceEpochs s)
    (hstamp : InvClaimsStamp.ActiveStampCurrent s)
    (hc : ActiveClosedPool s (s.storageWords (.contractSlot (s.readAddrSlot 205).toNat
      Cdo.IdleCDOEpochVariant.epochEndDate.slot)) d)
    (hclosed : s.storageWords (.contractSlot (s.readAddrSlot 205).toNat
      Cdo.IdleCDOEpochVariant.epochEndDate.slot) = 0 → d = 0)
    (hL : IdleCreditVault._claimLossAdjustedWithdrawRequest ctx user s = .success loss m)
    (hF : IdleCreditVault._claimFundedWithdrawRequest ctx user m = .success amount t) :
    ActivePhaseAccounting t d := by
  have hf := _claimLossAdjustedWithdrawRequest_success hSU hL
  have wi := lossAdjustedClaimPost_wiring hf
  have hSU' : m.thisAddress.toNat ≠ (m.readAddrSlot 204).toNat := by
    simpa [wi.1,wi.2.2 204] using hSU
  have hi' := loss_preserves_phaseAccounting d hf hl hi
  apply funded_preserves_phaseAccounting_of_zero_open d hSU' hi' _ hF
  have he := loss_preserves_cdoWord hf hCS hCU Cdo.IdleCDOEpochVariant.epochEndDate.slot
  by_cases hz : s.storageWords (.contractSlot (s.readAddrSlot 205).toNat
      Cdo.IdleCDOEpochVariant.epochEndDate.slot) = 0
  · rw [loss_preserves_openPrincipal hf hl user]
    exact activeOpen_zero_of_sum_zero (hc hz (hclosed hz)).2 user
  · apply funded_open_zero_current (_claimFundedWithdrawRequest_success hSU' hF)
      (InvClaimsStamp.loss_preserves_current hf hstamp)
    · simpa [wi.1,wi.2.2 205,wi.2.2 204] using href
    · intro hn
      apply hCS
      simpa [wi.1,wi.2.2 205] using (congrArg Core.Address.toNat hn).symm
    · simpa [wi.2.2 205,he] using hz

/-- Complete finalized generated claim dispatch: post-default payment, or
zero post-default receipt followed by defaulted, loss and funded helpers. -/
theorem finalized_claim_preserves_phaseAccounting {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256} (d : Uint256) (hd : d ≠ 0)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hfinal : s.readSlot 225 ≠ 0) (hep : s.readSlot 224 = s.readSlot 216)
    (hi : ActivePhaseAccounting s d) (hl : ActiveLossPriceEpochs s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
    ActivePhaseAccounting t d := by
  simp only [IdleCreditVault.claimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  claims_run
  all_goals
    have ho := _onlyIdleCDO_success (h := by assumption)
    obtain ⟨_,rfl⟩ := ho
  · exact postDefault_preserves_phaseAccounting d
      (_claimPostDefaultWithdrawRequest_success hSU (h := by assumption)) hi
  · have hp := _claimPostDefaultWithdrawRequest_success hSU (h := by assumption)
    have hp0 := postDefaultClaimPost_zero_branch hp (by assumption)
    obtain ⟨rfl,_⟩ := hp0
    have hzero := defaulted_current_zero hSU hep (h := by assumption)
    have hD := _claimDefaultedWithdrawRequest_success hSU (h := by assumption)
    have hiD := defaulted_preserves_phaseAccounting d hd hD hi
    have hlD := defaulted_preserves_lossEpochs hD hl
    have wd := defaultedClaimPost_wiring hD
    have hSUd : _ := hSU
    rw [← wd.1, ← wd.2.2 204] at hSUd
    have hL := _claimLossAdjustedWithdrawRequest_success hSUd (h := by assumption)
    have hiL := loss_preserves_phaseAccounting d hL hlD hiD
    have hzeroL := loss_preserves_openPrincipal hL hlD user
    rw [hzero] at hzeroL
    have wl := lossAdjustedClaimPost_wiring hL
    exact funded_preserves_phaseAccounting_of_zero_open d
      (by simpa [wl.1,wl.2.2 204,wd.1,wd.2.2 204] using hSU)
      hiL hzeroL (h := by assumption)
  · exfalso
    simp_all [IdleCreditVault.defaultRecoveryFinalized]

/-- The unfinalized public generated dispatch is exactly loss then funded. -/
theorem unfinalized_claim_preserves_phaseAccounting {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256} (d : Uint256)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hCS : (s.readAddrSlot 205).toNat ≠ s.thisAddress.toNat)
    (hCU : (s.readAddrSlot 205).toNat ≠ (s.readAddrSlot 204).toNat)
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hfinal : s.readSlot 225 = 0)
    (hi : ActivePhaseAccounting s d) (hl : ActiveLossPriceEpochs s)
    (hstamp : InvClaimsStamp.ActiveStampCurrent s)
    (hc : ActiveClosedPool s (s.storageWords (.contractSlot (s.readAddrSlot 205).toNat
      Cdo.IdleCDOEpochVariant.epochEndDate.slot)) d)
    (hclosed : s.storageWords (.contractSlot (s.readAddrSlot 205).toNat
      Cdo.IdleCDOEpochVariant.epochEndDate.slot) = 0 → d = 0)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
    ActivePhaseAccounting t d := by
  simp only [IdleCreditVault.claimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  claims_run
  all_goals
    have ho := _onlyIdleCDO_success (h := by assumption)
    obtain ⟨_,rfl⟩ := ho
  · exfalso; simp_all [IdleCreditVault.defaultRecoveryFinalized]
  · exfalso; simp_all [IdleCreditVault.defaultRecoveryFinalized]
  · exact loss_funded_preserves_phaseAccounting d hSU hCS hCU href hi hl hstamp hc hclosed
      (hL := by assumption) (hF := by assumption)

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsAccounting
