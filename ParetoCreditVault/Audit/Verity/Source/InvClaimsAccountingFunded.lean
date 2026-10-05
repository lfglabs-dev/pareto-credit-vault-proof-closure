import ParetoCreditVault.Audit.Verity.Source.InvClaimsAccountingDefaulted

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsAccounting
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps APR0Closure InvClaimsStamp
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The generated funded body clears the caller's principal and frames the
other users. A caller with no current principal therefore keeps the sum. -/
theorem funded_preserves_phaseAccounting_of_zero_open {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256} (d : Uint256)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hi : ActivePhaseAccounting s d) (hz : activeOpenPrincipal s user = 0)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = .success amount t) :
    ActivePhaseAccounting t d := by
  have he : t.readSlot 216 = s.readSlot 216 :=
    _claimFundedWithdrawRequest_frame hSU h (.slot 216) (Or.inl rfl) (by simp [FundedKey])
  have ht : t.readSlot 218 = s.readSlot 218 :=
    _claimFundedWithdrawRequest_frame hSU h (.slot 218) (Or.inl rfl) (by simp [FundedKey])
  have ho (u : Address) : activeOpenPrincipal t u = activeOpenPrincipal s u := by
    by_cases hu : u = user
    · subst u
      have hp := funded_caller_principal_zero hSU h
      unfold activeOpenPrincipal at hz ⊢
      rw [hp]
      split <;> simpa only [Core.Uint256.val_zero] using hz.symm
    · have hn := natne hu
      have h0 := _claimFundedWithdrawRequest_frame hSU h (.mapChain 219 [u.toNat] 0)
        (Or.inr rfl) (by simp [FundedKey,hn])
      have h1 := _claimFundedWithdrawRequest_frame hSU h (.mapChain 219 [u.toNat] 1)
        (Or.inr rfl) (by simp [FundedKey,hn])
      unfold activeOpenPrincipal
      dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
      simp only [h0,h1,he]
      rfl
  unfold ActivePhaseAccounting ActiveAPR0Accounting at *
  simpa only [ht,ho] using hi

/-- The faithful open-pool eligibility guard and current marker relation
exclude the only principal that could change the open sum. -/
theorem funded_open_zero_current {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : FundedPost ctx s t user amount) (hi : ActiveStampCurrent s)
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hopen : s.storageWords (.contractSlot (s.readAddrSlot 205).toNat
      Cdo.IdleCDOEpochVariant.epochEndDate.slot) ≠ 0) : activeOpenPrincipal s user = 0 := by
  by_cases hp : s.readMapChain 219 [user.toNat] 0 = 0
  · unfold activeOpenPrincipal; rw [hp]; split <;> rfl
  · have hn := funded_open_principal_not_current hf hi href hne hopen hp
    simp [activeOpenPrincipal,hn]

theorem activeOpen_zero_of_sum_zero {s : ContractState}
    (hz : (∑ u : Fin (2 ^ 160), activeOpenPrincipal s (Core.Address.ofNat u.val)) = 0)
    (user : Address) : activeOpenPrincipal s user = 0 := by
  classical
  let idx : Fin (2 ^ 160) := ⟨user.toNat,user.isLt⟩
  have hidx : Core.Address.ofNat idx.val = user := by
    apply Core.Address.toNat_injective
    exact Nat.mod_eq_of_lt user.isLt
  have hle := Finset.single_le_sum (f := fun u : Fin (2 ^ 160) =>
    activeOpenPrincipal s (Core.Address.ofNat u.val)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ idx)
  rw [hz,hidx] at hle
  omega

/-- Open and non-default closed pool funded claims both preserve accounting.
The finalized default dispatcher supplies zero current principal after its
preceding defaulted helper, so it uses the first theorem directly. -/
theorem funded_nondefault_preserves_phaseAccounting {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256} (d : Uint256) (hd : d = 0)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hi : ActivePhaseAccounting s d) (hstamp : ActiveStampCurrent s)
    (hc : ActiveClosedPool s (s.storageWords (.contractSlot (s.readAddrSlot 205).toNat
      Cdo.IdleCDOEpochVariant.epochEndDate.slot)) d)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = .success amount t) :
    ActivePhaseAccounting t d := by
  apply funded_preserves_phaseAccounting_of_zero_open d hSU hi _ h
  by_cases he : s.storageWords (.contractSlot (s.readAddrSlot 205).toNat
      Cdo.IdleCDOEpochVariant.epochEndDate.slot) = 0
  · exact activeOpen_zero_of_sum_zero (hc he hd).2 user
  · exact funded_open_zero_current (_claimFundedWithdrawRequest_success hSU h)
      hstamp href hne he

theorem funded_open_preserves_phaseAccounting {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256} (d : Uint256)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hopen : s.storageWords (.contractSlot (s.readAddrSlot 205).toNat
      Cdo.IdleCDOEpochVariant.epochEndDate.slot) ≠ 0)
    (hi : ActivePhaseAccounting s d) (hstamp : ActiveStampCurrent s)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = .success amount t) :
    ActivePhaseAccounting t d :=
  funded_preserves_phaseAccounting_of_zero_open d hSU hi
    (funded_open_zero_current (_claimFundedWithdrawRequest_success hSU h) hstamp href hne hopen) h

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsAccounting
