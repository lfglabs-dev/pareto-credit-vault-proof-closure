import ParetoCreditVault.Audit.Verity.Source.InvClaimsAccountingFunded

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsAccounting
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps APR0Closure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

set_option hygiene false in
macro "basis_prim " hs:ident : tactic => `(tactic| first
  | with_reducible (obtain ⟨hv, rfl⟩ := addU_success.mp $hs; have checkedNat := (safeAddU_some hv).1; obtain rfl := checkedAdd_value hv; try clear $hs)
  | claims_prim $hs)
set_option hygiene false in
macro "basis_run" : tactic => `(tactic| repeat' (first
  | with_reducible (exact absurd h revertCustomError_not_success)
  | with_reducible (exact absurd hs revertCustomError_not_success)
  | (exfalso; contradiction)
  | (split at hs; try basis_prim hs)
  | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h; try basis_prim hs)
  | (split at h)
  | basis_prim h))

/-- The actual helper's checked additions prevent a live APR0 principal from
being hidden in a zero wrapped claim basis. -/
theorem epochBasis_principal_bound {s t : ContractState} {user : Address}
    {epoch basis burn : Uint256} (hp : apr0InEpoch s user epoch)
    (h : IdleCreditVault._withdrawClaimAmountsForEpoch user epoch s = .success (basis,burn) t) :
    (apr0Principal s user).val ≤ basis.val := by
  simp only [IdleCreditVault._withdrawClaimAmountsForEpoch,IdleCreditVault.structMember,
    bind_assoc_c,pure_bind_c] at h
  basis_run
  all_goals try (obtain ⟨⟨rfl,rfl⟩,rfl⟩ := pure_success.mp h)
  all_goals simp only [apr0InEpoch,apr0Principal,apr0Epoch,apr0Word,
    ContractState.readMapChain,ContractState.storageMapChain] at hp
  all_goals try (simp_all [IdleCreditVault.withdrawsRequestsByEpoch])
  all_goals
    rename_i hpv
    try (have hBasis := congrArg Core.Uint256.val hpv.1)
    try (have hBurn := congrArg Core.Uint256.val hpv.2)
    try rw [Core.Uint256.add_comm,hpv.2] at hBasis
    simp only [apr0Principal,apr0Word,ContractState.readMapChain,ContractState.storageMapChain] at *
    try (solve | simp_all)
    all_goals omega

theorem clearBasis_principal_bound {s t : ContractState} {user : Address}
    {epoch basis burn : Uint256} {clear : Bool} (hp : apr0InEpoch s user epoch)
    (h : IdleCreditVault._clearWithdrawClaimForEpoch user epoch clear s = .success (basis,burn) t) :
    (apr0Principal s user).val ≤ basis.val := by
  have hr := _clearWithdrawClaimForEpoch_success h
  unfold IdleCreditVault._clearWithdrawClaimForEpoch at h
  peel pair q hv
  obtain ⟨b,r⟩ := pair
  have hret := _withdrawClaimAmountsForEpoch_success hv
  have hb := epochBasis_principal_bound hp hv
  rw [hr.1,← hret.1]
  exact hb

theorem defaultedBasis_principal_bound {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hp : apr0InEpoch s user (s.readSlot 224))
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user s = .success amount t) :
    (apr0Principal s user).val ≤ (defaultedBasis s user).val := by
  unfold IdleCreditVault._claimDefaultedWithdrawRequest at h
  peel epoch q he
  obtain ⟨rfl,rfl⟩ := getStorage_inv he
  peel pair qclear hc
  obtain ⟨basis,burn⟩ := pair
  have hr := _clearWithdrawClaimForEpoch_success hc
  have hb := clearBasis_principal_bound hp hc
  simpa only [hr.1,defaultedBasis,IdleCreditVault.defaultRecoveryEpoch] using hb

theorem defaulted_current_zero {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hepoch : s.readSlot 224 = s.readSlot 216)
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user s = .success amount t) :
    activeOpenPrincipal t user = 0 := by
  have he : t.readSlot 216 = s.readSlot 216 :=
    _claimDefaultedWithdrawRequest_frame hSU h (.slot 216) (Or.inl rfl) (by simp [DefaultedKey])
  have hp := _claimDefaultedWithdrawRequest_local hSU h (.mapChain 219 [user.toNat] 0) (Or.inr rfl)
  have hs := _claimDefaultedWithdrawRequest_local hSU h (.mapChain 219 [user.toNat] 1) (Or.inr rfl)
  by_cases hz : apr0Principal s user = 0
  · unfold activeOpenPrincipal
    simp only [ContractState.readMapChain,ContractState.storageMapChain,hp,hs,he]
    simp [defaultedBurnWords,clearedWords,apr0InEpoch,hz,apr0Principal,apr0Word]
  · by_cases hc : apr0Epoch s user = s.readSlot 224
    · have hb := defaultedBasis_principal_bound ⟨hz,hc⟩ h
      have hn : defaultedBasis s user ≠ 0 := by
        intro hzero
        rw [hzero] at hb
        simp only [Core.Uint256.val_zero] at hb
        have hval : (apr0Principal s user).val = 0 := by omega
        exact hz (Core.Uint256.ext hval)
      unfold activeOpenPrincipal
      simp only [ContractState.readMapChain,ContractState.storageMapChain,hp,hs,he]
      simp [defaultedBurnWords,clearedWords,defaultedBasis,
        show epochClaimBasis s user (s.readSlot 224) ≠ 0 from hn,
        show apr0InEpoch s user (s.readSlot 224) from ⟨hz,hc⟩]
    · have hn : apr0Epoch s user ≠ s.readSlot 216 := by simpa only [hepoch] using hc
      unfold activeOpenPrincipal
      simp only [ContractState.readMapChain,ContractState.storageMapChain,hp,hs,he]
      simp [defaultedBurnWords,clearedWords,apr0InEpoch,hc,hn,apr0Epoch,apr0Word]

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsAccounting
