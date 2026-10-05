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
  | with_reducible (obtain ⟨hv, rfl⟩ := subU_success.mp $hs; have checkedSubNat := checkedSub_bound hv; obtain rfl := checkedSub_value hv; try clear $hs)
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

/-- Successful per-epoch calculation returns a burn without word wrap. -/
theorem epochBurn_nat {s t : ContractState} {user : Address}
    {epoch basis burn : Uint256}
    (h : IdleCreditVault._withdrawClaimAmountsForEpoch user epoch s = .success (basis,burn) t) :
    burn.val = (epochReq s user epoch).val +
      (if apr0InEpoch s user epoch then (apr0Principal s user).val else 0) := by
  simp only [IdleCreditVault._withdrawClaimAmountsForEpoch,IdleCreditVault.structMember,
    bind_assoc_c,pure_bind_c] at h
  basis_run
  all_goals try (obtain ⟨⟨rfl,rfl⟩,rfl⟩ := pure_success.mp h)
  all_goals
    rename_i hpv
    simp only [Prod.mk.injEq] at hpv
    have hBurn := congrArg Core.Uint256.val hpv.2
    simp only [epochReq,apr0InEpoch,apr0Principal,apr0Epoch,apr0Word,
      ContractState.readMapChain,ContractState.storageMapChain] at *
    simp_all [IdleCreditVault.withdrawsRequestsByEpoch]
    all_goals omega

/-- Clearing a nonzero claim can subtract only a covered normal receipt. -/
theorem clear_normal_bound {s t : ContractState} {user : Address}
    {epoch basis burn : Uint256} {clear : Bool}
    (hb : epochClaimBasis s user epoch ≠ 0)
    (h : IdleCreditVault._clearWithdrawClaimForEpoch user epoch clear s = .success (basis,burn) t) :
    (epochReq s user epoch).val ≤ (s.readMap 209 user).val := by
  unfold IdleCreditVault._clearWithdrawClaimForEpoch at h
  peel pair q hv
  obtain ⟨b,r⟩ := pair
  obtain ⟨rfl,rfl,rfl⟩ := _withdrawClaimAmountsForEpoch_success hv
  simp only [bind_assoc_c,pure_bind_c] at h
  split at h
  · rename_i hz
    exact False.elim (hb (by simpa using hz))
  · peel normal q hnread
    vprim! hnread
    split at h
    · peel w qwrite hw
      vprim! hw
      peel aggregate qagg ha
      obtain ⟨rfl,rfl⟩ := getMapping_inv ha
      peel rest qrest hsub
      have hbound := checkedSub_bound (subU_success.mp hsub).1
      simpa [epochReq,IdleCreditVault.withdrawsRequestsByEpoch,IdleCreditVault.withdrawsRequests,
        ContractState.readMap,ContractState.storageMap,
        ContractState.readMapChain,ContractState.storageMapChain,
        ContractState.writeMapChain,ContractState.withStorageWords] using hbound
    · rename_i hz
      have hn : epochReq q user epoch = 0 := by
        simpa [epochReq,IdleCreditVault.withdrawsRequestsByEpoch,ContractState.readMapChain,ContractState.storageMapChain] using hz
      simp [hn]

theorem clear_epochBurn_nat {s t : ContractState} {user : Address}
    {epoch basis burn : Uint256} {clear : Bool}
    (h : IdleCreditVault._clearWithdrawClaimForEpoch user epoch clear s = .success (basis,burn) t) :
    burn.val = (epochReq s user epoch).val +
      (if apr0InEpoch s user epoch then (apr0Principal s user).val else 0) := by
  have hr := _clearWithdrawClaimForEpoch_success h
  unfold IdleCreditVault._clearWithdrawClaimForEpoch at h
  peel pair q hv
  obtain ⟨b,r⟩ := pair
  have hret := _withdrawClaimAmountsForEpoch_success hv
  have hn := epochBurn_nat hv
  rw [hr.2.1,← hret.2.1]
  exact hn

/-- Actual defaulted execution supplies both bounds needed for receipt
clearing and the natural burn identity. -/
theorem defaulted_receipt_bounds {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hb : defaultedBasis s user ≠ 0)
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user s = .success amount t) :
    (epochReq s user (s.readSlot 224)).val ≤ (s.readMap 209 user).val ∧
    (defaultedBurn s user).val = (epochReq s user (s.readSlot 224)).val +
      (if apr0InEpoch s user (s.readSlot 224) then (apr0Principal s user).val else 0) ∧
    (defaultedBurn s user).val ≤ (s.readMap 101 user).val := by
  unfold IdleCreditVault._claimDefaultedWithdrawRequest at h
  peel epoch q he
  obtain ⟨rfl,rfl⟩ := getStorage_inv he
  peel pair qclear hc
  obtain ⟨basis,burn⟩ := pair
  have hr := _clearWithdrawClaimForEpoch_success hc
  have hnormal := clear_normal_bound hb hc
  have hnat := clear_epochBurn_nat hc
  refine ⟨hnormal,?_,?_⟩
  · rw [hr.2.1] at hnat
    change (epochBurn q user (q.readSlot 224)).val = _
    exact hnat
  · simp only [bind_assoc_c,pure_bind_c] at h
    split at h
    · rename_i hz
      exact False.elim (hb (by simpa [hr.1,defaultedBasis,IdleCreditVault.defaultRecoveryEpoch,ContractState.readSlot,ContractState.storage] using hz))
    · peel pending qread hp
      obtain ⟨rfl,rfl⟩ := getStorage_inv hp
      peel rem qsub hs
      obtain ⟨hv,rfl⟩ := subU_success.mp hs
      peel w qwrite hw
      obtain ⟨rfl,rfl⟩ := setStorage_inv hw
      peel b qburn hburn
      have hb' := (strategyBurn_success hburn).2.1
      have hframe := hr.2.2.1 (.map 101 user)
      simp only [ContractState.readMap,ContractState.storageMap,ContractState.writeSlot,
        ContractState.withStorageWords] at hb'
      rw [hframe] at hb'
      simpa [clearedWords,hr.2.1,defaultedBurn,IdleCreditVault.defaultRecoveryEpoch,ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap] using hb'

/-- The loss helper supplies checked normal clearing and a non-wrapping burn. -/
theorem loss_receipt_bounds {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hp : lossPrice s user ≠ 0) (hb : lossBasis s user ≠ 0)
    (h : IdleCreditVault._claimLossAdjustedWithdrawRequest ctx user s = .success amount t) :
    (epochReq s user (lossEpoch s user)).val ≤ (s.readMap 209 user).val ∧
    (lossBurn s user).val = (epochReq s user (lossEpoch s user)).val +
      (if apr0InEpoch s user (lossEpoch s user) then (apr0Principal s user).val else 0) ∧
    (lossBurn s user).val ≤ (s.readMap 101 user).val := by
  unfold IdleCreditVault._claimLossAdjustedWithdrawRequest at h
  peel epoch q he
  obtain ⟨rfl,rfl⟩ := getMapping_inv he
  peel price q hpread
  vprim! hpread
  simp only [bind_assoc_c,pure_bind_c] at h
  split at h
  · rename_i hz
    exact False.elim (hp (by simpa [lossPrice,lossEpoch,IdleCreditVault.lastWithdrawRequest,
      IdleCreditVault.lossRecoveryPriceByEpoch,ContractState.readMapUint,ContractState.storageMapUint,
      ContractState.readMap,ContractState.storageMap] using hz))
  · peel pair qclear hc
    obtain ⟨basis,burn⟩ := pair
    have hr := _clearWithdrawClaimForEpoch_success hc
    have hnormal := clear_normal_bound hb hc
    have hnat := clear_epochBurn_nat hc
    refine ⟨hnormal,?_,?_⟩
    · rw [hr.2.1] at hnat
      change (epochBurn _ user _).val = _
      exact hnat
    · simp only [bind_assoc_c,pure_bind_c] at h
      split at h
      · rename_i hz
        exact False.elim (hb (by simpa [hr.1,lossBasis,lossEpoch,IdleCreditVault.lastWithdrawRequest,
          ContractState.readMap,ContractState.storageMap] using hz))
      · peel b qburn hburn
        have hb' := (strategyBurn_success hburn).2.1
        have hframe := hr.2.2.1 (.map 101 user)
        change burn.val ≤ (qclear.storageWords (.map 101 user)).val at hb'
        rw [hframe] at hb'
        simpa [clearedWords,hr.2.1,lossBurn,lossEpoch,IdleCreditVault.lastWithdrawRequest,
          ContractState.readMap,ContractState.storageMap] using hb'

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsAccounting
