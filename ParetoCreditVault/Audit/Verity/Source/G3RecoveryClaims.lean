import ParetoCreditVault.Audit.Verity.Source.G3Recovery

namespace ParetoCreditVault.Audit.Verity.Source.G3RecoveryClaims
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps ClaimCore Invariant InvInterface G3Recovery
open ParetoCreditVault.Audit.Common.Exec
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The multiplication is checked by the generated claim, so a successful
claim never needs an additional no-overflow assumption. -/
theorem normal_product_bound {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256}
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user s = .success amount t) :
    (defaultedBasis s user).val * (s.readSlot 223).val ≤ Core.MAX_UINT256 := by
  simp only [IdleCreditVault._claimDefaultedWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  claims_run
  all_goals have hc := _clearWithdrawClaimForEpoch_success (h := by assumption)
  · have hz : defaultedBasis s user = 0 := by
      simpa [hc.1,defaultedBasis,IdleCreditVault.defaultRecoveryEpoch] using (by assumption : _)
    simp [hz]
  · have hb := strategyBurn_success (h := by assumption)
    have hm := (safeMulU_some (by assumption)).2
    simpa [hc.1,hc.2.2.1,hc.2.2.2.1,hb.2.2.1,hb.2.2.2.1,
      defaultedBasis,clearedWords,ContractState.readSlot,ContractState.storage,
      ContractState.writeSlot,ContractState.withStorageWords,
      IdleCreditVault.pendingWithdraws,IdleCreditVault.defaultRecoveryEpoch,
      IdleCreditVault.defaultRecoveryPrice] using hm

/-- Actual paid amount plus its exact rounding residue. -/
theorem normal_payout {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user s = .success amount t) :
    amount.val = (defaultedBasis s user).val * (s.readSlot 223).val / 1000000000000000000 ∧
    amount.val * 1000000000000000000 +
      ((defaultedBasis s user).val * (s.readSlot 223).val % 1000000000000000000) =
      (defaultedBasis s user).val * (s.readSlot 223).val := by
  have ha := (_claimDefaultedWithdrawRequest_success hSU h).1
  have hb := normal_product_bound h
  have hn : (defaultedBasis s user).val * (s.readSlot 223).val < Core.Uint256.modulus := by
    rw [← Core.Uint256.max_uint256_succ_eq_modulus]; omega
  have hv : amount.val = (defaultedBasis s user).val * (s.readSlot 223).val / 1000000000000000000 := by
    rw [ha]
    unfold defaultedAmount
    split_ifs with hz
    · simp [hz]
    · rw [div_val _ _ (by decide),Core.Uint256.mul_eq_of_lt hn]
      rfl
  refine ⟨hv,?_⟩
  rw [hv,Nat.mul_comm (_ / _) _]
  exact Nat.div_add_mod _ _

/-- InvFacts is imposed on the transaction boundary whose real strategy
world executes the original generated default-claim helper. -/
theorem normal_under_facts {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} (hi : InvFacts s)
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user (strategyView s) = .success amount t) :
    amount.val = (defaultedBasis (strategyView s) user).val *
      ((strategyView s).readSlot 223).val / 1000000000000000000 ∧
    amount.val * 1000000000000000000 +
      ((defaultedBasis (strategyView s) user).val * ((strategyView s).readSlot 223).val % 1000000000000000000) =
      (defaultedBasis (strategyView s) user).val * ((strategyView s).readSlot 223).val :=
  normal_payout (strategy_wiring hi).2.2.2 h



/-- Checked multiplication on both generated instant pending-remainder branches. -/
theorem instant_product_bound {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {user : Address} {basis : Uint256}
    (h : IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user s = .success basis t) :
    (defaultInstantBasis s user).val * (s.readSlot 223).val ≤ Core.MAX_UINT256 := by
  simp only [IdleCreditVault._claimDefaultedInstantWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  claims_run
  all_goals try (solve | simp_all [defaultInstantBasis,IdleCreditVault.defaultRecoveryEpoch,
    IdleCreditVault.instantWithdrawsRequestsByEpoch,ContractState.readMapChain,ContractState.storageMapChain])
  all_goals
    have hb := strategyBurn_success (h := by assumption)
    have hm := (safeMulU_some (by assumption)).2
    simpa [hb.2.2.1,hb.2.2.2.1,defaultInstantBasis,ContractState.readSlot,ContractState.storage,
      ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapChain,ContractState.writeMapUint,
      ContractState.withStorageWords,mapState,IdleCreditVault.defaultRecoveryEpoch,
      IdleCreditVault.defaultRecoveryPrice,IdleCreditVault.instantWithdrawsRequestsByEpoch,
      IdleCreditVault.instantWithdrawsRequests,IdleCreditVault.pendingInstantWithdraws,
      IdleCreditVault.instantWithdrawClaimsByEpoch] using hm

/-- The instant helper returns cleared basis, not paid cash. The cash payout
is tied here to the actual generated reserve decrement, with exact residue. -/
theorem instant_payout {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {user : Address} {basis : Uint256}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user s = .success basis t) :
    (defaultInstantPayout s user).val =
      (defaultInstantBasis s user).val * (s.readSlot 223).val / 1000000000000000000 ∧
    (defaultInstantPayout s user).val * 1000000000000000000 +
      ((defaultInstantBasis s user).val * (s.readSlot 223).val % 1000000000000000000) =
      (defaultInstantBasis s user).val * (s.readSlot 223).val ∧
    t.readSlot 222 = s.readSlot 222 - defaultInstantPayout s user := by
  have hb := instant_product_bound h
  have hn : (defaultInstantBasis s user).val * (s.readSlot 223).val < Core.Uint256.modulus := by
    rw [← Core.Uint256.max_uint256_succ_eq_modulus]; omega
  have hv : (defaultInstantPayout s user).val =
      (defaultInstantBasis s user).val * (s.readSlot 223).val / 1000000000000000000 := by
    unfold defaultInstantPayout
    split_ifs with hz
    · simp [hz]
    · rw [div_val _ _ (by decide),Core.Uint256.mul_eq_of_lt hn]; rfl
  refine ⟨hv,?_,_claimDefaultedInstantWithdrawRequest_reserve hSU h⟩
  rw [hv,Nat.mul_comm (_ / _) _]
  exact Nat.div_add_mod _ _

theorem instant_under_facts {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {user : Address} {basis : Uint256} (hi : InvFacts s)
    (h : IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user (strategyView s) = .success basis t) :
    (defaultInstantPayout (strategyView s) user).val =
      (defaultInstantBasis (strategyView s) user).val * ((strategyView s).readSlot 223).val / 1000000000000000000 ∧
    (defaultInstantPayout (strategyView s) user).val * 1000000000000000000 +
      ((defaultInstantBasis (strategyView s) user).val * ((strategyView s).readSlot 223).val % 1000000000000000000) =
      (defaultInstantBasis (strategyView s) user).val * ((strategyView s).readSlot 223).val ∧
    t.readSlot 222 = (strategyView s).readSlot 222 - defaultInstantPayout (strategyView s) user :=
  instant_payout (strategy_wiring hi).2.2.2 h



/-- Public dispatch reaches the checked default multiplication when finalized
and the holder has no post-default 1:1 receipt. Other funded receipts may also
be paid by this call; the recovery component is identified by reserve debit. -/
theorem public_normal_product_bound {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hfinal : s.readSlot 225 ≠ 0) (hpost : s.readMap 227 user = 0)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
    (defaultedBasis s user).val * (s.readSlot 223).val ≤ Core.MAX_UINT256 := by
  simp only [IdleCreditVault.claimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  peel auth a ha
  obtain ⟨hcaller,rfl⟩ := _onlyIdleCDO_success ha
  peel finalized a hflag
  obtain ⟨rfl,rfl⟩ := getStorage_inv hflag
  have hh := contractIte_success h
  clear h
  obtain ⟨hg,h⟩ | ⟨hg,h⟩ := hh
  · peel post b hp
    have hz := (_claimPostDefaultWithdrawRequest_success hSU hp).1
    have hpzero : b = s := by
      have hpPost := _claimPostDefaultWithdrawRequest_success hSU hp
      have ha : post = 0 := hz.trans hpost
      rw [ha] at hpPost
      exact postDefaultClaimPost_zero hpPost
    subst b
    have ha : post = 0 := hz.trans hpost
    subst post
    have hh := contractIte_success h
    clear h
    obtain ⟨hn,h⟩ | ⟨hn,h⟩ := hh
    · simp at hn
    · peel paid d hpaid
      exact normal_product_bound hpaid
  · exact False.elim (hfinal (by simpa [IdleCreditVault.defaultRecoveryFinalized] using hg))



/-- Public normal recovery debit uses the original receipt and recorded price.
The return may additionally include old funded claims; those are not relabeled
as multiplier recovery. -/
theorem public_normal_payout {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hfinal : s.readSlot 225 ≠ 0) (hpost : s.readMap 227 user = 0)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
    (withdrawRecoveryPayout s user).val =
      (defaultedBasis s user).val * (s.readSlot 223).val / 1000000000000000000 ∧
    (withdrawRecoveryPayout s user).val * 1000000000000000000 +
      ((defaultedBasis s user).val * (s.readSlot 223).val % 1000000000000000000) =
      (defaultedBasis s user).val * (s.readSlot 223).val ∧
    t.readSlot 222 = s.readSlot 222 - withdrawRecoveryPayout s user := by
  have hb := public_normal_product_bound hSU hfinal hpost h
  have hn : (defaultedBasis s user).val * (s.readSlot 223).val < Core.Uint256.modulus := by
    rw [← Core.Uint256.max_uint256_succ_eq_modulus]; omega
  have hv : (withdrawRecoveryPayout s user).val =
      (defaultedBasis s user).val * (s.readSlot 223).val / 1000000000000000000 := by
    simp only [withdrawRecoveryPayout,if_neg hfinal,if_pos hpost]
    unfold defaultedAmount
    split_ifs with hz
    · simp [hz]
    · rw [div_val _ _ (by decide),Core.Uint256.mul_eq_of_lt hn]; rfl
  refine ⟨hv,?_,claimWithdrawRequest_reserve_value hSU h⟩
  rw [hv,Nat.mul_comm (_ / _) _]
  exact Nat.div_add_mod _ _



theorem public_instant_product_bound {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {user : Address} {v : Unit}
    (hfinal : s.readSlot 225 ≠ 0) (hinstant : s.readSlot 1225001 ≠ 0)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success v t) :
    (defaultInstantBasis s user).val * (s.readSlot 223).val ≤ Core.MAX_UINT256 := by
  simp only [IdleCreditVault.claimInstantWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  peel auth a ha
  obtain ⟨hcaller,rfl⟩ := _onlyIdleCDO_success ha
  peel finalized a hflag
  obtain ⟨rfl,rfl⟩ := getStorage_inv hflag
  peel instant a hinstantflag
  obtain ⟨rfl,rfl⟩ := getStorage_inv hinstantflag
  have hh := contractIte_success h
  clear h
  obtain ⟨hg,h⟩ | ⟨hg,h⟩ := hh
  · peel basis d hb
    exact instant_product_bound hb
  · simp [IdleCreditVault.defaultRecoveryFinalized,IdleCreditVault.defaultInstantWithdrawsFinalized,
      hfinal,hinstant] at hg

/-- Public instant payout is the actual reserve debit, rather than the
helper's returned cleared basis. Exact rounding is against the shared price. -/
theorem public_instant_payout {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {user : Address} {v : Unit}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hfinal : s.readSlot 225 ≠ 0) (hinstant : s.readSlot 1225001 ≠ 0)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success v t) :
    (instantRecoveryPayout s user).val =
      (defaultInstantBasis s user).val * (s.readSlot 223).val / 1000000000000000000 ∧
    (instantRecoveryPayout s user).val * 1000000000000000000 +
      ((defaultInstantBasis s user).val * (s.readSlot 223).val % 1000000000000000000) =
      (defaultInstantBasis s user).val * (s.readSlot 223).val ∧
    t.readSlot 222 = s.readSlot 222 - instantRecoveryPayout s user := by
  have hb := public_instant_product_bound hfinal hinstant h
  have hn : (defaultInstantBasis s user).val * (s.readSlot 223).val < Core.Uint256.modulus := by
    rw [← Core.Uint256.max_uint256_succ_eq_modulus]; omega
  have hv : (instantRecoveryPayout s user).val =
      (defaultInstantBasis s user).val * (s.readSlot 223).val / 1000000000000000000 := by
    simp only [instantRecoveryPayout,if_pos (And.intro hfinal hinstant)]
    unfold defaultInstantPayout
    split_ifs with hz
    · simp [hz]
    · rw [div_val _ _ (by decide),Core.Uint256.mul_eq_of_lt hn]; rfl
  refine ⟨hv,?_,claimInstantWithdrawRequest_reserve hSU h⟩
  rw [hv,Nat.mul_comm (_ / _) _]
  exact Nat.div_add_mod _ _

/-- Public generated normal default claim, with boundary InvFacts and exact
source selectors for finalized/current receipts rather than post-default 1:1 receipts. -/
theorem public_normal_under_facts {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} (hi : InvFacts s)
    (hfinal : (strategyView s).readSlot 225 ≠ 0) (hpost : (strategyView s).readMap 227 user = 0)
    (h : IdleCreditVault.claimWithdrawRequest ctx user (strategyView s) = .success amount t) :
    (withdrawRecoveryPayout (strategyView s) user).val =
      (defaultedBasis (strategyView s) user).val * ((strategyView s).readSlot 223).val / 1000000000000000000 ∧
    (withdrawRecoveryPayout (strategyView s) user).val * 1000000000000000000 +
      ((defaultedBasis (strategyView s) user).val * ((strategyView s).readSlot 223).val % 1000000000000000000) =
      (defaultedBasis (strategyView s) user).val * ((strategyView s).readSlot 223).val ∧
    t.readSlot 222 = (strategyView s).readSlot 222 - withdrawRecoveryPayout (strategyView s) user :=
  public_normal_payout (strategy_wiring hi).2.2.2 hfinal hpost h

theorem public_instant_under_facts {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {user : Address} {v : Unit} (hi : InvFacts s)
    (hfinal : (strategyView s).readSlot 225 ≠ 0) (hinstant : (strategyView s).readSlot 1225001 ≠ 0)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user (strategyView s) = .success v t) :
    (instantRecoveryPayout (strategyView s) user).val =
      (defaultInstantBasis (strategyView s) user).val * ((strategyView s).readSlot 223).val / 1000000000000000000 ∧
    (instantRecoveryPayout (strategyView s) user).val * 1000000000000000000 +
      ((defaultInstantBasis (strategyView s) user).val * ((strategyView s).readSlot 223).val % 1000000000000000000) =
      (defaultInstantBasis (strategyView s) user).val * ((strategyView s).readSlot 223).val ∧
    t.readSlot 222 = (strategyView s).readSlot 222 - instantRecoveryPayout (strategyView s) user :=
  public_instant_payout (strategy_wiring hi).2.2.2 hfinal hinstant h

end ParetoCreditVault.Audit.Verity.Source.G3RecoveryClaims
