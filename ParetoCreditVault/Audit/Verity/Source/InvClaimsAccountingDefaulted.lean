import ParetoCreditVault.Audit.Verity.Source.InvClaimsAccounting

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsAccounting
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps APR0Closure
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem addressSum_clear (f g : Address → Nat) (user : Address)
    (hg : ∀ u, g u = if u = user then 0 else f u) :
    (∑ u : Fin (2 ^ 160), g (Core.Address.ofNat u.val)) + f user =
      ∑ u : Fin (2 ^ 160), f (Core.Address.ofNat u.val) := by
  classical
  let idx : Fin (2 ^ 160) := ⟨user.toNat,user.isLt⟩
  have hidx : Core.Address.ofNat idx.val = user := by
    apply Core.Address.toNat_injective
    exact Nat.mod_eq_of_lt user.isLt
  let F := fun u : Fin (2 ^ 160) => f (Core.Address.ofNat u.val)
  have hf : ∀ u : Fin (2 ^ 160), g (Core.Address.ofNat u.val) = Function.update F idx 0 u := by
    intro u
    rw [hg]
    by_cases he : u = idx
    · subst u; simp [hidx]
    · have hn : Core.Address.ofNat u.val ≠ user := by
        intro h
        apply he
        apply Fin.ext
        have hx := congrArg Core.Address.toNat h
        change u.val % (2 ^ 160) = user.toNat at hx
        rw [Nat.mod_eq_of_lt u.isLt] at hx
        exact hx
      simp [hn,Function.update_of_ne he,F]
  simp_rw [hf]
  rw [Finset.sum_update_of_mem (Finset.mem_univ idx)]
  have hs := Finset.sum_sdiff (s₁ := {idx}) (s₂ := Finset.univ) (f := F) (by simp)
  simpa [F,hidx] using hs

theorem defaultedWords_foreign_open {s m : ContractState} {user u : Address}
    (hm : ∀ k, m.storageWords k = defaultedBurnWords s user k) (hu : u ≠ user) :
    activeOpenPrincipal m u = activeOpenPrincipal s u := by
  have hn := natne hu
  unfold activeOpenPrincipal
  simp [ContractState.readMapChain,ContractState.storageMapChain,ContractState.readSlot,
    ContractState.storage,hm,defaultedBurnWords,clearedWords,hn]

theorem defaulted_preserves_phaseAccounting {s t : ContractState}
    {user : Address} {amount : Uint256} (d : Uint256) (hd : d ≠ 0)
    (hf : DefaultedClaimPost s t user amount) (hi : ActivePhaseAccounting s d) :
    ActivePhaseAccounting t d := by
  obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
  apply recoveryPayment_preserves_phaseAccounting d hp
  refine ⟨fun h => False.elim (hd h),?_⟩
  intro _
  have hpre := hi.2 hd
  have he : m.readSlot 216 = s.readSlot 216 := by
    simp [ContractState.readSlot,ContractState.storage,hm,defaultedBurnWords,clearedWords]
  by_cases hb : epochClaimBasis s user (s.storageWords (.slot 224)) = 0
  · have ht : m.readSlot 218 = s.readSlot 218 := by
      simp [ContractState.readSlot,ContractState.storage,hm,defaultedBurnWords,clearedWords,
        hb,defaultedBasis]
    have ho (u : Address) : activeOpenPrincipal m u = activeOpenPrincipal s u := by
      unfold activeOpenPrincipal
      simp [ContractState.readMapChain,ContractState.storageMapChain,ContractState.readSlot,ContractState.storage,hm,
        defaultedBurnWords,clearedWords,hb,defaultedBasis,he]
    simpa only [ht,ho] using hpre
  · by_cases hc : apr0InEpoch s user (s.storageWords (.slot 224))
    · have ho (u : Address) : activeOpenPrincipal m u =
          if u = user then 0 else activeOpenPrincipal s u := by
        by_cases hu : u = user
        · subst u
          unfold activeOpenPrincipal
          simp [ContractState.readMapChain,ContractState.storageMapChain,ContractState.readSlot,ContractState.storage,hm,
            defaultedBurnWords,clearedWords,hb,defaultedBasis,hc,he]
        · rw [defaultedWords_foreign_open hm hu,if_neg hu]
      have hsum := addressSum_clear (activeOpenPrincipal s) (activeOpenPrincipal m) user ho
      have hcur : activeOpenPrincipal s user ≤ (apr0Principal s user).val := by
        unfold activeOpenPrincipal
        split <;> simp [apr0Principal,apr0Word,ContractState.readMapChain,ContractState.storageMapChain]
      by_cases hle : s.storageWords (.slot 218) ≤ apr0Principal s user
      · have ht : m.readSlot 218 = 0 := by
          simp [ContractState.readSlot,ContractState.storage,hm,defaultedBurnWords,clearedWords,
            hb,defaultedBasis,hc,hle]
        rw [ht]; exact Nat.zero_le _
      · have hbound : (apr0Principal s user).val ≤ (s.readSlot 218).val := by
          change ¬ (s.readSlot 218).val ≤ (apr0Principal s user).val at hle
          omega
        have ht : (m.readSlot 218).val = (s.readSlot 218).val - (apr0Principal s user).val := by
          have hw := Core.Uint256.subNoWrap hbound
          simp [ContractState.readSlot,ContractState.storage,hm,defaultedBurnWords,clearedWords,
            hb,defaultedBasis,hc,hle]
          split_ifs <;> simp_all [ContractState.readSlot,ContractState.storage]
        rw [ht]
        omega
    · have ht : m.readSlot 218 = s.readSlot 218 := by
        simp [ContractState.readSlot,ContractState.storage,hm,defaultedBurnWords,clearedWords,
          hb,defaultedBasis,hc]
      have ho (u : Address) : activeOpenPrincipal m u = activeOpenPrincipal s u := by
        by_cases hu : u = user
        · subst u
          unfold activeOpenPrincipal
          simp [ContractState.readMapChain,ContractState.storageMapChain,ContractState.readSlot,ContractState.storage,hm,
            defaultedBurnWords,clearedWords,hb,defaultedBasis,hc,he]
        · exact defaultedWords_foreign_open hm hu
      simpa only [ht,ho] using hpre

theorem generated_defaulted_preserves_phaseAccounting {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256} (d : Uint256) (hd : d ≠ 0)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hi : ActivePhaseAccounting s d)
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user s = .success amount t) :
    ActivePhaseAccounting t d :=
  defaulted_preserves_phaseAccounting d hd (_claimDefaultedWithdrawRequest_success hSU h) hi

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsAccounting
