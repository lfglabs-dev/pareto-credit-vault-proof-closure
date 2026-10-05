import ParetoCreditVault.Audit.Verity.Source.InvClaimsStamp

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Transport only the observations used by the current-stamp clause. -/
theorem activeStampCurrent_of_frame {s t : ContractState} (hi : ActiveStampCurrent s)
    (he : t.readSlot 216 = s.readSlot 216)
    (hp : ∀ u : Address, t.readMapChain 219 [u.toNat] 0 = s.readMapChain 219 [u.toNat] 0)
    (hs : ∀ u : Address, t.readMapChain 219 [u.toNat] 1 = s.readMapChain 219 [u.toNat] 1)
    (hl : ∀ u : Address, t.readMap 215 u = s.readMap 215 u) : ActiveStampCurrent t := by
  intro u hn hc
  rw [hp u] at hn
  rw [hs u,he] at hc
  rw [hl u,he]
  exact hi u hn hc

/-- Per-epoch clearing cannot leave a live current principal with a reset
marker: if it resets the current marker, it also clears that principal. -/
theorem clearedWords_current (s : ContractState) (user u : Address)
    (epoch : Uint256) (clear : Bool) (hi : ActiveStampCurrent s)
    (hp : clearedWords s user epoch clear (.mapChain 219 [u.toNat] 0) ≠ 0)
    (hs : clearedWords s user epoch clear (.mapChain 219 [u.toNat] 1) = s.readSlot 216) :
    clearedWords s user epoch clear (.map 215 u) = s.readSlot 216 := by
  by_cases hu : u = user
  · subst u
    by_cases hb : epochClaimBasis s user epoch = 0
    · have hp0 : s.readMapChain 219 [user.toNat] 0 ≠ 0 := by
        simpa [clearedWords,hb,ContractState.readMapChain,ContractState.storageMapChain] using hp
      have hs0 : s.readMapChain 219 [user.toNat] 1 = s.readSlot 216 := by
        simpa [clearedWords,hb,ContractState.readMapChain,ContractState.storageMapChain] using hs
      simpa [clearedWords,hb,ContractState.readMap,ContractState.storageMap] using hi user hp0 hs0
    · by_cases ha : apr0InEpoch s user epoch
      · simp [clearedWords,hb,ha] at hp
      · have hp0 : s.readMapChain 219 [user.toNat] 0 ≠ 0 := by
          simpa [clearedWords,hb,ha,ContractState.readMapChain,ContractState.storageMapChain] using hp
        have hs0 : s.readMapChain 219 [user.toNat] 1 = s.readSlot 216 := by
          simpa [clearedWords,hb,ha,ContractState.readMapChain,ContractState.storageMapChain] using hs
        have hl := hi user hp0 hs0
        have hn : s.readMap 215 user ≠ epoch := by
          intro he
          apply ha
          exact ⟨hp0,hs0.trans (hl.symm.trans he)⟩
        simp only [clearedWords, if_neg hb]
        simp only [StorageKey.map.injEq, StorageKey.mapChain.injEq, reduceCtorEq,
          Bool.false_eq_true, false_and, and_false, if_false, if_true]
        change (if s.readMap 215 user = epoch then 0 else s.readMap 215 user) = s.readSlot 216
        rw [if_neg hn]
        exact hl
  · have hn := natne hu
    have hp0 : s.readMapChain 219 [u.toNat] 0 ≠ 0 := by
      simpa [clearedWords,hn,ContractState.readMapChain,ContractState.storageMapChain] using hp
    have hs0 : s.readMapChain 219 [u.toNat] 1 = s.readSlot 216 := by
      simpa [clearedWords,hn,ContractState.readMapChain,ContractState.storageMapChain] using hs
    simpa [clearedWords,hu,ContractState.readMap,ContractState.storageMap] using hi u hp0 hs0

theorem defaultedWords_current (s : ContractState) (user u : Address)
    (hi : ActiveStampCurrent s)
    (hp : defaultedBurnWords s user (.mapChain 219 [u.toNat] 0) ≠ 0)
    (hs : defaultedBurnWords s user (.mapChain 219 [u.toNat] 1) = s.readSlot 216) :
    defaultedBurnWords s user (.map 215 u) = s.readSlot 216 := by
  have hp0 : clearedWords s user (s.readSlot 224) true (.mapChain 219 [u.toNat] 0) ≠ 0 := by
    simpa [defaultedBurnWords] using hp
  have hs0 : clearedWords s user (s.readSlot 224) true (.mapChain 219 [u.toNat] 1) = s.readSlot 216 := by
    simpa [defaultedBurnWords] using hs
  simpa [defaultedBurnWords] using clearedWords_current s user u (s.readSlot 224) true hi hp0 hs0

theorem lossWords_current (s : ContractState) (user u : Address)
    (hi : ActiveStampCurrent s)
    (hp : lossBurnWords s user (.mapChain 219 [u.toNat] 0) ≠ 0)
    (hs : lossBurnWords s user (.mapChain 219 [u.toNat] 1) = s.readSlot 216) :
    lossBurnWords s user (.map 215 u) = s.readSlot 216 := by
  by_cases hz : lossPrice s user = 0
  · have hp0 : s.readMapChain 219 [u.toNat] 0 ≠ 0 := by
      simpa [lossBurnWords,hz,ContractState.readMapChain,ContractState.storageMapChain] using hp
    have hs0 : s.readMapChain 219 [u.toNat] 1 = s.readSlot 216 := by
      simpa [lossBurnWords,hz,ContractState.readMapChain,ContractState.storageMapChain] using hs
    simpa [lossBurnWords,hz,ContractState.readMap,ContractState.storageMap] using hi u hp0 hs0
  · have hp0 : clearedWords s user (lossEpoch s user) false (.mapChain 219 [u.toNat] 0) ≠ 0 := by
      simpa [lossBurnWords,hz] using hp
    have hs0 : clearedWords s user (lossEpoch s user) false (.mapChain 219 [u.toNat] 1) = s.readSlot 216 := by
      simpa [lossBurnWords,hz] using hs
    simpa [lossBurnWords,hz] using clearedWords_current s user u (lossEpoch s user) false hi hp0 hs0

/-- Actual underlying transfers frame every APR0 observation. -/
theorem fundedPayment_preserves_current {s t : ContractState} {user : Address} {amount : Uint256}
    (hp : FundedPayment s t user amount) (hi : ActiveStampCurrent s) : ActiveStampCurrent t := by
  rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
  · exact hi
  · apply activeStampCurrent_of_frame hi (ht.hslot 216)
    · intro u; exact ht.hplain (.mapChain 219 [u.toNat] 0) rfl
    · intro u; exact ht.hplain (.mapChain 219 [u.toNat] 1) rfl
    · intro u; exact ht.hplain (.map 215 u) rfl

theorem recoveryPayment_preserves_current {s t : ContractState} {user : Address} {amount : Uint256}
    (hp : RecoveryPayment s t user amount) (hi : ActiveStampCurrent s) : ActiveStampCurrent t := by
  rcases hp.1 with ⟨_,rfl⟩ | ⟨_,ht⟩
  · exact hi
  · have hj : ActiveStampCurrent (s.writeSlot 222 (s.readSlot 222 - amount)) := by
      apply activeStampCurrent_of_frame hi
      · simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot]
      · intro u; simp [ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot]
      · intro u; simp [ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot]
      · intro u; simp [ContractState.readMap,ContractState.storageMap,ContractState.writeSlot]
    apply activeStampCurrent_of_frame hj (ht.hslot 216)
    · intro u; exact ht.hplain (.mapChain 219 [u.toNat] 0) rfl
    · intro u; exact ht.hplain (.mapChain 219 [u.toNat] 1) rfl
    · intro u; exact ht.hplain (.map 215 u) rfl

theorem defaulted_preserves_current {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : DefaultedClaimPost s t user amount) (hi : ActiveStampCurrent s) : ActiveStampCurrent t := by
  obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
  apply recoveryPayment_preserves_current hp
  intro u hn hc
  have he : m.readSlot 216 = s.readSlot 216 := by
    simp [ContractState.readSlot,ContractState.storage,hm,defaultedBurnWords,clearedWords]
  change m.storageWords (.mapChain 219 [u.toNat] 0) ≠ 0 at hn
  change m.storageWords (.mapChain 219 [u.toNat] 1) = m.readSlot 216 at hc
  rw [hm] at hn
  rw [hm,he] at hc
  change m.storageWords (.map 215 u) = m.readSlot 216
  rw [hm,he]
  exact defaultedWords_current s user u hi hn hc

theorem loss_preserves_current {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : LossAdjustedClaimPost s t user amount) (hi : ActiveStampCurrent s) : ActiveStampCurrent t := by
  obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
  apply fundedPayment_preserves_current hp
  intro u hn hc
  have he : m.readSlot 216 = s.readSlot 216 := by
    simp [ContractState.readSlot,ContractState.storage,hm,lossBurnWords,clearedWords]
  change m.storageWords (.mapChain 219 [u.toNat] 0) ≠ 0 at hn
  change m.storageWords (.mapChain 219 [u.toNat] 1) = m.readSlot 216 at hc
  rw [hm] at hn
  rw [hm,he] at hc
  change m.storageWords (.map 215 u) = m.readSlot 216
  rw [hm,he]
  exact lossWords_current s user u hi hn hc

theorem postDefault_preserves_current {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : PostDefaultClaimPost s t user amount) (hi : ActiveStampCurrent s) : ActiveStampCurrent t := by
  rcases hf.2 with ⟨_,rfl⟩ | ⟨_,m,hm,ha,hs,hp⟩
  · exact hi
  · apply recoveryPayment_preserves_current hp
    apply activeStampCurrent_of_frame hi
    · simp [ContractState.readSlot,ContractState.storage,hm,postDefaultBurnWords]
    · intro u; simp [ContractState.readMapChain,ContractState.storageMapChain,hm,postDefaultBurnWords]
    · intro u; simp [ContractState.readMapChain,ContractState.storageMapChain,hm,postDefaultBurnWords]
    · intro u; simp [ContractState.readMap,ContractState.storageMap,hm,postDefaultBurnWords]

/-- The checked addition in the original funded body rules out a modular
zero sum concealing a surviving principal. -/
theorem funded_checked_principal {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = .success amount t) :
    (settledWords s user (.mapChain 219 [user.toNat] 2)).val +
      (settledWords s user (.mapChain 219 [user.toNat] 0)).val ≤ Core.MAX_UINT256 := by
  simp only [IdleCreditVault._claimFundedWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  peel cdo q1 hcdo
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hcdo
  peel endDate q2 hend
  obtain ⟨calls,ret,rfl⟩ := request_endDate_frame ctx _ hend
  peel epoch q3 hepoch
  obtain ⟨rfl,rfl⟩ := getStorage_inv hepoch
  peel last q4 hlast
  obtain ⟨rfl,rfl⟩ := getMapping_inv hlast
  split at h
  · peel bad q hbad; exact absurd hbad revertCustomError_not_success
  · peel unit qsett hsett
    have hm := _settleApr0_success hsett
    peel normal qnormal hnormal
    obtain ⟨rfl,rfl⟩ := getMapping_inv hnormal
    peel settled qprincipal hprincipal
    obtain ⟨rfl,rfl⟩ := receiptRead_inv hprincipal
    peel principal qopen hopen
    obtain ⟨rfl,rfl⟩ := receiptRead_inv hopen
    peel total qsum hsum
    have hb := (safeAddU_some (addU_success.mp hsum).1).2
    simpa [ContractState.readMapChain,ContractState.storageMapChain,hm,
      settledWords,settlesApr0,apr0Word,withCallsRd,ContractState.readSlot,ContractState.storage] using hb

/-- A successful funded helper clears its user's APR0 principal even in the
zero-payout case. Checked arithmetic, rather than a new hypothesis, supplies
this fact. -/
theorem funded_caller_principal_zero {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = .success amount t) :
    t.readMapChain 219 [user.toNat] 0 = 0 := by
  change t.storageWords (.mapChain 219 [user.toNat] 0) = 0
  rw [_claimFundedWithdrawRequest_local hSU h _ (Or.inr rfl)]
  by_cases hc : fundedPrincipal s user ≠ 0 ∨ fundedInterest s user ≠ 0
  · simp [fundedWords,hc]
  · push_neg at hc
    have hb := funded_checked_principal h
    have hz : (settledWords s user (.mapChain 219 [user.toNat] 0)).val = 0 := by
      have ht := congrArg Core.Uint256.val hc.1
      unfold fundedPrincipal at ht
      have he : ((settledWords s user (.mapChain 219 [user.toNat] 2)) +
          (settledWords s user (.mapChain 219 [user.toNat] 0))).val =
          (settledWords s user (.mapChain 219 [user.toNat] 2)).val +
          (settledWords s user (.mapChain 219 [user.toNat] 0)).val :=
        Core.Uint256.add_eq_of_lt (by
          have hm := Core.Uint256.max_uint256_succ_eq_modulus
          omega)
      rw [he] at ht
      have h0 : (0 : Uint256).val = 0 := rfl
      rw [h0] at ht
      omega
    have hw : settledWords s user (.mapChain 219 [user.toNat] 0) = 0 := by
      apply Core.Uint256.ext
      exact hz
    simp [fundedWords,hc.1,hc.2,hw]

theorem funded_generated_preserves_current {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hi : ActiveStampCurrent s)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = .success amount t) :
    ActiveStampCurrent t := by
  intro u hp hs
  by_cases hu : u = user
  · subst u
    exact False.elim (hp (funded_caller_principal_zero hSU h))
  · have hn := natne hu
    have h0 := _claimFundedWithdrawRequest_frame hSU h (.mapChain 219 [u.toNat] 0)
      (Or.inr rfl) (by simp [FundedKey,hn])
    have h1 := _claimFundedWithdrawRequest_frame hSU h (.mapChain 219 [u.toNat] 1)
      (Or.inr rfl) (by simp [FundedKey,hn])
    have hl := _claimFundedWithdrawRequest_frame hSU h (.map 215 u)
      (Or.inr rfl) (by simp [FundedKey,hu])
    have he := _claimFundedWithdrawRequest_frame hSU h (.slot 216)
      (Or.inl rfl) (by simp [FundedKey])
    change t.storageWords (.mapChain 219 [u.toNat] 0) ≠ 0 at hp
    change t.storageWords (.mapChain 219 [u.toNat] 1) = t.storageWords (.slot 216) at hs
    rw [h0] at hp
    rw [h1,he] at hs
    change t.storageWords (.map 215 u) = t.storageWords (.slot 216)
    rw [hl,he]
    exact hi u hp hs

/-- All actual generated normal-claim branches preserve the current marker
relation. Funded clearing uses its checked addition from the original call. -/
theorem claimWithdrawRequest_preserves_current {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hi : ActiveStampCurrent s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
    ActiveStampCurrent t := by
  simp only [IdleCreditVault.claimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  claims_run
  all_goals
    have ho := _onlyIdleCDO_success (h := by assumption)
    obtain ⟨_,rfl⟩ := ho
  · have hp := _claimPostDefaultWithdrawRequest_success hSU (h := by assumption)
    exact postDefault_preserves_current hp hi
  · have hp := _claimPostDefaultWithdrawRequest_success hSU (h := by assumption)
    have hp0 := postDefaultClaimPost_zero_branch hp (by assumption)
    obtain ⟨rfl,_⟩ := hp0
    have hd := _claimDefaultedWithdrawRequest_success hSU (h := by assumption)
    have wd := defaultedClaimPost_wiring hd
    have hl0 := _claimLossAdjustedWithdrawRequest_success (h := by assumption)
    have hl := hl0 (by simpa [wd.1,wd.2.2 204] using hSU)
    have wl := lossAdjustedClaimPost_wiring hl
    apply funded_generated_preserves_current
      (by simpa [wl.1,wl.2.2 204,wd.1,wd.2.2 204] using hSU)
      (loss_preserves_current hl (defaulted_preserves_current hd hi))
      (h := by assumption)
  · have hl := _claimLossAdjustedWithdrawRequest_success hSU (h := by assumption)
    have wl := lossAdjustedClaimPost_wiring hl
    apply funded_generated_preserves_current
      (by simpa [wl.1,wl.2.2 204] using hSU)
      (loss_preserves_current hl hi) (h := by assumption)

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp
