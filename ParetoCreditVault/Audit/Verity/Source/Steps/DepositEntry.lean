import ParetoCreditVault.Audit.Verity.Source.Steps.HopFrame

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

theorem natne {a b : Address} (h : a ≠ b) : a.toNat ≠ b.toNat := fun e => h (Verity.Core.Address.toNat_injective _ _ e)

theorem strategyDepositHop_frame {strat tok aa bb : Address} {s : ContractState} (n : Uint256)
    (hw : CdoWired strat tok aa bb s) (k : StorageKey)
    (hk : ¬ OwnAlias s.thisAddress.toNat k) (hwf : WfKey k)
    (hn : ¬ (k = .contractSlot strat.toNat 213 ∨ k = .contractSlot strat.toNat 216 ∨
      k = .contractSlot strat.toNat 103 ∨ k = .scoped strat.toNat (.map 101 s.thisAddress) ∨
      k = .scoped tok.toNat (.map 0 s.thisAddress) ∨ k = .scoped tok.toNat (.map 0 strat) ∨
      k = .scoped tok.toNat (.map2 1 s.thisAddress strat))) :
    (hopEffect s strat (fun w => strategyDepositState w n)).storageWords k = s.storageWords k := by
  have hut : (s.enterHop s.thisAddress strat).readAddrSlot 204 = tok := hw.strat_tok
  have hthis : s.thisAddress.toNat ≠ strat.toNat := natne hw.ne_strat
  have htok : tok.toNat ≠ s.thisAddress.toNat := (natne hw.ne_tok).symm
  refine hopEffect_sw k hk hwf.hop ?_
  refine strategyDepositState_sw _ n _ (toInner_not_alias hthis hwf hk) (toInner_wf hwf) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun he => hn (Or.inl (toInner_eq_slot hwf he))
  · exact fun he => hn (Or.inr (Or.inl (toInner_eq_slot hwf he)))
  · exact fun he => hn (Or.inr (Or.inr (Or.inl (toInner_eq_slot hwf he))))
  · exact fun he => hn (Or.inr (Or.inr (Or.inr (Or.inl (toInner_eq_map he)))))
  · rw [hut]; exact fun he => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toInner_eq_scoped hwf htok he))))))
  · rw [hut]; exact fun he => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toInner_eq_scoped hwf htok he)))))))
  · rw [hut]; exact fun he => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (toInner_eq_scoped hwf htok he)))))))


/-- Storage keys the CreditVault `_deposit` may change (own-world aliases excluded). -/
def DepositW (s : ContractState) (strat tok tr : Address) (k : StorageKey) : Prop :=
  AccW k ∨ k = .slot trancheAPRSplitRatioSlot ∨
  k = .scoped tok.toNat (.map 0 s.sender) ∨ k = .scoped tok.toNat (.map 0 s.thisAddress) ∨
  k = .scoped tok.toNat (.map 0 strat) ∨ k = .scoped tok.toNat (.map2 1 s.sender s.thisAddress) ∨
  k = .scoped tok.toNat (.map2 1 s.thisAddress strat) ∨
  k = .contractSlot tr.toNat 2 ∨ k = .scoped tr.toNat (.map 0 s.sender) ∨
  k = .scoped tr.toNat (.map 0 Tokens.IdleCDOTranche.LIQUIDITY_SINK) ∨
  k = .contractSlot strat.toNat 213 ∨ k = .contractSlot strat.toNat 216 ∨
  k = .contractSlot strat.toNat 103 ∨ k = .scoped strat.toNat (.map 101 s.thisAddress)

theorem depositState_frame {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr) (k : StorageKey)
    (hk : ¬ OwnAlias s.thisAddress.toNat k) (hwf : WfKey k) (hn : ¬ DepositW s strat tok tr k) :
    (depositState s strat tok tr amount).storageWords k = s.storageWords k := by
  unfold depositState
  split
  · rfl
  · have hn' := hn
    simp only [DepositW, not_or] at hn'
    obtain ⟨hA, hSp, hT1, hT2, hT3, hT4, hT5, hR1, hR2, hR3, hS1, hS2, hS3, hS4⟩ := hn'
    have hku := keep_updateAccounting sdParent keep_sdParent s strat tok
    have hwu := hw.of_keep hku
    have h0 : (updateAccountingState sdParent s strat tok).storageWords k = s.storageWords k :=
      updateAccounting_sw sdParent (fun _ _ _ => rfl) s strat tok k hA
    have hN1 : k ≠ .slot lastNAVAASlot := fun he => hA (by simp [AccW, he])
    have hN2 : k ≠ .slot lastNAVBBSlot := fun he => hA (by simp [AccW, he])
    generalize updateAccountingState sdParent s strat tok = u at h0 hku hwu
    have hthis : u.thisAddress = s.thisAddress := hku.this_eq
    have hsend : u.sender = s.sender := hku.sender_eq
    have htk : u.readAddrSlot tokenAddrSlot = tok := hwu.tok_eq
    have hAB : u.thisAddress.toNat ≠ (u.readAddrSlot tokenAddrSlot).toNat := by
      rw [htk]; exact natne hwu.ne_tok
    have hku1 := keep_underlyingsFrom u s.sender u.thisAddress amount hAB
    have hk1 : ¬ OwnAlias u.thisAddress.toNat k := by rw [hthis]; exact hk
    have h1 : (underlyingsFromState u s.sender u.thisAddress amount).storageWords k = u.storageWords k := by
      refine underlyingsFrom_frame u _ _ _ k hk1 hwf ?_
      rw [htk, hthis]
      exact fun he => he.elim hT1 (fun he => he.elim hT2 hT4)
    unfold depositCore
    dsimp only
    have hthis1 : (underlyingsFromState u s.sender u.thisAddress amount).thisAddress = s.thisAddress :=
      hku1.this_eq.trans hthis
    have htrn : (underlyingsFromState u s.sender u.thisAddress amount).thisAddress.toNat ≠ tr.toNat := by
      rw [hthis1]; exact natne htr
    have hku2 := keep_mintAtPrice (underlyingsFromState u s.sender u.thisAddress amount)
      (depositReceived u tok s.sender amount) s.sender tr htrn
    have hk1' : ¬ OwnAlias (underlyingsFromState u s.sender u.thisAddress amount).thisAddress.toNat k := by
      rw [hthis1]; exact hk
    have hLA : k ≠ .slot lastNAVAASlot := fun he => hA (by simp [AccW, he])
    have hLB : k ≠ .slot lastNAVBBSlot := fun he => hA (by simp [AccW, he])
    have h2 : (mintAtPriceState (underlyingsFromState u s.sender u.thisAddress amount)
        (depositReceived u tok s.sender amount) s.sender tr).storageWords k =
        (underlyingsFromState u s.sender u.thisAddress amount).storageWords k := by
      unfold mintAtPriceState
      refine mintShares_frame _ _ _ _ _ k hk1' hwf ?_
      exact fun he => he.elim hR1 (fun he => he.elim hR2 (fun he => he.elim hR3 (fun he => he.elim hLA hLB)))
    have hk2 := hku1.trans hku2
    have hk3 := hk2.trans (keep_updateSplit
      (mintAtPriceState (underlyingsFromState u s.sender u.thisAddress amount)
        (depositReceived u tok s.sender amount) s.sender tr) (aaRatioInstant (mintAtPriceState (underlyingsFromState u s.sender u.thisAddress amount)
        (depositReceived u tok s.sender amount) s.sender tr)))
    have hw3 := hwu.of_keep hk3
    have h3 : (updateSplitState (mintAtPriceState (underlyingsFromState u s.sender u.thisAddress amount)
        (depositReceived u tok s.sender amount) s.sender tr) (aaRatioInstant (mintAtPriceState (underlyingsFromState u s.sender u.thisAddress amount)
        (depositReceived u tok s.sender amount) s.sender tr))).storageWords k =
        (mintAtPriceState (underlyingsFromState u s.sender u.thisAddress amount)
          (depositReceived u tok s.sender amount) s.sender tr).storageWords k :=
      updateSplit_frame _ _ k hSp
    have hthis3 := hk3.this_eq.trans hthis
    have h4 := strategyDepositHop_frame (s := updateSplitState (mintAtPriceState
      (underlyingsFromState u s.sender u.thisAddress amount) (depositReceived u tok s.sender amount) s.sender tr) (aaRatioInstant (mintAtPriceState (underlyingsFromState u s.sender u.thisAddress amount)
        (depositReceived u tok s.sender amount) s.sender tr)))
      amount hw3 k (by rw [hthis3]; exact hk) hwf (by
        rw [hthis3]; exact fun he => he.elim hS1 (fun he => he.elim hS2 (fun he => he.elim hS3 (fun he =>
          he.elim hS4 (fun he => he.elim hT2 (fun he => he.elim hT3 hT5))))))
    exact h4.trans (h3.trans (h2.trans (h1.trans h0)))


theorem Jrnl.sw {X t : ContractState} (h : Jrnl X t) : t.storageWords = X.storageWords := by
  obtain ⟨e, c, r, rfl⟩ := h.exists'
  rfl

/-- `CreditVault.depositAA` (source L99-101): explicit result and post-state. -/
theorem depositAA_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) :
    v = depositReturn s strat tok aa amount ∧ Jrnl (depositState s strat tok aa amount) t := by
  unfold IdleCDOCreditVault.depositAA at h
  peel a s1 ha
  obtain ⟨ha', hs1⟩ := getStorageAddr_inv ha
  obtain rfl := hs1.symm
  peel m sm hm
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  have e : a = aa := ha'.trans hw.aa_eq
  subst e
  exact deposit_success href hw hw.ne_aa hm

theorem depositAA_frame {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) :
    ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ DepositW s strat tok aa k →
      t.storageWords k = s.storageWords k := by
  intro k hk hwf hn
  rw [(depositAA_success href hw h).2.sw]
  exact depositState_frame amount hw hw.ne_aa k hk hwf hn

/-- `CreditVault.depositBB` (source L107-110). -/
theorem depositBB_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) :
    s.readSlot IdleCDOCreditVault.isBBDepositEnabled.slot ≠ 0 ∧
    v = depositReturn s strat tok bb amount ∧ Jrnl (depositState s strat tok bb amount) t := by
  unfold IdleCDOCreditVault.depositBB at h
  peel en s1 hen
  obtain ⟨hen', hs1⟩ := getStorage_inv hen
  obtain rfl := hs1.symm
  peel _c s2 hc
  unfold IdleCDOCreditVault._checkNotAuthorized at hc
  have hne : ¬ (en == 0) = true := by
    intro hz
    rw [if_pos hz] at hc
    exact revertCustomError_not_success hc
  rw [if_neg hne] at hc
  obtain ⟨-, rfl⟩ := pure_success.mp hc
  peel b s3 hb
  obtain ⟨hb', hs3⟩ := getStorageAddr_inv hb
  obtain rfl := hs3.symm
  peel m sm hm
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  have e : b = bb := hb'.trans hw.bb_eq
  subst e
  refine ⟨?_, deposit_success href hw hw.ne_bb hm⟩
  intro h0
  apply hne
  rw [hen', h0]
  rfl

theorem depositBB_frame {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) :
    ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ DepositW s strat tok bb k →
      t.storageWords k = s.storageWords k := by
  intro k hk hwf hn
  rw [(depositBB_success href hw h).2.2.sw]
  exact depositState_frame amount hw hw.ne_bb k hk hwf hn

end ParetoCreditVault.Audit.Verity.Source.Steps
