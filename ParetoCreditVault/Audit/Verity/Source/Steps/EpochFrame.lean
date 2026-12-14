import ParetoCreditVault.Audit.Verity.Source.Steps.EpochRequest

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

theorem toInner_eq_mapChain {me cal n : Nat} {ks : List Nat} {o : Nat} {k : StorageKey}
    (h : toInner me cal k = .mapChain n ks o) : k = .scoped cal (.mapChain n ks o) := by
  rcases k with m | ⟨c, m⟩ | m | m | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b, b'⟩ | ⟨m, ks', o'⟩ | ⟨m, ks'⟩ | ⟨c, k'⟩ <;>
    simp only [toInner] at h <;> (try split at h) <;> simp_all

theorem toInner_eq_mapUint {me cal n : Nat} {a : Uint256} {k : StorageKey}
    (h : toInner me cal k = .mapUint n a) : k = .scoped cal (.mapUint n a) := by
  rcases k with m | ⟨c, m⟩ | m | m | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b, b'⟩ | ⟨m, ks', o'⟩ | ⟨m, ks'⟩ | ⟨c, k'⟩ <;>
    simp only [toInner] at h <;> (try split at h) <;> simp_all

theorem erc20Burn_sw (e : ContractState) (a : Address) (n : Uint256) (p : StorageKey)
    (h1 : p ≠ .map 0 a) (h2 : p ≠ .slot 2) : (erc20Burn e a n).storageWords p = e.storageWords p := by
  unfold erc20Burn
  simp [mapState, ContractState.writeMap, ContractState.writeSlot, h1, h2]

theorem burnShares_frame (S : ContractState) (tr user : Address) (amt und : Uint256) (k : StorageKey)
    (hk : ¬ OwnAlias S.thisAddress.toNat k) (hw : WfKey k)
    (hn : ¬ (k = .contractSlot tr.toNat 2 ∨ k = .scoped tr.toNat (.map 0 user) ∨
      k = .slot lastNAVAASlot ∨ k = .slot lastNAVBBSlot)) :
    (burnSharesState S tr user amt und).storageWords k = S.storageWords k := by
  unfold burnSharesState
  dsimp only
  have h1 : (hopEffect S tr fun w => erc20Burn w user amt).storageWords k = S.storageWords k := by
    refine hopEffect_sw k hk hw.hop ?_
    exact erc20Burn_sw _ _ _ _ (fun he => hn (Or.inr (Or.inl (toInner_eq_map he))))
      (fun he => hn (Or.inl (toInner_eq_slot hw he)))
  split
  · simp only [ContractState.writeSlot]
    rw [if_neg (fun e => hn (Or.inr (Or.inr (Or.inl (beq_iff_eq.mp e)))))]
    exact h1
  · simp only [ContractState.writeSlot]
    rw [if_neg (fun e => hn (Or.inr (Or.inr (Or.inr (beq_iff_eq.mp e)))))]
    exact h1

theorem withdrawOps_frame (S : ContractState) (tr : Address) (amt und : Uint256) (k : StorageKey)
    (hk : ¬ OwnAlias S.thisAddress.toNat k) (hw : WfKey k)
    (hn : ¬ (k = .contractSlot tr.toNat 2 ∨ k = .scoped tr.toNat (.map 0 S.sender) ∨
      k = .slot lastNAVAASlot ∨ k = .slot lastNAVBBSlot ∨ k = .slot trancheAPRSplitRatioSlot)) :
    (withdrawOpsState S tr amt und).storageWords k = S.storageWords k := by
  unfold withdrawOpsState
  dsimp only
  simp only [not_or] at hn
  obtain ⟨h1, h2, h3, h4, h5⟩ := hn
  rw [updateSplit_frame _ _ k h5]
  exact burnShares_frame S tr S.sender amt und k hk hw (by simp only [not_or]; exact ⟨h1, h2, h3, h4⟩)


/-- Strategy-world keys (outer coordinates) that a strategy `requestWithdraw` or
`requestInstantWithdraw` for `user` may change. The epoch-indexed mapping keys are
over-approximated by quantifying over the epoch. -/
def StratReqW (cdo strat user : Address) (k : StorageKey) : Prop :=
  k = .contractSlot strat.toNat 211 ∨ k = .contractSlot strat.toNat 212 ∨
  k = .contractSlot strat.toNat 214 ∨ k = .contractSlot strat.toNat 218 ∨
  k = .contractSlot strat.toNat 231 ∨ k = .contractSlot strat.toNat 103 ∨
  k = .scoped strat.toNat (.map 101 cdo) ∨ k = .scoped strat.toNat (.map 101 user) ∨
  k = .scoped strat.toNat (.map 209 user) ∨ k = .scoped strat.toNat (.map 210 user) ∨
  k = .scoped strat.toNat (.map 215 user) ∨ k = .scoped strat.toNat (.map 227 user) ∨
  (∃ e, k = .scoped strat.toNat (.mapChain 226 [user.toNat, e] 0)) ∨
  (∃ e, k = .scoped strat.toNat (.mapChain 228 [user.toNat, e] 0)) ∨
  (∃ a, k = .scoped strat.toNat (.mapUint 229 a)) ∨
  k = .scoped strat.toNat (.mapChain 219 [user.toNat] 0) ∨
  k = .scoped strat.toNat (.mapChain 219 [user.toNat] 1) ∨
  k = .scoped strat.toNat (.mapChain 219 [user.toNat] 2) ∨
  k = .scoped strat.toNat (.mapChain 219 [user.toNat] 3)

theorem strategyWithdrawHop_frame (X : ContractState) (strat : Address) (net und : Uint256)
    (u : Address) (k : StorageKey)
    (hk : ¬ OwnAlias X.thisAddress.toNat k) (hw : WfKey k)
    (hn : ¬ StratReqW X.thisAddress strat u k) :
    (hopEffect X strat (fun w => strategyWithdrawState w net u und
      (w.storageWords (.contractSlot X.thisAddress.toNat 290)))).storageWords k = X.storageWords k := by
  refine hopEffect_sw k hk hw.hop ?_
  apply strategyWithdrawState_frame
  intro hW
  simp only [StrategyRequestWrites] at hW
  apply hn
  rcases hW with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | (obtain rfl := toInner_eq_slot hw h; simp [StratReqW])
    | (obtain rfl := toInner_eq_map h; simp [StratReqW, ContractState.enterHop])
    | (obtain rfl := toInner_eq_mapChain h; simp [StratReqW])

theorem strategyInstantHop_frame (X : ContractState) (strat : Address) (amount : Uint256)
    (u : Address) (k : StorageKey)
    (hk : ¬ OwnAlias X.thisAddress.toNat k) (hw : WfKey k)
    (hn : ¬ StratReqW X.thisAddress strat u k) :
    (hopEffect X strat (fun w => instantRequestState w amount u)).storageWords k = X.storageWords k := by
  refine hopEffect_sw k hk hw.hop ?_
  apply instantRequestState_frame
  intro hW
  simp only [InstantRequestWrites] at hW
  apply hn
  rcases hW with h | h | h | h | h | h | h | h | h | h
  all_goals first
    | (obtain rfl := toInner_eq_slot hw h; simp [StratReqW])
    | (obtain rfl := toInner_eq_map h; simp [StratReqW, ContractState.enterHop])
    | (obtain rfl := toInner_eq_mapChain h; simp [StratReqW])
    | (obtain rfl := toInner_eq_mapUint h; simp [StratReqW])


/-- Keys of the skim of donated assets: the vault and fee-receiver underlying balances. -/
def SkimW (s : ContractState) (tok : Address) (k : StorageKey) : Prop :=
  k = .scoped tok.toNat (.map 0 s.thisAddress) ∨
  k = .scoped tok.toNat (.map 0 (s.readAddrSlot feeReceiverSlot))

/-- Keys of the tranche burn: the tranche supply and the requester's share balance. -/
def BurnW (s : ContractState) (tr : Address) (k : StorageKey) : Prop :=
  k = .contractSlot tr.toNat 2 ∨ k = .scoped tr.toNat (.map 0 s.sender)

theorem prelude_frame {strat tok aa bb : Address} {s : ContractState}
    (hw : CdoWired strat tok aa bb s) (k : StorageKey)
    (hk : ¬ OwnAlias s.thisAddress.toNat k) (hwf : WfKey k)
    (hA : ¬ AccW k) (hS : ¬ SkimW s tok k) :
    (epochPrelude s strat tok).storageWords k = s.storageWords k := by
  unfold epochPrelude
  rw [updateAccounting_sw sdEpoch (fun u k h => sdEpoch_sw u k h) _ strat tok k hA]
  unfold skimState
  refine underlyingsTo_frame s _ _ k hk hwf ?_
  have htk : s.readAddrSlot tokenAddrSlot = tok := hw.tok_eq
  rw [htk]
  simp only [SkimW, not_or] at hS
  exact fun he => he.elim hS.1 hS.2

/-- The non-instant tail leaves every key outside the NAV slots, the split ratio, the burn keys and
the strategy request keys as the two scalar writes of `reqPreState` left it. -/
theorem reqNormal_frame_pre {strat tr : Address} (X : ContractState) (amt und : Uint256) (k : StorageKey)
    (hk : ¬ OwnAlias X.thisAddress.toNat k) (hwf : WfKey k)
    (hn : ¬ (k = .slot lastNAVAASlot ∨ k = .slot lastNAVBBSlot ∨ k = .slot trancheAPRSplitRatioSlot ∨
      BurnW X tr k ∨ StratReqW X.thisAddress strat X.sender k)) :
    (reqNormalState X strat amt und tr).storageWords k = (reqPreState X strat und tr).storageWords k := by
  simp only [not_or] at hn
  obtain ⟨hN1, hN2, hSp, hB, hSt⟩ := hn
  simp only [BurnW, not_or] at hB
  unfold reqNormalState
  rw [withdrawOps_frame _ _ _ _ k (by simpa using hk) hwf ?_]
  · exact strategyWithdrawHop_frame (reqPreState X strat und tr) strat (reqNet X strat und tr) und X.sender k
      (by simpa using hk) hwf (by simpa using hSt)
  · simp only [hopEffect_sender, reqPreState_sender, not_or]
    exact ⟨hB.1, hB.2, hN1, hN2, hSp⟩

theorem reqNormal_frame {strat tr : Address} (X : ContractState) (amt und : Uint256) (k : StorageKey)
    (hk : ¬ OwnAlias X.thisAddress.toNat k) (hwf : WfKey k)
    (hn : ¬ (k = .slot lastNAVAASlot ∨ k = .slot lastNAVBBSlot ∨ k = .slot trancheAPRSplitRatioSlot ∨
      k = .slot pendingWithdrawFeesSlot ∨ k = .slot adjustmentSlot ∨ BurnW X tr k ∨
      StratReqW X.thisAddress strat X.sender k)) :
    (reqNormalState X strat amt und tr).storageWords k = X.storageWords k := by
  simp only [not_or] at hn
  obtain ⟨hN1, hN2, hSp, hPf, hAd, hB, hSt⟩ := hn
  rw [reqNormal_frame_pre (strat := strat) (tr := tr) X amt und k hk hwf
    (by simp only [not_or]; exact ⟨hN1, hN2, hSp, hB, hSt⟩)]
  unfold reqPreState
  simp only [ContractState.writeSlot]
  rw [if_neg (by simpa using hAd), if_neg (by simpa using hPf)]

theorem reqInstant_frame {strat tr : Address} (X : ContractState) (amt und : Uint256) (k : StorageKey)
    (hk : ¬ OwnAlias X.thisAddress.toNat k) (hwf : WfKey k)
    (hn : ¬ (k = .slot lastNAVAASlot ∨ k = .slot lastNAVBBSlot ∨ k = .slot trancheAPRSplitRatioSlot ∨
      BurnW X tr k ∨ StratReqW X.thisAddress strat X.sender k)) :
    (reqInstantState X strat amt und tr).storageWords k = X.storageWords k := by
  simp only [not_or] at hn
  obtain ⟨hN1, hN2, hSp, hB, hSt⟩ := hn
  simp only [BurnW, not_or] at hB
  unfold reqInstantState
  rw [withdrawOps_frame _ _ _ _ k (by simpa using hk) hwf ?_]
  · exact strategyInstantHop_frame X strat und X.sender k hk hwf hSt
  · simp only [hopEffect_sender, not_or]
    exact ⟨hB.1, hB.2, hN1, hN2, hSp⟩


/-- Keys the epoch `requestWithdraw` may change (own-world aliases excluded). -/
def RequestW (s : ContractState) (strat tok tr : Address) (k : StorageKey) : Prop :=
  AccW k ∨ k = .slot trancheAPRSplitRatioSlot ∨ k = .slot pendingWithdrawFeesSlot ∨
  k = .slot adjustmentSlot ∨ SkimW s tok k ∨ BurnW s tr k ∨ StratReqW s.thisAddress strat s.sender k

theorem epochPrelude_keep {strat tok aa bb : Address} {s : ContractState}
    (hw : CdoWired strat tok aa bb s) : AddrKeep s (epochPrelude s strat tok) := by
  have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := fun e =>
    hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
  exact (keep_underlyingsTo s _ _ hAB).trans (keep_updateAccounting sdEpoch keep_sdEpoch _ strat tok)

theorem requestWithdrawState_frame {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : CdoWired strat tok aa bb s) (k : StorageKey)
    (hk : ¬ OwnAlias s.thisAddress.toNat k) (hwf : WfKey k) (hn : ¬ RequestW s strat tok tr k) :
    (requestWithdrawState s strat tok tr amount).storageWords k = s.storageWords k := by
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hsend : (epochPrelude s strat tok).sender = s.sender := hkU.sender_eq
  have hn' := hn
  simp only [RequestW, not_or] at hn'
  obtain ⟨hA, hSp, hPf, hAd, hSk, hB, hSt⟩ := hn'
  have hA3 : k ≠ .slot lastNAVAASlot := fun he => hA (by simp [AccW, he])
  have hA4 : k ≠ .slot lastNAVBBSlot := fun he => hA (by simp [AccW, he])
  have hpre := prelude_frame hw k hk hwf hA hSk
  have hkU' : ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat k := by rw [hthis]; exact hk
  have hne : (epochPrelude s strat tok).thisAddress ≠ strat := by rw [hthis]; exact hw.ne_strat
  have hB' : ¬ BurnW (epochPrelude s strat tok) tr k := by simpa [BurnW, hsend] using hB
  have hSt' : ¬ StratReqW (epochPrelude s strat tok).thisAddress strat (epochPrelude s strat tok).sender k := by
    rw [hthis, hsend]; exact hSt
  unfold requestWithdrawState
  dsimp only
  split
  · rw [reqInstant_frame (tr := tr) _ _ _ k hkU' hwf (by simp only [not_or]; exact ⟨hA3, hA4, hSp, hB', hSt'⟩)]
    exact hpre
  · rw [reqNormal_frame (tr := tr) _ _ _ k hkU' hwf
      (by simp only [not_or]; exact ⟨hA3, hA4, hSp, hPf, hAd, hB', hSt'⟩)]
    exact hpre

/-- `IdleCDOEpochVariant.requestWithdraw`: every storage key outside the explicit write set
is unchanged. -/
theorem cdo_requestWithdraw_frame {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ RequestW s strat tok tr k →
      t.storageWords k = s.storageWords k := by
  intro k hk hwf hn
  rw [(cdo_requestWithdraw_success href hw hkey h).2.2.2.1.sw]
  exact requestWithdrawState_frame amount hw k hk hwf hn

end ParetoCreditVault.Audit.Verity.Source.Steps
