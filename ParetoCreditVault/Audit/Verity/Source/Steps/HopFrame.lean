import ParetoCreditVault.Audit.Verity.Source.Steps.CdoDeposit

set_option maxRecDepth 8192

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec

/-- Keys that alias the executing contract's own parked world (junk after hops). -/
def OwnAlias (me : Nat) : StorageKey → Prop
  | .contractSlot c _ => c = me
  | .scoped c _ => c = me
  | _ => False

/-- The callee-coordinate key read by the exit of a hop for the outer key `k`. -/
def toInner (me callee : Nat) : StorageKey → StorageKey
  | .slot n => .contractSlot me n
  | .contractSlot c n => if c = callee then .slot n else .contractSlot c n
  | .scoped c p => if c = callee then p else .scoped c p
  | k => .scoped me k

/-- Outer keys the round trip preserves: not aliases, and parked keys hold plain keys. -/
def HopKey (callee : Nat) : StorageKey → Prop
  | .scoped c p => c = callee → p.isPlainNonSlot = true
  | _ => True

theorem exit_sw (s t : ContractState) (this callee : Address) (k : StorageKey)
    (hp : HopKey callee.toNat k) :
    (s.exitHop t this callee).storageWords k = t.storageWords (toInner this.toNat callee.toNat k) := by
  rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩
  case contractSlot =>
    by_cases hc : c = callee.toNat <;>
      simp [hc, toInner, ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
  case «scoped» =>
    simp only [HopKey] at hp
    by_cases hc : c = callee.toNat
    · have := hp hc
      simp [hc, toInner, ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords, this]
    · simp [hc, toInner, ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
  all_goals simp [toInner, ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
    StorageKey.isPlainNonSlot]

theorem enter_sw (s : ContractState) (this callee : Address) (k : StorageKey)
    (hk : ¬ OwnAlias this.toNat k) (hp : HopKey callee.toNat k) :
    (s.enterHop this callee).storageWords (toInner this.toNat callee.toNat k) = s.storageWords k := by
  rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩
  case contractSlot =>
    simp only [OwnAlias] at hk
    by_cases hc : c = callee.toNat
    · simp [hc, toInner, ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    · simp [hc, hk, toInner, ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
  case «scoped» =>
    simp only [OwnAlias, HopKey] at hk hp
    by_cases hc : c = callee.toNat
    · have := hp hc
      subst hc
      rcases k' with m | ⟨c', m⟩ | m | m | ⟨m, a⟩ | ⟨m, a⟩ | ⟨m, a, b⟩ | ⟨m, ks, o⟩ | ⟨m, ks⟩ | ⟨c', k''⟩ <;>
        simp [StorageKey.isPlainNonSlot] at this <;>
        simp [toInner, ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    · simp [hc, hk, toInner, ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
  all_goals simp [toInner, ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
    StorageKey.isPlainNonSlot]

theorem hopEffect_sw {s : ContractState} {callee : Address} {f : ContractState → ContractState}
    (k : StorageKey) (hk : ¬ OwnAlias s.thisAddress.toNat k) (hp : HopKey callee.toNat k)
    (hf : (f (s.enterHop s.thisAddress callee)).storageWords (toInner s.thisAddress.toNat callee.toNat k) =
      (s.enterHop s.thisAddress callee).storageWords (toInner s.thisAddress.toNat callee.toNat k)) :
    (hopEffect s callee f).storageWords k = s.storageWords k := by
  unfold hopEffect
  simp only [withJ_storageWords]
  rw [exit_sw _ _ _ _ _ hp, hf, enter_sw _ _ _ _ hk hp]


theorem erc20Move_sw (e : ContractState) (a b : Address) (n : Uint256) (p : StorageKey)
    (h1 : p ≠ .map 0 a) (h2 : p ≠ .map 0 b) : (erc20Move e a b n).storageWords p = e.storageWords p := by
  unfold erc20Move
  simp [mapState, ContractState.writeMap, h1, h2]

theorem erc20TransferFromState_sw (e : ContractState) (a b : Address) (n : Uint256) (p : StorageKey)
    (h1 : p ≠ .map 0 a) (h2 : p ≠ .map 0 b) (h3 : p ≠ .map2 1 a e.sender) :
    (erc20TransferFromState e a b n).storageWords p = e.storageWords p := by
  unfold erc20TransferFromState
  dsimp only
  split
  · exact erc20Move_sw _ _ _ _ _ h1 h2
  · rw [erc20Move_sw _ _ _ _ _ h1 h2]
    simp [ContractState.writeMap2, h3]

theorem erc20TransferState_sw (e : ContractState) (b : Address) (n : Uint256) (p : StorageKey)
    (h1 : p ≠ .map 0 e.sender) (h2 : p ≠ .map 0 b) :
    (erc20TransferState e b n).storageWords p = e.storageWords p :=
  erc20Move_sw _ _ _ _ _ h1 h2

theorem trancheMintState_sw (e : ContractState) (a : Address) (n : Uint256) (p : StorageKey)
    (h1 : p ≠ .slot 2) (h2 : p ≠ .map 0 a) (h3 : p ≠ .map 0 Tokens.IdleCDOTranche.LIQUIDITY_SINK) :
    (trancheMintState e a n).storageWords p = e.storageWords p := by
  unfold trancheMintState erc20Mint
  split <;> simp [mapState, ContractState.writeMap, ContractState.writeSlot, h1, h2, h3]

theorem strategyMint_sw (e : ContractState) (a : Address) (n : Uint256) (p : StorageKey)
    (h1 : p ≠ .slot 103) (h2 : p ≠ .map 101 a) :
    (strategyMint e a n).storageWords p = e.storageWords p := by
  unfold strategyMint
  simp [mapState, ContractState.writeMap, ContractState.writeSlot, h1, h2]


/-- Parked keys hold plain keys (the only meaningful parked keys). -/
def WfKey : StorageKey → Prop
  | .scoped _ q => q.isPlainNonSlot = true
  | _ => True

theorem WfKey.hop {callee : Nat} {k : StorageKey} (h : WfKey k) : HopKey callee k := by
  rcases k <;> simp_all [WfKey, HopKey]

theorem toInner_eq_map {me cal n : Nat} {a : Address} {k : StorageKey} (h : toInner me cal k = .map n a) :
    k = .scoped cal (.map n a) := by
  rcases k with m | ⟨c, m⟩ | m | m | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b, b'⟩ | ⟨m, ks, o⟩ | ⟨m, ks⟩ | ⟨c, k'⟩ <;>
    simp only [toInner] at h <;> (try split at h) <;> simp_all

theorem toInner_eq_map2 {me cal n : Nat} {a b : Address} {k : StorageKey} (h : toInner me cal k = .map2 n a b) :
    k = .scoped cal (.map2 n a b) := by
  rcases k with m | ⟨c, m⟩ | m | m | ⟨m, x⟩ | ⟨m, x⟩ | ⟨m, x, y⟩ | ⟨m, ks, o⟩ | ⟨m, ks⟩ | ⟨c, k'⟩ <;>
    simp only [toInner] at h <;> (try split at h) <;> simp_all

theorem toInner_eq_slot {me cal n : Nat} {k : StorageKey} (hk : WfKey k) (h : toInner me cal k = .slot n) :
    k = .contractSlot cal n := by
  rcases k with m | ⟨c, m⟩ | m | m | ⟨m, x⟩ | ⟨m, x⟩ | ⟨m, x, y⟩ | ⟨m, ks, o⟩ | ⟨m, ks⟩ | ⟨c, k'⟩ <;>
    simp only [toInner] at h <;> (try split at h) <;> simp_all [WfKey, StorageKey.isPlainNonSlot]


theorem underlyingsFrom_frame (s : ContractState) (src dst : Address) (n : Uint256) (k : StorageKey)
    (hk : ¬ OwnAlias s.thisAddress.toNat k) (hw : WfKey k)
    (hn : ¬ (k = .scoped (s.readAddrSlot tokenAddrSlot).toNat (.map 0 src) ∨
      k = .scoped (s.readAddrSlot tokenAddrSlot).toNat (.map 0 dst) ∨
      k = .scoped (s.readAddrSlot tokenAddrSlot).toNat (.map2 1 src s.thisAddress))) :
    (underlyingsFromState s src dst n).storageWords k = s.storageWords k := by
  unfold underlyingsFromState
  split
  · rfl
  · refine hopEffect_sw k hk hw.hop ?_
    exact erc20TransferFromState_sw _ _ _ _ _
      (fun he => hn (Or.inl (toInner_eq_map he))) (fun he => hn (Or.inr (Or.inl (toInner_eq_map he))))
      (fun he => hn (Or.inr (Or.inr (toInner_eq_map2 he))))

theorem underlyingsTo_frame (s : ContractState) (dst : Address) (n : Uint256) (k : StorageKey)
    (hk : ¬ OwnAlias s.thisAddress.toNat k) (hw : WfKey k)
    (hn : ¬ (k = .scoped (s.readAddrSlot tokenAddrSlot).toNat (.map 0 s.thisAddress) ∨
      k = .scoped (s.readAddrSlot tokenAddrSlot).toNat (.map 0 dst))) :
    (underlyingsToState s dst n).storageWords k = s.storageWords k := by
  unfold underlyingsToState
  split
  · rfl
  · refine hopEffect_sw k hk hw.hop ?_
    exact erc20TransferState_sw _ _ _ _
      (fun he => hn (Or.inl (toInner_eq_map he))) (fun he => hn (Or.inr (toInner_eq_map he)))

theorem mintShares_frame (s : ContractState) (tr dst : Address) (sh und : Uint256) (k : StorageKey)
    (hk : ¬ OwnAlias s.thisAddress.toNat k) (hw : WfKey k)
    (hn : ¬ (k = .contractSlot tr.toNat 2 ∨ k = .scoped tr.toNat (.map 0 dst) ∨
      k = .scoped tr.toNat (.map 0 Tokens.IdleCDOTranche.LIQUIDITY_SINK) ∨
      k = .slot lastNAVAASlot ∨ k = .slot lastNAVBBSlot)) :
    (mintSharesState s tr dst sh und).storageWords k = s.storageWords k := by
  unfold mintSharesState
  dsimp only
  have h1 : ((hopEffect s tr fun w => trancheMintState w dst sh)).storageWords k = s.storageWords k := by
    refine hopEffect_sw k hk hw.hop ?_
    exact trancheMintState_sw _ _ _ _
      (fun he => hn (Or.inl (toInner_eq_slot hw he))) (fun he => hn (Or.inr (Or.inl (toInner_eq_map he))))
      (fun he => hn (Or.inr (Or.inr (Or.inl (toInner_eq_map he)))))
  split
  · simp only [ContractState.writeSlot]
    rw [if_neg (fun e => hn (Or.inr (Or.inr (Or.inr (Or.inl (beq_iff_eq.mp e))))))]
    exact h1
  · simp only [ContractState.writeSlot]
    rw [if_neg (fun e => hn (Or.inr (Or.inr (Or.inr (Or.inr (beq_iff_eq.mp e))))))]
    exact h1

theorem updateSplit_frame (s : ContractState) (r : Uint256) (k : StorageKey)
    (hn : k ≠ .slot trancheAPRSplitRatioSlot) : (updateSplitState s r).storageWords k = s.storageWords k := by
  unfold updateSplitState
  split
  · simp [ContractState.writeSlot, hn]
  · rfl


theorem strategyDepositState_sw (e : ContractState) (n : Uint256) (p : StorageKey)
    (hp : ¬ OwnAlias e.thisAddress.toNat p) (hw : WfKey p)
    (h1 : p ≠ .slot 213) (h2 : p ≠ .slot 216) (h3 : p ≠ .slot 103) (h4 : p ≠ .map 101 e.sender)
    (h5 : p ≠ .scoped (e.readAddrSlot 204).toNat (.map 0 e.sender))
    (h6 : p ≠ .scoped (e.readAddrSlot 204).toNat (.map 0 e.thisAddress))
    (h7 : p ≠ .scoped (e.readAddrSlot 204).toNat (.map2 1 e.sender e.thisAddress)) :
    (strategyDepositState e n).storageWords p = e.storageWords p := by
  unfold strategyDepositState
  dsimp only
  have hhop : (hopEffect e (e.readAddrSlot 204) (fun w => erc20TransferFromState w e.sender e.thisAddress n)).storageWords p
      = e.storageWords p := by
    refine hopEffect_sw p hp hw.hop ?_
    exact erc20TransferFromState_sw _ _ _ _ _
      (fun he => h5 (toInner_eq_map he)) (fun he => h6 (toInner_eq_map he))
      (fun he => h7 (toInner_eq_map2 he))
  split
  · have hm : (strategyMint (hopEffect e (e.readAddrSlot 204) (fun w =>
        erc20TransferFromState w e.sender e.thisAddress n)) e.sender n).storageWords p = e.storageWords p := by
      rw [strategyMint_sw _ _ _ _ h3 h4]; exact hhop
    split
    · simp only [ContractState.writeSlot]
      rw [if_neg (by simpa using h2), if_neg (by simpa using h1)]; exact hm
    · simp only [ContractState.writeSlot]
      rw [if_neg (by simpa using h1)]; exact hm
  · split
    · simp only [ContractState.writeSlot]
      rw [if_neg (by simpa using h2), if_neg (by simpa using h1)]
    · simp only [ContractState.writeSlot]
      rw [if_neg (by simpa using h1)]


theorem toInner_not_alias {me cal : Nat} (hmc : me ≠ cal) {k : StorageKey} (hw : WfKey k)
    (hk : ¬ OwnAlias me k) : ¬ OwnAlias cal (toInner me cal k) := by
  rcases k with m | ⟨c, m⟩ | m | m | ⟨m, x⟩ | ⟨m, x⟩ | ⟨m, x, y⟩ | ⟨m, ks, o⟩ | ⟨m, ks⟩ | ⟨c, k'⟩ <;>
    (try rcases k' with m' | ⟨c', m'⟩ | m' | m' | ⟨m', x'⟩ | ⟨m', x'⟩ | ⟨m', x', y'⟩ | ⟨m', ks', o'⟩ | ⟨m', ks'⟩ | ⟨c', k''⟩) <;> (try by_cases hcc : c = cal) <;>
    simp_all [toInner, OwnAlias, WfKey, StorageKey.isPlainNonSlot, eq_comm]

theorem toInner_wf {me cal : Nat} {k : StorageKey} (hw : WfKey k) : WfKey (toInner me cal k) := by
  rcases k with m | ⟨c, m⟩ | m | m | ⟨m, x⟩ | ⟨m, x⟩ | ⟨m, x, y⟩ | ⟨m, ks, o⟩ | ⟨m, ks⟩ | ⟨c, k'⟩ <;>
    (try rcases k' with m' | ⟨c', m'⟩ | m' | m' | ⟨m', x'⟩ | ⟨m', x'⟩ | ⟨m', x', y'⟩ | ⟨m', ks', o'⟩ | ⟨m', ks'⟩ | ⟨c', k''⟩) <;> (try by_cases hcc : c = cal) <;>
    simp_all [toInner, WfKey, StorageKey.isPlainNonSlot]

theorem toInner_eq_scoped {me cal t : Nat} {q k : StorageKey} (hw : WfKey k) (ht : t ≠ me)
    (h : toInner me cal k = .scoped t q) : k = .scoped t q := by
  rcases k with m | ⟨c, m⟩ | m | m | ⟨m, x⟩ | ⟨m, x⟩ | ⟨m, x, y⟩ | ⟨m, ks, o⟩ | ⟨m, ks⟩ | ⟨c, k'⟩ <;>
    (try rcases k' with m' | ⟨c', m'⟩ | m' | m' | ⟨m', x'⟩ | ⟨m', x'⟩ | ⟨m', x', y'⟩ | ⟨m', ks', o'⟩ | ⟨m', ks'⟩ | ⟨c', k''⟩) <;> (try by_cases hcc : c = cal) <;>
    simp_all [toInner, WfKey, StorageKey.isPlainNonSlot]


/-- Scalar slots written by the accounting step (including the shutdown hook of
the epoch variant: `_paused`, `allowBBWithdrawRequest`, `skipDefaultCheck`, and
`pendingManagementFees`). -/
def AccW (k : StorageKey) : Prop :=
  k = .slot unclaimedFeesSlot ∨ k = .slot latestHarvestBlockSlot ∨ k = .slot lastNAVAASlot ∨
  k = .slot lastNAVBBSlot ∨ k = .slot priceAASlot ∨ k = .slot priceBBSlot ∨
  k = .slot pausedSlot ∨ k = .slot allowBBWithdrawRequestSlot ∨ k = .slot skipDefaultCheckSlot ∨
  k = .slot pendingManagementFeesSlot ∨ k = .slot trancheAPRSplitRatioSlot

theorem sdParent_sw (u : ContractState) (k : StorageKey) : (sdParent u).storageWords k = u.storageWords k := rfl

theorem sdEpoch_sw (u : ContractState) (k : StorageKey) (hk : ¬ AccW k) :
    (sdEpoch u).storageWords k = u.storageWords k := by
  simp only [AccW, not_or] at hk
  obtain ⟨-, -, -, -, -, -, h7, h8, h9, -, -⟩ := hk
  unfold sdEpoch
  simp only [ContractState.writeSlot]
  rw [if_neg (by simpa using h9), if_neg (by simpa using h8)]
  split
  · rfl
  · simp [ContractState.writeSlot, h7]

theorem updateAccounting_sw (sd : ContractState → ContractState)
    (hsd : ∀ u k, ¬ AccW k → (sd u).storageWords k = u.storageWords k)
    (s : ContractState) (strat tok : Address) (k : StorageKey) (hk : ¬ AccW k) :
    (updateAccountingState sd s strat tok).storageWords k = s.storageWords k := by
  have hk' := hk
  simp only [AccW, not_or] at hk'
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, -, h10, h11⟩ := hk'
  unfold updateAccountingState
  dsimp only
  simp only [ContractState.writeSlot]
  rw [if_neg (by simpa using h6), if_neg (by simpa using h5)]
  have hn : (uaNavState s strat tok).storageWords k = s.storageWords k := by
    unfold uaNavState uaFeeState managementAccruedState
    simp only [ContractState.writeSlot]
    rw [if_neg (by simpa using h10), if_neg (by simpa using h4), if_neg (by simpa using h3)]
    simp [ContractState.writeSlot, h1, h2, h10]
  have hp : (uaPostSplit s strat tok).storageWords k = s.storageWords k := by
    unfold uaPostSplit uaFullSplitState
    split
    · exact hn
    · split
      · simp only [ContractState.writeSlot]
        rw [if_neg (by simpa using h11)]
        exact hn
      · exact hn
  split
  · rw [hsd _ _ hk]; exact hp
  · exact hn

end ParetoCreditVault.Audit.Verity.Source.Steps
