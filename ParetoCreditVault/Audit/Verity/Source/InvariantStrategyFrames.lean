import ParetoCreditVault.Audit.Verity.Source.InvariantAccounting

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators
section DeploymentClosure
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- A coordinate adapter for deployment token obligations while the strategy
is active. Its fixed addresses are supplied by the input deployment wiring. -/
structure StrategyTokenState (cdo strat tok : Address) (s : ContractState) : Prop where
  active : ActiveTokenConsistency s 101 103
  underlying : TokenConsistency s tok 0 2
  shares : s.storageWords (.map2 102 cdo strat) = ERC20Upgradeable.MAX_UINT256
  forward : ClaimCore.uallow s tok cdo strat = Tokens.ERC20.MAX_UINT256
  reverse : ClaimCore.uallow s tok strat cdo = 0
  initialized : s.readSlot 231 ≠ 0
  this_eq : s.thisAddress = strat
  sender_eq : s.sender = cdo
  cdo_eq : s.readAddrSlot 205 = cdo
  token_eq : s.readAddrSlot 201 = tok
  underlying_eq : s.readAddrSlot 204 = tok
  ne_token : strat.toNat ≠ tok.toNat

structure StrategyTokenFrame (strat tok : Address) (s t : ContractState) : Prop where
  addr : Steps.AddrKeep s t
  parked : KeyAgree (fun c => c = strat.toNat ∨ c = tok.toNat) s t
  allowances : ∀ a b, t.storageWords (.map2 102 a b) = s.storageWords (.map2 102 a b)

def strategyTokenFrm (cdo strat tok : Address) : Frm where
  R := StrategyTokenFrame strat tok
  I := StrategyTokenState cdo strat tok
  refl := fun s => ⟨Steps.AddrKeep.refl s, keyAgree_refl _ s, fun _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h1.addr.trans h2.addr, keyAgree_trans h1.parked h2.parked,
    fun a b => (h2.allowances a b).trans (h1.allowances a b)⟩

theorem strategyTokenFrm_of {cdo strat tok : Address} {s t : ContractState}
    (hi : StrategyTokenState cdo strat tok s) (hf : StrategyTokenFrame strat tok s t)
    (ha : ActiveTokenConsistency t 101 103) (hu : TokenConsistency t tok 0 2)
    (hforward : ClaimCore.uallow t tok cdo strat = Tokens.ERC20.MAX_UINT256)
    (hreverse : ClaimCore.uallow t tok strat cdo = 0) (hflag : t.readSlot 231 ≠ 0) :
    (strategyTokenFrm cdo strat tok).R s t ∧ (strategyTokenFrm cdo strat tok).I t := by
  refine ⟨hf, ha, hu, ?_, hforward, hreverse, hflag, ?_, ?_, ?_, ?_, ?_, hi.ne_token⟩
  · rw [hf.allowances]; exact hi.shares
  · exact hf.addr.this_eq.trans hi.this_eq
  · exact hf.addr.sender_eq.trans hi.sender_eq
  · exact (congrArg wordToAddress (hf.addr.keys (.addr 205) trivial)).trans hi.cdo_eq
  · exact (congrArg wordToAddress (hf.addr.keys (.addr 201) trivial)).trans hi.token_eq
  · exact (congrArg wordToAddress (hf.addr.keys (.addr 204) trivial)).trans hi.underlying_eq

theorem strategyTokenFrm_of_storage {cdo strat tok : Address} {s t : ContractState}
    (hi : StrategyTokenState cdo strat tok s) (hw : t.storageWords = s.storageWords)
    (ht : t.thisAddress = s.thisAddress) (hs : t.sender = s.sender) :
    (strategyTokenFrm cdo strat tok).R s t ∧ (strategyTokenFrm cdo strat tok).I t := by
  have hf : StrategyTokenFrame strat tok s t :=
    ⟨⟨ht, hs, fun _ _ => by rw [hw]⟩, keyAgree_of_storageWords hw, fun _ _ => by rw [hw]⟩
  apply strategyTokenFrm_of hi hf
  · exact activeTokenConsistency_of_storage hi.active (congrFun hw (.slot 103))
      (fun a => congrFun hw (.map 101 a))
  · constructor
    · rw [hw]; exact hi.underlying.balances_le_supply
    · exact (t.storageWords (.contractSlot tok.toNat 2)).isLt
  · change t.storageWords (.scoped tok.toNat (.map2 1 cdo strat)) = _
    rw [hw]; exact hi.forward
  · change t.storageWords (.scoped tok.toNat (.map2 1 strat cdo)) = _
    rw [hw]; exact hi.reverse
  · change t.storageWords (.slot 231) ≠ 0
    rw [hw]; exact hi.initialized

theorem strategyTokenFrm_withCallsRd (cdo strat tok : Address) :
    ∀ s c r, (strategyTokenFrm cdo strat tok).I s →
      (strategyTokenFrm cdo strat tok).R s (withCallsRd s c r) ∧
      (strategyTokenFrm cdo strat tok).I (withCallsRd s c r) := by
  intro s c r hi
  exact strategyTokenFrm_of_storage hi rfl rfl rfl

theorem strategyTokenFrm_withEvent (cdo strat tok : Address) :
    ∀ s e, (strategyTokenFrm cdo strat tok).I s →
      (strategyTokenFrm cdo strat tok).R s (withEvent s e) ∧
      (strategyTokenFrm cdo strat tok).I (withEvent s e) := by
  intro s e hi
  exact strategyTokenFrm_of_storage hi rfl rfl rfl

theorem strategyTokenFrm_viewRet (cdo strat tok : Address) :
    ∀ s t, (strategyTokenFrm cdo strat tok).I s →
      (strategyTokenFrm cdo strat tok).R s (viewRet s t) ∧
      (strategyTokenFrm cdo strat tok).I (viewRet s t) := by
  intro s t hi
  exact strategyTokenFrm_of_storage hi rfl rfl rfl

theorem tokenHop_keyAgree {s t : ContractState} {tok : Address}
    {bal' : Address → Uint256} {allow' : Address → Address → Uint256}
    (hh : ClaimCore.TokenHop s t tok bal' allow') :
    KeyAgree (fun c => c = s.thisAddress.toNat ∨ c = tok.toNat) s t := by
  intro k hk
  cases k <;> simp only [Fixed, not_or] at hk
  all_goals first
    | exact hh.hoc _ _ hk.1 hk.2
    | exact hh.hok _ _ hk.1 hk.2

theorem strategyTokenFrm_of_tokenHop {cdo strat tok : Address} {s t : ContractState}
    {bal' : Address → Uint256} {allow' : Address → Address → Uint256}
    (hi : StrategyTokenState cdo strat tok s) (hh : ClaimCore.TokenHop s t tok bal' allow')
    (hu : TokenConsistency t tok 0 2)
    (hforward : ClaimCore.uallow t tok cdo strat = Tokens.ERC20.MAX_UINT256)
    (hreverse : ClaimCore.uallow t tok strat cdo = 0) :
    (strategyTokenFrm cdo strat tok).R s t ∧ (strategyTokenFrm cdo strat tok).I t := by
  have hp := tokenHop_keyAgree hh
  rw [hi.this_eq] at hp
  have hf : StrategyTokenFrame strat tok s t :=
    ⟨tokenHop_addrKeep hh, hp, fun a b => hh.hplain (.map2 102 a b) rfl⟩
  apply strategyTokenFrm_of hi hf (tokenHop_preserves_activeTokenConsistency hi.active hh) hu hforward hreverse
  · rw [show t.readSlot 231 = s.readSlot 231 from hh.hslot 231]
    exact hi.initialized

theorem strategyTokenFrm_safeTransfer (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._safeTransfer ctx tok dst amount) := by
  intro s v t hi h
  have hne : s.thisAddress.toNat ≠ tok.toNat := by rw [hi.this_eq]; exact hi.ne_token
  have hh := (ClaimCore.safeTransfer_spec hne h).2.2
  apply strategyTokenFrm_of_tokenHop hi hh (safeTransfer_preserves_tokenConsistency hne hi.underlying h)
  · rw [safeTransfer_preserves_allowance hne h]; exact hi.forward
  · rw [safeTransfer_preserves_allowance hne h]; exact hi.reverse

theorem strategyTokenFrm_safeTransferFrom (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (src dst : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._safeTransferFrom ctx tok src dst amount) := by
  intro s v t hi h
  have hne : s.thisAddress.toNat ≠ tok.toNat := by rw [hi.this_eq]; exact hi.ne_token
  have hh := (ClaimCore.safeTransferFrom_spec hne h).2.2.2.2
  apply strategyTokenFrm_of_tokenHop hi hh (safeTransferFrom_preserves_tokenConsistency hne hi.underlying h)
  · exact safeTransferFrom_preserves_extreme_allowance hne (Or.inr rfl) hi.forward h
  · exact safeTransferFrom_preserves_extreme_allowance hne (Or.inl rfl) hi.reverse h


theorem strategyTokenFrame_of_protected {strat tok : Address} {s t : ContractState}
    (hf : StrategyRequestFrame s t) : StrategyTokenFrame strat tok s t := by
  refine ⟨strategyRequestFrame_addrKeep hf, ?_, fun a b => hf.keys (.map2 102 a b) trivial⟩
  intro k hk
  cases k <;> simp only [Fixed] at hk
  all_goals exact hf.keys _ trivial

theorem strategyTokenFrm_of_ownFrame {cdo strat tok : Address} {s t : ContractState}
    (hi : StrategyTokenState cdo strat tok s) (hf : StrategyTokenFrame strat tok s t)
    (ha : ActiveTokenConsistency t 101 103) (hflag : t.readSlot 231 ≠ 0)
    (hc : ∀ c n, t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n))
    (hk : ∀ c k, t.storageWords (.scoped c k) = s.storageWords (.scoped c k)) :
    (strategyTokenFrm cdo strat tok).R s t ∧ (strategyTokenFrm cdo strat tok).I t := by
  apply strategyTokenFrm_of hi hf ha _ _ _ hflag
  · constructor
    · simp_rw [hk]; rw [hc]; exact hi.underlying.balances_le_supply
    · exact (t.storageWords (.contractSlot tok.toNat 2)).isLt
  · change t.storageWords (.scoped tok.toNat (.map2 1 cdo strat)) = _
    rw [hk]; exact hi.forward
  · change t.storageWords (.scoped tok.toNat (.map2 1 strat cdo)) = _
    rw [hk]; exact hi.reverse

theorem strategyTokenFrm_of_tokenEffect {cdo strat tok : Address} {s t : ContractState}
    (hi : StrategyTokenState cdo strat tok s)
    (ht : t.thisAddress = s.thisAddress) (hs : t.sender = s.sender)
    (ha : ActiveTokenConsistency t 101 103)
    (hk : ∀ k, k ≠ .slot 103 → (∀ a, k ≠ .map 101 a) → t.storageWords k = s.storageWords k) :
    (strategyTokenFrm cdo strat tok).R s t ∧ (strategyTokenFrm cdo strat tok).I t := by
  have hf : StrategyRequestFrame s t := by
    refine ⟨ht, hs, fun k hprot => ?_⟩
    apply hk
    · cases k <;> simp [StrategyRequestProtected] at hprot <;> simp
    · intro a; cases k <;> simp [StrategyRequestProtected] at hprot <;> simp
  apply strategyTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf) ha
  · change t.storageWords (.slot 231) ≠ 0
    rw [hk (.slot 231) (by simp) (fun _ => by simp)]
    exact hi.initialized
  · intro c n; exact hf.keys (.contractSlot c n) trivial
  · intro c k; exact hf.keys (.scoped c k) trivial

theorem strategyTokenFrm_mint (cdo strat tok user : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._mint user amount) := by
  intro s v t hi h
  obtain ⟨_, ht, hs, hk⟩ := Steps.strategyMint_success h
  apply strategyTokenFrm_of_tokenEffect hi ht hs (strategy_mint_preserves_activeTokenConsistency hi.active h)
  intro k hslot hmap
  rw [hk]
  simp [hslot, hmap user]

theorem strategyTokenFrm_burn (cdo strat tok user : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._burn user amount) := by
  intro s v t hi h
  obtain ⟨_, _, ht, hs, hk⟩ := Steps.strategyBurn_success h
  apply strategyTokenFrm_of_tokenEffect hi ht hs (strategy_burn_preserves_activeTokenConsistency hi.active h)
  intro k hslot hmap
  rw [hk]
  simp [hslot, hmap user]

theorem strategyTokenFrm_ensureInitialized (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._ensureDefaultRecoveryInitialized ctx) := by
  intro s v t hi h
  obtain ⟨hk, ht, hs⟩ := Steps._ensureDefaultRecoveryInitialized_success h
  apply strategyTokenFrm_of_storage hi _ ht hs
  funext k
  rw [hk]
  simp [Steps.recoveryInitializedWords, hi.initialized]

theorem strategyTokenFrm_writeSlot (cdo strat tok : Address) (n : Nat) (v : Uint256)
    (hn : n ≠ 103) (hflag : n ≠ 231) :
    ∀ s, (strategyTokenFrm cdo strat tok).I s → (strategyTokenFrm cdo strat tok).R s (s.writeSlot n v) ∧
      (strategyTokenFrm cdo strat tok).I (s.writeSlot n v) := by
  intro s hi
  have hf : StrategyRequestFrame s (s.writeSlot n v) := by
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    cases k <;> simp [StrategyRequestProtected] at hk <;> simp [ContractState.writeSlot]
  apply strategyTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf)
  · exact activeTokenConsistency_of_storage hi.active
      (ContractState.readSlot_writeSlot_other s (Ne.symm hn) v)
      (fun a => by simp [ContractState.readMap, ContractState.storageMap, ContractState.writeSlot])
  · rw [ContractState.readSlot_writeSlot_other s (Ne.symm hflag) v]
    exact hi.initialized
  · intro c m; exact hf.keys (.contractSlot c m) trivial
  · intro c k; exact hf.keys (.scoped c k) trivial

theorem strategyTokenFrm_mapState (cdo strat tok : Address) (n : Nat) (a : Address) (v : Uint256)
    (hn : n ≠ 101) :
    ∀ s, (strategyTokenFrm cdo strat tok).I s → (strategyTokenFrm cdo strat tok).R s (mapState s n a v) ∧
      (strategyTokenFrm cdo strat tok).I (mapState s n a v) := by
  intro s hi
  have hf : StrategyRequestFrame s (mapState s n a v) := by
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    cases k <;> simp [StrategyRequestProtected] at hk <;> simp [mapState, ContractState.writeMap]
  apply strategyTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf)
  · exact activeTokenConsistency_of_storage hi.active (mapState_readSlot s n a v 103)
      (fun u => by simp [ContractState.readMap, ContractState.storageMap, mapState, ContractState.writeMap, Ne.symm hn])
  · rw [mapState_readSlot]; exact hi.initialized
  · intro c m; exact hf.keys (.contractSlot c m) trivial
  · intro c k; exact hf.keys (.scoped c k) trivial

theorem strategyTokenFrm_writeMapChain (cdo strat tok : Address) :
    ∀ s n ks o v, (strategyTokenFrm cdo strat tok).I s →
      (strategyTokenFrm cdo strat tok).R s (s.writeMapChain n ks o v) ∧
      (strategyTokenFrm cdo strat tok).I (s.writeMapChain n ks o v) := by
  intro s n ks o v hi
  have hf : StrategyRequestFrame s (s.writeMapChain n ks o v) := by
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    cases k <;> simp [StrategyRequestProtected] at hk <;> simp [ContractState.writeMapChain]
  apply strategyTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf)
  · apply activeTokenConsistency_of_storage hi.active
    · simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapChain]
    · intro a; simp [ContractState.readMap, ContractState.storageMap, ContractState.writeMapChain]
  · simpa only [show (s.writeMapChain n ks o v).readSlot 231 = s.readSlot 231 from by
      simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapChain]] using hi.initialized
  · intro c m; exact hf.keys (.contractSlot c m) trivial
  · intro c k; exact hf.keys (.scoped c k) trivial

theorem strategyTokenFrm_writeMapUint (cdo strat tok : Address) (n : Nat) (k v : Uint256) :
    ∀ s, (strategyTokenFrm cdo strat tok).I s →
      (strategyTokenFrm cdo strat tok).R s (s.writeMapUint n k v) ∧
      (strategyTokenFrm cdo strat tok).I (s.writeMapUint n k v) := by
  intro s hi
  have hf : StrategyRequestFrame s (s.writeMapUint n k v) := by
    refine ⟨rfl, rfl, fun key hk => ?_⟩
    cases key <;> simp [StrategyRequestProtected] at hk <;> simp [ContractState.writeMapUint]
  apply strategyTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf)
  · apply activeTokenConsistency_of_storage hi.active
    · simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapUint]
    · intro a; simp [ContractState.readMap, ContractState.storageMap, ContractState.writeMapUint]
  · simpa only [show (s.writeMapUint n k v).readSlot 231 = s.readSlot 231 from by
      simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapUint]] using hi.initialized
  · intro c m; exact hf.keys (.contractSlot c m) trivial
  · intro c key; exact hf.keys (.scoped c key) trivial


theorem enterHop_contractSlot_other (s : ContractState) (caller callee : Address)
    (c n : Nat) (hc : c ≠ caller.toNat) (_hd : c ≠ callee.toNat) :
    (s.enterHop caller callee).storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
  simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hc]

theorem enterHop_scoped_other (s : ContractState) (caller callee : Address)
    (c : Nat) (k : StorageKey) (hc : c ≠ caller.toNat) (_hd : c ≠ callee.toNat) :
    (s.enterHop caller callee).storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
  simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hc]

theorem exitHop_contractSlot_other_word (s t : ContractState) (caller callee : Address)
    (c n : Nat) (_hc : c ≠ caller.toNat) (hd : c ≠ callee.toNat) :
    (s.exitHop t caller callee).storageWords (.contractSlot c n) = t.storageWords (.contractSlot c n) := by
  simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hd]

theorem exitHop_scoped_other_word (s t : ContractState) (caller callee : Address)
    (c : Nat) (k : StorageKey) (_hc : c ≠ caller.toNat) (hd : c ≠ callee.toNat) :
    (s.exitHop t caller callee).storageWords (.scoped c k) = t.storageWords (.scoped c k) := by
  simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hd]

theorem tokenConsistency_enterHop_other {s : ContractState} {caller callee tok : Address}
    {balancesSlot supplySlot : Nat}
    (hc : tok.toNat ≠ caller.toNat) (hd : tok.toNat ≠ callee.toNat)
    (hi : TokenConsistency s tok balancesSlot supplySlot) :
    TokenConsistency (s.enterHop caller callee) tok balancesSlot supplySlot := by
  constructor
  · have hb (u : Fin (2 ^ 160)) := enterHop_scoped_other s caller callee tok.toNat
      (.map balancesSlot (Core.Address.ofNat u.val)) hc hd
    simp_rw [hb]
    rw [enterHop_contractSlot_other s caller callee tok.toNat supplySlot hc hd]
    exact hi.balances_le_supply
  · exact ((s.enterHop caller callee).storageWords (.contractSlot tok.toNat supplySlot)).isLt

/-- No additional state assumption: deployment wiring and the generated
enterHop operation establish the strategy coordinate adapter. -/
theorem strategyTokenState_enter {s : ContractState} (hi : DeployState s) :
    StrategyTokenState s.thisAddress (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) := by
  have huc := Steps.natne hi.deployment.cdo.ne_tok.symm
  have hus := Steps.natne hi.deployment.cdo.strat_ne_tok.symm
  refine ⟨tokenConsistency_enterHop hi.strategy,
    tokenConsistency_enterHop_other huc hus hi.underlying, ?_, ?_, ?_, ?_, rfl, rfl,
    ?_, ?_, ?_, Steps.natne hi.deployment.cdo.strat_ne_tok⟩
  · rw [ClaimCore.enterHop_plainNonSlot s s.thisAddress (strategyOf s) (.map2 102 s.thisAddress (strategyOf s)) rfl]
    exact hi.allowances.shares_to_strategy
  · change (s.enterHop s.thisAddress (strategyOf s)).storageWords
      (.scoped (tokenOf s).toNat (.map2 1 s.thisAddress (strategyOf s))) = _
    rw [enterHop_scoped_other s _ _ _ _ huc hus]
    exact hi.allowances.underlying_to_strategy
  · change (s.enterHop s.thisAddress (strategyOf s)).storageWords
      (.scoped (tokenOf s).toNat (.map2 1 (strategyOf s) s.thisAddress)) = _
    rw [enterHop_scoped_other s _ _ _ _ huc hus]
    exact hi.allowances.no_reverse_underlying
  · change (s.enterHop s.thisAddress (strategyOf s)).storageWords (.slot 231) ≠ 0
    rw [ClaimCore.enterHop_slot]
    exact hi.initialized
  · exact hi.deployment.cdo.strat_cdo
  · exact hi.deployment.strategy_token
  · exact hi.deployment.cdo.strat_tok

theorem strategyToken_exit_callerSlot {s t : ContractState}
    (hi : DeployState s)
    (hf : StrategyTokenFrame (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) t) (n : Nat) :
    (s.exitHop t s.thisAddress (strategyOf s)).readSlot n = s.readSlot n := by
  have he := hf.parked (.contractSlot s.thisAddress.toNat n)
    (by simpa only [Fixed, not_or] using
      And.intro (Steps.natne hi.deployment.cdo.ne_strat) (Steps.natne hi.deployment.cdo.ne_tok))
  change (s.exitHop t s.thisAddress (strategyOf s)).storageWords (.slot n) = s.storageWords (.slot n)
  simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords] at he ⊢
  rw [he]
  simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]

/-- Restore the caller's world after any composed strategy body preserving
its coordinate adapter and frame. The public lemmas supply these from the
actual generated execution; they are not deployment assumptions. -/
theorem deployState_of_strategyToken_exit {s t : ContractState}
    (hi : DeployState s)
    (hf : StrategyTokenFrame (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) t)
    (ht : StrategyTokenState s.thisAddress (strategyOf s) (tokenOf s) t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  let e := s.exitHop t s.thisAddress (strategyOf s)
  have hne := Steps.natne hi.deployment.cdo.ne_strat
  have huc := Steps.natne hi.deployment.cdo.ne_tok.symm
  have hus := Steps.natne hi.deployment.cdo.strat_ne_tok.symm
  have ha : Steps.AddrKeep s e := by
    have hh := Steps.AddrKeep.hop (f := fun _ => t) hne hf.addr
    exact ⟨rfl, rfl, hh.keys⟩
  have hst : strategyOf e = strategyOf s := congrArg wordToAddress (ha.keys (.addr 212) trivial)
  have htok : tokenOf e = tokenOf s := congrArg wordToAddress
    (ha.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  have hct (n : Nat) := exitHop_contractSlot_other_word s t s.thisAddress (strategyOf s) (tokenOf s).toNat n huc hus
  have hcb (k : StorageKey) := exitHop_scoped_other_word s t s.thisAddress (strategyOf s) (tokenOf s).toNat k huc hus
  refine ⟨deployment_of_keep hi.deployment ha (strategyToken_exit_callerSlot hi hf _), ?_, ?_, ?_, ?_⟩
  · rw [htok]
    constructor
    · have hb (u : Fin (2 ^ 160)) : e.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val))) = t.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val))) := hcb (.map 0 (Core.Address.ofNat u.val))
      change (∑ u : Fin (2 ^ 160), (e.storageWords (.scoped (tokenOf s).toNat
        (.map 0 (Core.Address.ofNat u.val)))).val) ≤ (e.storageWords (.contractSlot (tokenOf s).toNat 2)).val
      simp_rw [hb]
      rw [hct 2]
      exact ht.underlying.balances_le_supply
    · exact (e.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
  · rw [hst]; exact tokenConsistency_exitHop hne ht.active
  · unfold RecoveryInitialized
    rw [hst]
    change e.storageWords (.contractSlot (strategyOf s).toNat 231) ≠ 0
    rw [ClaimCore.exitHop_contractSlot_callee s t _ _ hne]
    exact ht.initialized
  · constructor
    · rw [htok, hst, ha.this_eq]
      change e.storageWords (.scoped (tokenOf s).toNat (.map2 1 s.thisAddress (strategyOf s))) = _
      rw [hcb]; exact ht.forward
    · rw [hst, ha.this_eq]
      change e.storageWords (.scoped (strategyOf s).toNat (.map2 102 s.thisAddress (strategyOf s))) = _
      rw [ClaimCore.exitHop_scoped_callee s t _ _ hne _ rfl]
      exact ht.shares
    · rw [htok, hst, ha.this_eq]
      change e.storageWords (.scoped (tokenOf s).toNat (.map2 1 (strategyOf s) s.thisAddress)) = _
      rw [hcb]; exact ht.reverse


theorem strategyTokenFrm_safeTransferFrom_read (cdo strat tok token src dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, StrategyTokenState cdo strat tok s ∧ token = s.readAddrSlot 204) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._safeTransferFrom ctx token src dst amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.underlying_eq]
  exact strategyTokenFrm_safeTransferFrom _ _ _ _ _ _ _

theorem strategyTokenFrm_safeTransfer_read (cdo strat tok token dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, StrategyTokenState cdo strat tok s ∧ token = s.readAddrSlot 204) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._safeTransfer ctx token dst amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.underlying_eq]
  exact strategyTokenFrm_safeTransfer _ _ _ _ _ _

theorem strategyTokenFrm_deposit (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.deposit ctx amount) := by
  simp only [IdleCreditVault.deposit, IdleCreditVault._onlyIdleCDO, IdleCreditVault._cdoIsEpochRunning]
  repeat' (first
    | exact strategyTokenFrm_mint _ _ _ _ _
    | (apply strategyTokenFrm_safeTransferFrom_read; assumption)
    | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_mintStrategyTokens (cdo strat tok : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.mintStrategyTokens amount) := by
  simp only [IdleCreditVault.mintStrategyTokens, IdleCreditVault._onlyIdleCDO]
  repeat' (first | exact strategyTokenFrm_mint _ _ _ _ _ | hoare_step)

theorem strategyTokenFrm_burnStrategyTokens (cdo strat tok : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.burnStrategyTokens amount) := by
  simp only [IdleCreditVault.burnStrategyTokens, IdleCreditVault._onlyIdleCDO]
  repeat' (first | exact strategyTokenFrm_burn _ _ _ _ _ | hoare_step)

/-- A successful generated strategy deposit preserves the complete deployment
predicate, including both token worlds and deployed allowances. -/
theorem strategy_deposit_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} (hi : DeployState s)
    (h : IdleCreditVault.deposit ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_deposit s.thisAddress (strategyOf s) (tokenOf s) ctx amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem mintStrategyTokens_preserves_DeployState {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : DeployState s)
    (h : IdleCreditVault.mintStrategyTokens amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_mintStrategyTokens s.thisAddress (strategyOf s) (tokenOf s) amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem burnStrategyTokens_preserves_DeployState {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : DeployState s)
    (h : IdleCreditVault.burnStrategyTokens amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_burnStrategyTokens s.thisAddress (strategyOf s) (tokenOf s) amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht



set_option maxRecDepth 65536

theorem strategyTokenFrm_transferFundedClaim (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._transferFundedClaim ctx user amount) := by
  simp -zeta only [IdleCreditVault._transferFundedClaim, IdleCreditVault._erc20BalanceOf]
  repeat' (first
    | (apply strategyTokenFrm_safeTransfer_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_viewRet _ _ _

theorem strategyTokenFrm_transferDefaultRecovery (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._transferDefaultRecovery ctx user amount) := by
  simp -zeta only [IdleCreditVault._transferDefaultRecovery]
  repeat' (first
    | (apply strategyTokenFrm_safeTransfer_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem strategyTokenFrm_settleApr0 (cdo strat tok : Address) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._settleApr0 user) := by
  simp -zeta only [IdleCreditVault._settleApr0, IdleCreditVault.structMember, IdleCreditVault.setStructMember]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeMapChain _ _ _

theorem strategyTokenFrm_withdrawClaimAmountsForEpoch (cdo strat tok : Address) (user : Address) (epoch : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._withdrawClaimAmountsForEpoch user epoch) := by
  simp -zeta only [IdleCreditVault._withdrawClaimAmountsForEpoch, IdleCreditVault.structMember]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_clearWithdrawClaimForEpoch (cdo strat tok : Address) (user : Address) (epoch : Uint256) (clearing : Bool) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._clearWithdrawClaimForEpoch user epoch clearing) := by
  simp -zeta only [IdleCreditVault._clearWithdrawClaimForEpoch, IdleCreditVault.structMember, IdleCreditVault.setStructMember]
  repeat' (first
    | exact strategyTokenFrm_withdrawClaimAmountsForEpoch _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)
    | exact strategyTokenFrm_writeMapChain _ _ _

theorem strategyTokenFrm_claimPostDefaultWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._claimPostDefaultWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimPostDefaultWithdrawRequest]
  repeat' (first
    | exact strategyTokenFrm_transferDefaultRecovery _ _ _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)

theorem strategyTokenFrm_claimDefaultedWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._claimDefaultedWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimDefaultedWithdrawRequest]
  repeat' (first
    | exact strategyTokenFrm_transferDefaultRecovery _ _ _ _ _ _
    | exact strategyTokenFrm_clearWithdrawClaimForEpoch _ _ _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem strategyTokenFrm_claimLossAdjustedWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._claimLossAdjustedWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimLossAdjustedWithdrawRequest]
  repeat' (first
    | exact strategyTokenFrm_transferFundedClaim _ _ _ _ _ _
    | exact strategyTokenFrm_clearWithdrawClaimForEpoch _ _ _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_claimFundedWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._claimFundedWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimFundedWithdrawRequest, IdleCreditVault._cdoEpochEndDate, IdleCreditVault.structMember, IdleCreditVault.setStructMember]
  repeat' (first
    | exact strategyTokenFrm_transferFundedClaim _ _ _ _ _ _
    | exact strategyTokenFrm_settleApr0 _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)
    | exact strategyTokenFrm_writeMapChain _ _ _
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_claimDefaultedInstantWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimDefaultedInstantWithdrawRequest]
  repeat' (first
    | exact strategyTokenFrm_transferDefaultRecovery _ _ _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)
    | exact strategyTokenFrm_writeMapChain _ _ _
    | exact strategyTokenFrm_writeMapUint _ _ _ _ _ _

theorem strategyTokenFrm_claimWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.claimWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault.claimWithdrawRequest, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | exact strategyTokenFrm_claimPostDefaultWithdrawRequest _ _ _ _ _
    | exact strategyTokenFrm_claimDefaultedWithdrawRequest _ _ _ _ _
    | exact strategyTokenFrm_claimLossAdjustedWithdrawRequest _ _ _ _ _
    | exact strategyTokenFrm_claimFundedWithdrawRequest _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_claimInstantWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.claimInstantWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault.claimInstantWithdrawRequest, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | exact strategyTokenFrm_transferFundedClaim _ _ _ _ _ _
    | exact strategyTokenFrm_claimDefaultedInstantWithdrawRequest _ _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)

theorem strategyTokenFrm_collectInstantWithdrawFunds (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.collectInstantWithdrawFunds ctx amount) := by
  simp -zeta only [IdleCreditVault.collectInstantWithdrawFunds, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | (apply strategyTokenFrm_safeTransferFrom_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)


theorem strategy_claimWithdrawRequest_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Uint256} (hi : DeployState s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem strategy_claimInstantWithdrawRequest_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Unit} (hi : DeployState s)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_claimInstantWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem strategy_collectInstantWithdrawFunds_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit} (hi : DeployState s)
    (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_collectInstantWithdrawFunds s.thisAddress (strategyOf s) (tokenOf s) ctx amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht


/-- Compose an actual generated strategy-body Hoare proof into the CDO frame.
The coordinate adapter is established from the incoming deployment predicate. -/
theorem cdoDeployFrm_strategyHop {α : Type} (tok strat : Address) (body : Contract α)
    (hb : ∀ cdo, Hoare (strategyTokenFrm cdo strat tok) body) :
    Hoare (cdoDeployFrm tok strat) (Contract.hopCall strat body) := by
  intro s v t hi h
  have hne : s.thisAddress ≠ strat := by rw [← hi.2.2]; exact hi.1.deployment.cdo.ne_strat
  obtain ⟨u, hu, rfl⟩ := (hopCall_success hne).mp h
  have hs : StrategyTokenState s.thisAddress strat tok (s.enterHop s.thisAddress strat) := by
    simpa only [hi.2.1, hi.2.2] using strategyTokenState_enter hi.1
  obtain ⟨hf, ht⟩ := hb s.thisAddress _ _ _ hs hu
  have ha : Steps.AddrKeep s (s.exitHop u s.thisAddress strat) := by
    have hh := Steps.AddrKeep.hop (f := fun _ => u) (Steps.natne hne) hf.addr
    exact ⟨rfl, rfl, hh.keys⟩
  apply cdoDeployFrm_of hi ha
  rw [← hi.2.2]
  apply deployState_of_strategyToken_exit hi.1
  · simpa only [strategyTokenFrm, hi.2.1, hi.2.2] using hf
  · simpa only [strategyTokenFrm, hi.2.1, hi.2.2] using ht


theorem cdoDeployFrm_claimWithdrawRequest (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant.claimWithdrawRequest ctx) := by
  simp -zeta only [IdleCDOEpochVariant.claimWithdrawRequest, IdleCDOEpochVariant._strategyClaimWithdrawRequest]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := (by assumption : ∃ s,
    (cdoDeployFrm tok strat).I s ∧ _ = s.readAddrSlot 212)
  rw [he, show s.readAddrSlot 212 = strat from hi.2.2]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_claimWithdrawRequest cdo strat tok ctx _)

/-- Every successful generated CDO claimWithdrawRequest preserves all deployment components. -/
theorem cdo_claimWithdrawRequest_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : DeployState s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : DeployState t := by
  exact (cdoDeployFrm_claimWithdrawRequest (tokenOf s) (strategyOf s) ctx _ _ _ ⟨hi, rfl, rfl⟩ h).2.1

theorem cdoDeployFrm_claimInstantWithdrawRequest (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant.claimInstantWithdrawRequest ctx) := by
  simp -zeta only [IdleCDOEpochVariant.claimInstantWithdrawRequest, IdleCDOEpochVariant._strategyClaimInstantWithdrawRequest,
    IdleCDOEpochVariant._checkNotAllowed]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := (by assumption : ∃ s,
    (cdoDeployFrm tok strat).I s ∧ _ = s.readAddrSlot 212)
  rw [he, show s.readAddrSlot 212 = strat from hi.2.2]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_claimInstantWithdrawRequest cdo strat tok ctx _)

/-- Every successful generated CDO claimInstantWithdrawRequest preserves all deployment components. -/
theorem cdo_claimInstantWithdrawRequest_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : DeployState s)
    (h : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) : DeployState t := by
  exact (cdoDeployFrm_claimInstantWithdrawRequest (tokenOf s) (strategyOf s) ctx _ _ _ ⟨hi, rfl, rfl⟩ h).2.1


theorem strategyTokenFrm_safeTransfer_read_token (cdo strat tok token dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, StrategyTokenState cdo strat tok s ∧ token = s.readAddrSlot 201) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._safeTransfer ctx token dst amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.token_eq]
  exact strategyTokenFrm_safeTransfer _ _ _ _ _ _

theorem strategyTokenFrm_defaultPrefundedInstantReserve (cdo strat tok : Address)  :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._defaultPrefundedInstantReserve) := by
  simp -zeta only [IdleCreditVault._defaultPrefundedInstantReserve]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_defaultActiveInterestBasis (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (cdoAddr : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._defaultActiveInterestBasis ctx cdoAddr) := by
  simp -zeta only [IdleCreditVault._defaultActiveInterestBasis, IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoFee]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_defaultBBBasis (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (cdoAddr : Address) (activeBalance activeInterest : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._defaultBBBasis ctx cdoAddr activeBalance activeInterest) := by
  simp -zeta only [IdleCreditVault._defaultBBBasis, IdleCreditVault._cdoLastNAVAA, IdleCreditVault._cdoLastNAVBB, IdleCreditVault._cdoTrancheAPRSplitRatio]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_defaultPendingClaimBasis (cdo strat tok : Address)  :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.defaultPendingClaimBasis) := by
  simp -zeta only [IdleCreditVault.defaultPendingClaimBasis]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_finalizeDefaultRecovery (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (recovered : Uint256) (src : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.finalizeDefaultRecovery ctx recovered src) := by
  simp -zeta only [IdleCreditVault.finalizeDefaultRecovery, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._cdoDefaulted, IdleCreditVault._cdoGetContractValue]
  repeat' (first
    | exact strategyTokenFrm_ensureInitialized _ _ _ _
    | exact strategyTokenFrm_defaultPrefundedInstantReserve _ _ _
    | exact strategyTokenFrm_defaultActiveInterestBasis _ _ _ _ _
    | exact strategyTokenFrm_defaultBBBasis _ _ _ _ _ _ _
    | exact strategyTokenFrm_defaultPendingClaimBasis _ _ _
    | exact strategyTokenFrm_mint _ _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | (apply strategyTokenFrm_safeTransferFrom_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_reserveDefaultRecovery (cdo strat tok : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.reserveDefaultRecovery amount) := by
  simp -zeta only [IdleCreditVault.reserveDefaultRecovery, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem strategyTokenFrm_prepareStopEpochWithApr0Resolved (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (interest : Uint256) (isProg : Bool) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx interest isProg) := by
  simp -zeta only [IdleCreditVault.prepareStopEpochWithApr0Resolved, IdleCreditVault._onlyIdleCDO, IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoGetContractValue, IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoFee]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_writeMapUint _ _ _ _ _ _
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_prepareStopEpochWithApr0 (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (interest : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.prepareStopEpochWithApr0 ctx interest) := by
  simp only [IdleCreditVault.prepareStopEpochWithApr0]
  refine Hoare.bind' (strategyTokenFrm_prepareStopEpochWithApr0Resolved cdo strat tok ctx interest false) ?_
  intro p
  cases p
  hoare_step

theorem strategyTokenFrm_sendInterestAndDeposits (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.sendInterestAndDeposits ctx amount) := by
  simp -zeta only [IdleCreditVault.sendInterestAndDeposits, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | (apply strategyTokenFrm_safeTransfer_read_token; assumption)
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_setApr (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (apr : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._setApr ctx apr) := by
  simp -zeta only [IdleCreditVault._setApr, IdleCreditVault._cdoIsEpochRunning]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_setAprs (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (unscaled apr : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.setAprs ctx unscaled apr) := by
  simp -zeta only [IdleCreditVault.setAprs]
  repeat' (first
    | exact strategyTokenFrm_setApr _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)


theorem strategyTokenFrm_setAprsWithBuffer (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (unscaled duration buffer : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.setAprsWithBuffer ctx unscaled duration buffer) := by
  simp -zeta only [IdleCreditVault.setAprsWithBuffer]
  repeat' (first
    | exact strategyTokenFrm_setApr _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)



theorem strategy_finalizeDefaultRecovery_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {recovered : Uint256} {src : Address} {v : Uint256} (hi : DeployState s)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered src (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_finalizeDefaultRecovery s.thisAddress (strategyOf s) (tokenOf s) ctx recovered src
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem strategy_reserveDefaultRecovery_preserves_DeployState {s t : ContractState}
    {amount : Uint256} {v : Unit} (hi : DeployState s)
    (h : IdleCreditVault.reserveDefaultRecovery amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_reserveDefaultRecovery s.thisAddress (strategyOf s) (tokenOf s) amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem strategy_prepareStopEpochWithApr0_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256} {v : Uint256 × Uint256} (hi : DeployState s)
    (h : IdleCreditVault.prepareStopEpochWithApr0 ctx interest (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_prepareStopEpochWithApr0 s.thisAddress (strategyOf s) (tokenOf s) ctx interest
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem strategy_sendInterestAndDeposits_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit} (hi : DeployState s)
    (h : IdleCreditVault.sendInterestAndDeposits ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_sendInterestAndDeposits s.thisAddress (strategyOf s) (tokenOf s) ctx amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht


theorem strategyTokenFrm_lossRecoveryFinishCps (cdo strat tok : Address) (price : Uint256) (k : Unit → Contract Unit) (hk : Hoare (strategyTokenFrm cdo strat tok) (k ())) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossRecoveryFinishCps price k) := by
  simp -zeta only [Steps.lossRecoveryFinishCps]
  repeat' (first
    | exact hk
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_writeMapUint _ _ _ _ _ _

theorem strategyTokenFrm_lossRecoveryCalcScaledCps (cdo strat tok : Address) (amount scale basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (strategyTokenFrm cdo strat tok) (k ())) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossRecoveryCalcScaledCps amount scale basis k) := by
  simp -zeta only [Steps.lossRecoveryCalcScaledCps]
  repeat' (first
    | exact strategyTokenFrm_lossRecoveryFinishCps _ _ _ _ _ hk
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_lossRecoveryCalcCps (cdo strat tok : Address) (amount basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (strategyTokenFrm cdo strat tok) (k ())) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossRecoveryCalcCps amount basis k) := by
  simp -zeta only [Steps.lossRecoveryCalcCps]
  exact strategyTokenFrm_lossRecoveryCalcScaledCps _ _ _ _ _ _ _ hk

theorem strategyTokenFrm_lossInitializedGuard (cdo strat tok : Address) (body : Contract Unit) (hb : Hoare (strategyTokenFrm cdo strat tok) body) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossInitializedGuard body) := by
  simp -zeta only [Steps.lossInitializedGuard]
  repeat' (first
    | exact hb
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_lossCollectPartialCps (cdo strat tok : Address) (amount basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (strategyTokenFrm cdo strat tok) (k ())) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossCollectPartialCps amount basis k) := by
  simp -zeta only [Steps.lossCollectPartialCps]
  apply strategyTokenFrm_lossInitializedGuard
  exact strategyTokenFrm_lossRecoveryCalcCps _ _ _ _ _ _ hk

theorem strategyTokenFrm_lossCollectRestCps (cdo strat tok : Address) (amount basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (strategyTokenFrm cdo strat tok) (k ())) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossCollectRestCps amount basis k) := by
  simp -zeta only [Steps.lossCollectRestCps]
  repeat' (first
    | exact hk
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem strategyTokenFrm_lossCollectBasisCps (cdo strat tok : Address) (amount basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (strategyTokenFrm cdo strat tok) (k ())) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossCollectBasisCps amount basis k) := by
  simp -zeta only [Steps.lossCollectBasisCps]
  repeat' (first
    | exact strategyTokenFrm_lossCollectPartialCps _ _ _ _ _ _ hk
    | exact strategyTokenFrm_lossCollectRestCps _ _ _ _ _ _ hk
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_lossCollectTransfer (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossCollectTransfer ctx amount) := by
  simp -zeta only [Steps.lossCollectTransfer]
  repeat' (first
    | (apply strategyTokenFrm_safeTransferFrom_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_collectWithdrawFunds (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.collectWithdrawFunds ctx amount) := by
  rw [Steps.lossCollect_cps_segments]
  simp only [IdleCreditVault._onlyIdleCDO]
  repeat' hoare_step
  apply strategyTokenFrm_lossCollectBasisCps
  exact strategyTokenFrm_lossCollectTransfer _ _ _ _ _


theorem strategy_collectWithdrawFunds_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit} (hi : DeployState s)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_collectWithdrawFunds s.thisAddress (strategyOf s) (tokenOf s) ctx amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht




end DeploymentClosure
end ParetoCreditVault.Audit.Verity.Source.Invariant
