import ParetoCreditVault.Audit.Verity.Source.InvFinalizeCheckpoint

/-!
INV-1 track I-c, iteration 3, part (3): `StrategySelfAllowanceZero` frame
for every generated strategy entry that `IdleCreditVault` reaches through the
CDO. Mechanical replay of the merged `strategyTokenFrm` family
(Invariant.lean L3811-L4676) with the state strengthened by the self row
`allowance[strategy][strategy] = 0`; every leaf is the same generated
primitive, and the only two underlying-token primitives
(`_safeTransfer`, `_safeTransferFrom`) keep a zero row.
-/

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

structure SelfTokenState (cdo strat tok : Address) (s : ContractState) : Prop where
  active : ActiveTokenConsistency s 101 103
  underlying : TokenConsistency s tok 0 2
  shares : s.storageWords (.map2 102 cdo strat) = ERC20Upgradeable.MAX_UINT256
  forward : ClaimCore.uallow s tok cdo strat = Tokens.ERC20.MAX_UINT256
  reverse : ClaimCore.uallow s tok strat cdo = 0
  self : ClaimCore.uallow s tok strat strat = 0
  initialized : s.readSlot 231 ≠ 0
  this_eq : s.thisAddress = strat
  sender_eq : s.sender = cdo
  cdo_eq : s.readAddrSlot 205 = cdo
  token_eq : s.readAddrSlot 201 = tok
  underlying_eq : s.readAddrSlot 204 = tok
  ne_token : strat.toNat ≠ tok.toNat

def selfTokenFrm (cdo strat tok : Address) : Frm where
  R := StrategyTokenFrame strat tok
  I := SelfTokenState cdo strat tok
  refl := fun s => ⟨Steps.AddrKeep.refl s, keyAgree_refl _ s, fun _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h1.addr.trans h2.addr, keyAgree_trans h1.parked h2.parked,
    fun a b => (h2.allowances a b).trans (h1.allowances a b)⟩

theorem selfTokenFrm_of {cdo strat tok : Address} {s t : ContractState}
    (hi : SelfTokenState cdo strat tok s) (hf : StrategyTokenFrame strat tok s t)
    (ha : ActiveTokenConsistency t 101 103) (hu : TokenConsistency t tok 0 2)
    (hforward : ClaimCore.uallow t tok cdo strat = Tokens.ERC20.MAX_UINT256)
    (hreverse : ClaimCore.uallow t tok strat cdo = 0)
    (hself : ClaimCore.uallow t tok strat strat = 0) (hflag : t.readSlot 231 ≠ 0) :
    (selfTokenFrm cdo strat tok).R s t ∧ (selfTokenFrm cdo strat tok).I t := by
  refine ⟨hf, ha, hu, ?_, hforward, hreverse, hself, hflag, ?_, ?_, ?_, ?_, ?_, hi.ne_token⟩
  · rw [hf.allowances]; exact hi.shares
  · exact hf.addr.this_eq.trans hi.this_eq
  · exact hf.addr.sender_eq.trans hi.sender_eq
  · exact (congrArg wordToAddress (hf.addr.keys (.addr 205) trivial)).trans hi.cdo_eq
  · exact (congrArg wordToAddress (hf.addr.keys (.addr 201) trivial)).trans hi.token_eq
  · exact (congrArg wordToAddress (hf.addr.keys (.addr 204) trivial)).trans hi.underlying_eq

theorem selfTokenFrm_of_storage {cdo strat tok : Address} {s t : ContractState}
    (hi : SelfTokenState cdo strat tok s) (hw : t.storageWords = s.storageWords)
    (ht : t.thisAddress = s.thisAddress) (hs : t.sender = s.sender) :
    (selfTokenFrm cdo strat tok).R s t ∧ (selfTokenFrm cdo strat tok).I t := by
  have hf : StrategyTokenFrame strat tok s t :=
    ⟨⟨ht, hs, fun _ _ => by rw [hw]⟩, keyAgree_of_storageWords hw, fun _ _ => by rw [hw]⟩
  apply selfTokenFrm_of hi hf
  · exact activeTokenConsistency_of_storage hi.active (congrFun hw (.slot 103))
      (fun a => congrFun hw (.map 101 a))
  · constructor
    · rw [hw]; exact hi.underlying.balances_le_supply
    · exact (t.storageWords (.contractSlot tok.toNat 2)).isLt
  · change t.storageWords (.scoped tok.toNat (.map2 1 cdo strat)) = _
    rw [hw]; exact hi.forward
  · change t.storageWords (.scoped tok.toNat (.map2 1 strat cdo)) = _
    rw [hw]; exact hi.reverse
  · change t.storageWords (.scoped tok.toNat (.map2 1 strat strat)) = _
    rw [hw]; exact hi.self
  · change t.storageWords (.slot 231) ≠ 0
    rw [hw]; exact hi.initialized

theorem selfTokenFrm_withCallsRd (cdo strat tok : Address) :
    ∀ s c r, (selfTokenFrm cdo strat tok).I s →
      (selfTokenFrm cdo strat tok).R s (withCallsRd s c r) ∧
      (selfTokenFrm cdo strat tok).I (withCallsRd s c r) := by
  intro s c r hi
  exact selfTokenFrm_of_storage hi rfl rfl rfl

theorem selfTokenFrm_withEvent (cdo strat tok : Address) :
    ∀ s e, (selfTokenFrm cdo strat tok).I s →
      (selfTokenFrm cdo strat tok).R s (withEvent s e) ∧
      (selfTokenFrm cdo strat tok).I (withEvent s e) := by
  intro s e hi
  exact selfTokenFrm_of_storage hi rfl rfl rfl

theorem selfTokenFrm_viewRet (cdo strat tok : Address) :
    ∀ s t, (selfTokenFrm cdo strat tok).I s →
      (selfTokenFrm cdo strat tok).R s (viewRet s t) ∧
      (selfTokenFrm cdo strat tok).I (viewRet s t) := by
  intro s t hi
  exact selfTokenFrm_of_storage hi rfl rfl rfl

theorem selfTokenFrm_of_tokenHop {cdo strat tok : Address} {s t : ContractState}
    {bal' : Address → Uint256} {allow' : Address → Address → Uint256}
    (hi : SelfTokenState cdo strat tok s) (hh : ClaimCore.TokenHop s t tok bal' allow')
    (hu : TokenConsistency t tok 0 2)
    (hforward : ClaimCore.uallow t tok cdo strat = Tokens.ERC20.MAX_UINT256)
    (hreverse : ClaimCore.uallow t tok strat cdo = 0)
    (hself : ClaimCore.uallow t tok strat strat = 0) :
    (selfTokenFrm cdo strat tok).R s t ∧ (selfTokenFrm cdo strat tok).I t := by
  have hp := tokenHop_keyAgree hh
  rw [hi.this_eq] at hp
  have hf : StrategyTokenFrame strat tok s t :=
    ⟨tokenHop_addrKeep hh, hp, fun a b => hh.hplain (.map2 102 a b) rfl⟩
  apply selfTokenFrm_of hi hf (tokenHop_preserves_activeTokenConsistency hi.active hh) hu hforward hreverse hself
  · rw [show t.readSlot 231 = s.readSlot 231 from hh.hslot 231]
    exact hi.initialized

theorem selfTokenFrm_safeTransfer (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._safeTransfer ctx tok dst amount) := by
  intro s v t hi h
  have hne : s.thisAddress.toNat ≠ tok.toNat := by rw [hi.this_eq]; exact hi.ne_token
  have hh := (ClaimCore.safeTransfer_spec hne h).2.2
  apply selfTokenFrm_of_tokenHop hi hh (safeTransfer_preserves_tokenConsistency hne hi.underlying h)
  · rw [safeTransfer_preserves_allowance hne h]; exact hi.forward
  · rw [safeTransfer_preserves_allowance hne h]; exact hi.reverse
  · rw [safeTransfer_preserves_allowance hne h]; exact hi.self

theorem selfTokenFrm_safeTransferFrom (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (src dst : Address) (amount : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._safeTransferFrom ctx tok src dst amount) := by
  intro s v t hi h
  have hne : s.thisAddress.toNat ≠ tok.toNat := by rw [hi.this_eq]; exact hi.ne_token
  have hh := (ClaimCore.safeTransferFrom_spec hne h).2.2.2.2
  apply selfTokenFrm_of_tokenHop hi hh (safeTransferFrom_preserves_tokenConsistency hne hi.underlying h)
  · exact safeTransferFrom_preserves_extreme_allowance hne (Or.inr rfl) hi.forward h
  · exact safeTransferFrom_preserves_extreme_allowance hne (Or.inl rfl) hi.reverse h
  · exact safeTransferFrom_preserves_extreme_allowance hne (Or.inl rfl) hi.self h

theorem selfTokenFrm_of_ownFrame {cdo strat tok : Address} {s t : ContractState}
    (hi : SelfTokenState cdo strat tok s) (hf : StrategyTokenFrame strat tok s t)
    (ha : ActiveTokenConsistency t 101 103) (hflag : t.readSlot 231 ≠ 0)
    (hc : ∀ c n, t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n))
    (hk : ∀ c k, t.storageWords (.scoped c k) = s.storageWords (.scoped c k)) :
    (selfTokenFrm cdo strat tok).R s t ∧ (selfTokenFrm cdo strat tok).I t := by
  apply selfTokenFrm_of hi hf ha _ _ _ _ hflag
  · constructor
    · simp_rw [hk]; rw [hc]; exact hi.underlying.balances_le_supply
    · exact (t.storageWords (.contractSlot tok.toNat 2)).isLt
  · change t.storageWords (.scoped tok.toNat (.map2 1 cdo strat)) = _
    rw [hk]; exact hi.forward
  · change t.storageWords (.scoped tok.toNat (.map2 1 strat cdo)) = _
    rw [hk]; exact hi.reverse
  · change t.storageWords (.scoped tok.toNat (.map2 1 strat strat)) = _
    rw [hk]; exact hi.self

theorem selfTokenFrm_of_tokenEffect {cdo strat tok : Address} {s t : ContractState}
    (hi : SelfTokenState cdo strat tok s)
    (ht : t.thisAddress = s.thisAddress) (hs : t.sender = s.sender)
    (ha : ActiveTokenConsistency t 101 103)
    (hk : ∀ k, k ≠ .slot 103 → (∀ a, k ≠ .map 101 a) → t.storageWords k = s.storageWords k) :
    (selfTokenFrm cdo strat tok).R s t ∧ (selfTokenFrm cdo strat tok).I t := by
  have hf : StrategyRequestFrame s t := by
    refine ⟨ht, hs, fun k hprot => ?_⟩
    apply hk
    · cases k <;> simp [StrategyRequestProtected] at hprot <;> simp
    · intro a; cases k <;> simp [StrategyRequestProtected] at hprot <;> simp
  apply selfTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf) ha
  · change t.storageWords (.slot 231) ≠ 0
    rw [hk (.slot 231) (by simp) (fun _ => by simp)]
    exact hi.initialized
  · intro c n; exact hf.keys (.contractSlot c n) trivial
  · intro c k; exact hf.keys (.scoped c k) trivial

theorem selfTokenFrm_mint (cdo strat tok user : Address) (amount : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._mint user amount) := by
  intro s v t hi h
  obtain ⟨_, ht, hs, hk⟩ := Steps.strategyMint_success h
  apply selfTokenFrm_of_tokenEffect hi ht hs (strategy_mint_preserves_activeTokenConsistency hi.active h)
  intro k hslot hmap
  rw [hk]
  simp [hslot, hmap user]

theorem selfTokenFrm_burn (cdo strat tok user : Address) (amount : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._burn user amount) := by
  intro s v t hi h
  obtain ⟨_, _, ht, hs, hk⟩ := Steps.strategyBurn_success h
  apply selfTokenFrm_of_tokenEffect hi ht hs (strategy_burn_preserves_activeTokenConsistency hi.active h)
  intro k hslot hmap
  rw [hk]
  simp [hslot, hmap user]

theorem selfTokenFrm_ensureInitialized (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._ensureDefaultRecoveryInitialized ctx) := by
  intro s v t hi h
  obtain ⟨hk, ht, hs⟩ := Steps._ensureDefaultRecoveryInitialized_success h
  apply selfTokenFrm_of_storage hi _ ht hs
  funext k
  rw [hk]
  simp [Steps.recoveryInitializedWords, hi.initialized]

theorem selfTokenFrm_writeSlot (cdo strat tok : Address) (n : Nat) (v : Uint256)
    (hn : n ≠ 103) (hflag : n ≠ 231) :
    ∀ s, (selfTokenFrm cdo strat tok).I s → (selfTokenFrm cdo strat tok).R s (s.writeSlot n v) ∧
      (selfTokenFrm cdo strat tok).I (s.writeSlot n v) := by
  intro s hi
  have hf : StrategyRequestFrame s (s.writeSlot n v) := by
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    cases k <;> simp [StrategyRequestProtected] at hk <;> simp [ContractState.writeSlot]
  apply selfTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf)
  · exact activeTokenConsistency_of_storage hi.active
      (ContractState.readSlot_writeSlot_other s (Ne.symm hn) v)
      (fun a => by simp [ContractState.readMap, ContractState.storageMap, ContractState.writeSlot])
  · rw [ContractState.readSlot_writeSlot_other s (Ne.symm hflag) v]
    exact hi.initialized
  · intro c m; exact hf.keys (.contractSlot c m) trivial
  · intro c k; exact hf.keys (.scoped c k) trivial

theorem selfTokenFrm_mapState (cdo strat tok : Address) (n : Nat) (a : Address) (v : Uint256)
    (hn : n ≠ 101) :
    ∀ s, (selfTokenFrm cdo strat tok).I s → (selfTokenFrm cdo strat tok).R s (mapState s n a v) ∧
      (selfTokenFrm cdo strat tok).I (mapState s n a v) := by
  intro s hi
  have hf : StrategyRequestFrame s (mapState s n a v) := by
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    cases k <;> simp [StrategyRequestProtected] at hk <;> simp [mapState, ContractState.writeMap]
  apply selfTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf)
  · exact activeTokenConsistency_of_storage hi.active (mapState_readSlot s n a v 103)
      (fun u => by simp [ContractState.readMap, ContractState.storageMap, mapState, ContractState.writeMap, Ne.symm hn])
  · rw [mapState_readSlot]; exact hi.initialized
  · intro c m; exact hf.keys (.contractSlot c m) trivial
  · intro c k; exact hf.keys (.scoped c k) trivial

theorem selfTokenFrm_writeMapChain (cdo strat tok : Address) :
    ∀ s n ks o v, (selfTokenFrm cdo strat tok).I s →
      (selfTokenFrm cdo strat tok).R s (s.writeMapChain n ks o v) ∧
      (selfTokenFrm cdo strat tok).I (s.writeMapChain n ks o v) := by
  intro s n ks o v hi
  have hf : StrategyRequestFrame s (s.writeMapChain n ks o v) := by
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    cases k <;> simp [StrategyRequestProtected] at hk <;> simp [ContractState.writeMapChain]
  apply selfTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf)
  · apply activeTokenConsistency_of_storage hi.active
    · simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapChain]
    · intro a; simp [ContractState.readMap, ContractState.storageMap, ContractState.writeMapChain]
  · simpa only [show (s.writeMapChain n ks o v).readSlot 231 = s.readSlot 231 from by
      simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapChain]] using hi.initialized
  · intro c m; exact hf.keys (.contractSlot c m) trivial
  · intro c k; exact hf.keys (.scoped c k) trivial

theorem selfTokenFrm_writeMapUint (cdo strat tok : Address) (n : Nat) (k v : Uint256) :
    ∀ s, (selfTokenFrm cdo strat tok).I s →
      (selfTokenFrm cdo strat tok).R s (s.writeMapUint n k v) ∧
      (selfTokenFrm cdo strat tok).I (s.writeMapUint n k v) := by
  intro s hi
  have hf : StrategyRequestFrame s (s.writeMapUint n k v) := by
    refine ⟨rfl, rfl, fun key hk => ?_⟩
    cases key <;> simp [StrategyRequestProtected] at hk <;> simp [ContractState.writeMapUint]
  apply selfTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf)
  · apply activeTokenConsistency_of_storage hi.active
    · simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapUint]
    · intro a; simp [ContractState.readMap, ContractState.storageMap, ContractState.writeMapUint]
  · simpa only [show (s.writeMapUint n k v).readSlot 231 = s.readSlot 231 from by
      simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapUint]] using hi.initialized
  · intro c m; exact hf.keys (.contractSlot c m) trivial
  · intro c key; exact hf.keys (.scoped c key) trivial

theorem selfTokenFrm_safeTransferFrom_read (cdo strat tok token src dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, SelfTokenState cdo strat tok s ∧ token = s.readAddrSlot 204) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._safeTransferFrom ctx token src dst amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.underlying_eq]
  exact selfTokenFrm_safeTransferFrom _ _ _ _ _ _ _

theorem selfTokenFrm_safeTransfer_read (cdo strat tok token dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, SelfTokenState cdo strat tok s ∧ token = s.readAddrSlot 204) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._safeTransfer ctx token dst amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.underlying_eq]
  exact selfTokenFrm_safeTransfer _ _ _ _ _ _

theorem selfTokenFrm_deposit (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.deposit ctx amount) := by
  simp only [IdleCreditVault.deposit, IdleCreditVault._onlyIdleCDO, IdleCreditVault._cdoIsEpochRunning]
  repeat' (first
    | exact selfTokenFrm_mint _ _ _ _ _
    | (apply selfTokenFrm_safeTransferFrom_read; assumption)
    | hoare_step)
  all_goals first
    | exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact selfTokenFrm_withCallsRd _ _ _

theorem selfTokenFrm_mintStrategyTokens (cdo strat tok : Address) (amount : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.mintStrategyTokens amount) := by
  simp only [IdleCreditVault.mintStrategyTokens, IdleCreditVault._onlyIdleCDO]
  repeat' (first | exact selfTokenFrm_mint _ _ _ _ _ | hoare_step)

theorem selfTokenFrm_burnStrategyTokens (cdo strat tok : Address) (amount : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.burnStrategyTokens amount) := by
  simp only [IdleCreditVault.burnStrategyTokens, IdleCreditVault._onlyIdleCDO]
  repeat' (first | exact selfTokenFrm_burn _ _ _ _ _ | hoare_step)

theorem selfTokenFrm_transferFundedClaim (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) (amount : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._transferFundedClaim ctx user amount) := by
  simp -zeta only [IdleCreditVault._transferFundedClaim, IdleCreditVault._erc20BalanceOf]
  repeat' (first
    | (apply selfTokenFrm_safeTransfer_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_viewRet _ _ _

theorem selfTokenFrm_transferDefaultRecovery (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) (amount : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._transferDefaultRecovery ctx user amount) := by
  simp -zeta only [IdleCreditVault._transferDefaultRecovery]
  repeat' (first
    | (apply selfTokenFrm_safeTransfer_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem selfTokenFrm_settleApr0 (cdo strat tok : Address) (user : Address) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._settleApr0 user) := by
  simp -zeta only [IdleCreditVault._settleApr0, IdleCreditVault.structMember, IdleCreditVault.setStructMember]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_writeMapChain _ _ _

theorem selfTokenFrm_withdrawClaimAmountsForEpoch (cdo strat tok : Address) (user : Address) (epoch : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._withdrawClaimAmountsForEpoch user epoch) := by
  simp -zeta only [IdleCreditVault._withdrawClaimAmountsForEpoch, IdleCreditVault.structMember]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)

theorem selfTokenFrm_clearWithdrawClaimForEpoch (cdo strat tok : Address) (user : Address) (epoch : Uint256) (clearing : Bool) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._clearWithdrawClaimForEpoch user epoch clearing) := by
  simp -zeta only [IdleCreditVault._clearWithdrawClaimForEpoch, IdleCreditVault.structMember, IdleCreditVault.setStructMember]
  repeat' (first
    | exact selfTokenFrm_withdrawClaimAmountsForEpoch _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact selfTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)
    | exact selfTokenFrm_writeMapChain _ _ _

theorem selfTokenFrm_claimPostDefaultWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._claimPostDefaultWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimPostDefaultWithdrawRequest]
  repeat' (first
    | exact selfTokenFrm_transferDefaultRecovery _ _ _ _ _ _
    | exact selfTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)

theorem selfTokenFrm_claimDefaultedWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._claimDefaultedWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimDefaultedWithdrawRequest]
  repeat' (first
    | exact selfTokenFrm_transferDefaultRecovery _ _ _ _ _ _
    | exact selfTokenFrm_clearWithdrawClaimForEpoch _ _ _ _ _ _
    | exact selfTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem selfTokenFrm_claimLossAdjustedWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._claimLossAdjustedWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimLossAdjustedWithdrawRequest]
  repeat' (first
    | exact selfTokenFrm_transferFundedClaim _ _ _ _ _ _
    | exact selfTokenFrm_clearWithdrawClaimForEpoch _ _ _ _ _ _
    | exact selfTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)

theorem selfTokenFrm_claimFundedWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._claimFundedWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimFundedWithdrawRequest, IdleCreditVault._cdoEpochEndDate, IdleCreditVault.structMember, IdleCreditVault.setStructMember]
  repeat' (first
    | exact selfTokenFrm_transferFundedClaim _ _ _ _ _ _
    | exact selfTokenFrm_settleApr0 _ _ _ _
    | exact selfTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)
    | exact selfTokenFrm_writeMapChain _ _ _
    | exact selfTokenFrm_withCallsRd _ _ _

theorem selfTokenFrm_claimDefaultedInstantWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimDefaultedInstantWithdrawRequest]
  repeat' (first
    | exact selfTokenFrm_transferDefaultRecovery _ _ _ _ _ _
    | exact selfTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact selfTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)
    | exact selfTokenFrm_writeMapChain _ _ _
    | exact selfTokenFrm_writeMapUint _ _ _ _ _ _

theorem selfTokenFrm_claimWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.claimWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault.claimWithdrawRequest, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | exact selfTokenFrm_claimPostDefaultWithdrawRequest _ _ _ _ _
    | exact selfTokenFrm_claimDefaultedWithdrawRequest _ _ _ _ _
    | exact selfTokenFrm_claimLossAdjustedWithdrawRequest _ _ _ _ _
    | exact selfTokenFrm_claimFundedWithdrawRequest _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)

theorem selfTokenFrm_claimInstantWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.claimInstantWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault.claimInstantWithdrawRequest, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | exact selfTokenFrm_transferFundedClaim _ _ _ _ _ _
    | exact selfTokenFrm_claimDefaultedInstantWithdrawRequest _ _ _ _ _
    | exact selfTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)

theorem selfTokenFrm_collectInstantWithdrawFunds (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.collectInstantWithdrawFunds ctx amount) := by
  simp -zeta only [IdleCreditVault.collectInstantWithdrawFunds, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | (apply selfTokenFrm_safeTransferFrom_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem selfTokenFrm_safeTransfer_read_token (cdo strat tok token dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, SelfTokenState cdo strat tok s ∧ token = s.readAddrSlot 201) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._safeTransfer ctx token dst amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.token_eq]
  exact selfTokenFrm_safeTransfer _ _ _ _ _ _

theorem selfTokenFrm_defaultPrefundedInstantReserve (cdo strat tok : Address)  :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._defaultPrefundedInstantReserve) := by
  simp -zeta only [IdleCreditVault._defaultPrefundedInstantReserve]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)

theorem selfTokenFrm_defaultActiveInterestBasis (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (cdoAddr : Address) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._defaultActiveInterestBasis ctx cdoAddr) := by
  simp -zeta only [IdleCreditVault._defaultActiveInterestBasis, IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoFee]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_withCallsRd _ _ _

theorem selfTokenFrm_defaultBBBasis (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (cdoAddr : Address) (activeBalance activeInterest : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._defaultBBBasis ctx cdoAddr activeBalance activeInterest) := by
  simp -zeta only [IdleCreditVault._defaultBBBasis, IdleCreditVault._cdoLastNAVAA, IdleCreditVault._cdoLastNAVBB, IdleCreditVault._cdoTrancheAPRSplitRatio]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_withCallsRd _ _ _

theorem selfTokenFrm_defaultPendingClaimBasis (cdo strat tok : Address)  :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.defaultPendingClaimBasis) := by
  simp -zeta only [IdleCreditVault.defaultPendingClaimBasis]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)

theorem selfTokenFrm_finalizeDefaultRecovery (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (recovered : Uint256) (src : Address) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.finalizeDefaultRecovery ctx recovered src) := by
  simp -zeta only [IdleCreditVault.finalizeDefaultRecovery, IdleCreditVault._onlyIdleCDO, IdleCreditVault._cdoDefaulted, IdleCreditVault._cdoGetContractValue]
  repeat' (first
    | exact selfTokenFrm_ensureInitialized _ _ _ _
    | exact selfTokenFrm_defaultPrefundedInstantReserve _ _ _
    | exact selfTokenFrm_defaultActiveInterestBasis _ _ _ _ _
    | exact selfTokenFrm_defaultBBBasis _ _ _ _ _ _ _
    | exact selfTokenFrm_defaultPendingClaimBasis _ _ _
    | exact selfTokenFrm_mint _ _ _ _ _
    | exact selfTokenFrm_burn _ _ _ _ _
    | (apply selfTokenFrm_safeTransferFrom_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact selfTokenFrm_withCallsRd _ _ _

theorem selfTokenFrm_reserveDefaultRecovery (cdo strat tok : Address) (amount : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.reserveDefaultRecovery amount) := by
  simp -zeta only [IdleCreditVault.reserveDefaultRecovery, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem selfTokenFrm_prepareStopEpochWithApr0Resolved (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (interest : Uint256) (resolved : Bool) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx interest resolved) := by
  simp -zeta only [IdleCreditVault.prepareStopEpochWithApr0Resolved, IdleCreditVault._onlyIdleCDO, IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoGetContractValue, IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoFee]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact selfTokenFrm_writeMapUint _ _ _ _ _ _
    | exact selfTokenFrm_withCallsRd _ _ _

theorem selfTokenFrm_prepareStopEpochWithApr0 (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (interest : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.prepareStopEpochWithApr0 ctx interest) := by
  simp -zeta only [IdleCreditVault.prepareStopEpochWithApr0]
  repeat' (first
    | exact selfTokenFrm_prepareStopEpochWithApr0Resolved _ _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)

theorem selfTokenFrm_sendInterestAndDeposits (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.sendInterestAndDeposits ctx amount) := by
  simp -zeta only [IdleCreditVault.sendInterestAndDeposits, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | (apply selfTokenFrm_safeTransfer_read_token; assumption)
    | apply_assumption | hoare_jp | hoare_step)

theorem selfTokenFrm_setApr (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (apr : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault._setApr ctx apr) := by
  simp -zeta only [IdleCreditVault._setApr, IdleCreditVault._cdoIsEpochRunning]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact selfTokenFrm_withCallsRd _ _ _

theorem selfTokenFrm_setAprs (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (unscaled apr : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.setAprs ctx unscaled apr) := by
  simp -zeta only [IdleCreditVault.setAprs]
  repeat' (first
    | exact selfTokenFrm_setApr _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem selfTokenFrm_setAprsWithBuffer (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (unscaled duration buffer : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.setAprsWithBuffer ctx unscaled duration buffer) := by
  simp -zeta only [IdleCreditVault.setAprsWithBuffer]
  repeat' (first
    | exact selfTokenFrm_setApr _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem selfTokenFrm_lossRecoveryFinishCps (cdo strat tok : Address) (price : Uint256) (k : Unit → Contract Unit) (hk : Hoare (selfTokenFrm cdo strat tok) (k ())) :
    Hoare (selfTokenFrm cdo strat tok) (Steps.lossRecoveryFinishCps price k) := by
  simp -zeta only [Steps.lossRecoveryFinishCps]
  repeat' (first
    | exact hk
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact selfTokenFrm_writeMapUint _ _ _ _ _ _

theorem selfTokenFrm_lossRecoveryCalcScaledCps (cdo strat tok : Address) (amount scale basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (selfTokenFrm cdo strat tok) (k ())) :
    Hoare (selfTokenFrm cdo strat tok) (Steps.lossRecoveryCalcScaledCps amount scale basis k) := by
  simp -zeta only [Steps.lossRecoveryCalcScaledCps]
  repeat' (first
    | exact selfTokenFrm_lossRecoveryFinishCps _ _ _ _ _ hk
    | apply_assumption | hoare_jp | hoare_step)

theorem selfTokenFrm_lossRecoveryCalcCps (cdo strat tok : Address) (amount basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (selfTokenFrm cdo strat tok) (k ())) :
    Hoare (selfTokenFrm cdo strat tok) (Steps.lossRecoveryCalcCps amount basis k) := by
  simp -zeta only [Steps.lossRecoveryCalcCps]
  exact selfTokenFrm_lossRecoveryCalcScaledCps _ _ _ _ _ _ _ hk

theorem selfTokenFrm_lossInitializedGuard (cdo strat tok : Address) (body : Contract Unit) (hb : Hoare (selfTokenFrm cdo strat tok) body) :
    Hoare (selfTokenFrm cdo strat tok) (Steps.lossInitializedGuard body) := by
  simp -zeta only [Steps.lossInitializedGuard]
  repeat' (first
    | exact hb
    | apply_assumption | hoare_jp | hoare_step)

theorem selfTokenFrm_lossCollectPartialCps (cdo strat tok : Address) (amount basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (selfTokenFrm cdo strat tok) (k ())) :
    Hoare (selfTokenFrm cdo strat tok) (Steps.lossCollectPartialCps amount basis k) := by
  simp -zeta only [Steps.lossCollectPartialCps]
  apply selfTokenFrm_lossInitializedGuard
  exact selfTokenFrm_lossRecoveryCalcCps _ _ _ _ _ _ hk

theorem selfTokenFrm_lossCollectRestCps (cdo strat tok : Address) (amount basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (selfTokenFrm cdo strat tok) (k ())) :
    Hoare (selfTokenFrm cdo strat tok) (Steps.lossCollectRestCps amount basis k) := by
  simp -zeta only [Steps.lossCollectRestCps]
  repeat' (first
    | exact hk
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact selfTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem selfTokenFrm_lossCollectBasisCps (cdo strat tok : Address) (amount basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (selfTokenFrm cdo strat tok) (k ())) :
    Hoare (selfTokenFrm cdo strat tok) (Steps.lossCollectBasisCps amount basis k) := by
  simp -zeta only [Steps.lossCollectBasisCps]
  repeat' (first
    | exact selfTokenFrm_lossCollectPartialCps _ _ _ _ _ _ hk
    | exact selfTokenFrm_lossCollectRestCps _ _ _ _ _ _ hk
    | apply_assumption | hoare_jp | hoare_step)

theorem selfTokenFrm_lossCollectTransfer (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (Steps.lossCollectTransfer ctx amount) := by
  simp -zeta only [Steps.lossCollectTransfer]
  repeat' (first
    | (apply selfTokenFrm_safeTransferFrom_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)

theorem selfTokenFrm_collectWithdrawFunds (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) :
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.collectWithdrawFunds ctx amount) := by
  rw [Steps.lossCollect_cps_segments]
  simp only [IdleCreditVault._onlyIdleCDO]
  repeat' hoare_step
  apply selfTokenFrm_lossCollectBasisCps
  exact selfTokenFrm_lossCollectTransfer _ _ _ _ _

end ParetoCreditVault.Audit.Verity.Source.Invariant
