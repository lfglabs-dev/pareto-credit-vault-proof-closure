import ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault
import ParetoCreditVault.Audit.Common.Exec

/-!
Frame lemmas for the strategy (`IdleCreditVault`) and ERC-20 bodies that the
CDO enters through mutable hops (`Contract.hopCall`), proved with the
structural Hoare rules of `Common/Exec.lean`.

* ERC-20 `transfer` / `transferFrom`: only the token's own mapping channels
  change (`MapOnly`).
* Strategy bodies: started at a strategy whose address and whose two token
  address fields (`token` 201, `underlyingToken` 204) differ from `x`, a
  successful run leaves the PARKED world of contract `x` untouched
  (`KeyAgree (· ≠ x)`), keeps `thisAddress`, and keeps those address fields.
  With `x` the CDO this is exactly the premise of `Exec.hopCall_plain`: the
  CDO's own storage is restored unchanged by the hop.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ParetoCreditVault.Audit.Verity.Source.StepsStrategy

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Strategy

/-! ### ERC-20 bodies -/

def IsMapKey : StorageKey → Prop
  | .map _ _ => True
  | .map2 _ _ _ => True
  | _ => False

/-- Only (plain) mapping keys change, and the executing address is kept. -/
def MapOnly (s t : ContractState) : Prop :=
  (∀ k, ¬ IsMapKey k → t.storageWords k = s.storageWords k) ∧ t.thisAddress = s.thisAddress

def mapFrm : Frm where
  R := MapOnly
  I := fun _ => True
  refl := fun _ => ⟨fun _ _ => rfl, rfl⟩
  trans := fun h1 h2 => ⟨fun k hk => (h2.1 k hk).trans (h1.1 k hk), h2.2.trans h1.2⟩

set_option hygiene false in
macro "mapFrm_side" : tactic => `(tactic| (all_goals (intros; refine ⟨⟨fun k hk => ?_, rfl⟩, trivial⟩); all_goals (rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;>
    simp [IsMapKey] at hk <;> simp [ContractState.writeMap, ContractState.writeMap2])))

theorem erc20_transfer_mapOnly (dst : Address) (amt : Uint256) :
    Hoare mapFrm (Tokens.ERC20.transfer dst amt) := by
  simp only [Tokens.ERC20.transfer, Tokens.ERC20._transfer, Tokens.ERC20._beforeTokenTransfer,
    Tokens.ERC20._afterTokenTransfer]
  repeat' hoare_step
  mapFrm_side

theorem erc20_transferFrom_mapOnly (src dst : Address) (amt : Uint256) :
    Hoare mapFrm (Tokens.ERC20.transferFrom src dst amt) := by
  simp only [Tokens.ERC20.transferFrom, Tokens.ERC20._spendAllowance, Tokens.ERC20._approve,
    Tokens.ERC20._transfer, Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer]
  repeat' hoare_step
  mapFrm_side

theorem mapOnly_keyAgree {A : Nat → Prop} {s t : ContractState} (h : MapOnly s t) : KeyAgree A s t :=
  fun k hk => h.1 k (by
    rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;>
      simp [Fixed] at hk <;> simp [IsMapKey])

theorem mapOnly_readAddrSlot {s t : ContractState} (h : MapOnly s t) (n : Nat) :
    t.readAddrSlot n = s.readAddrSlot n := by
  show wordToAddress _ = wordToAddress _
  rw [h.1 (.addr n) (by simp [IsMapKey])]

theorem mapOnly_readSlot {s t : ContractState} (h : MapOnly s t) (n : Nat) :
    t.readSlot n = s.readSlot n := h.1 (.slot n) (by simp [IsMapKey])

/-! ### Strategy frame -/

/-- Frame of a strategy body w.r.t. contract `x`: `x`'s parked world, the
executing address and the two token address fields are kept. -/
def stratFrm (x : Address) : Frm where
  R := fun s t => KeyAgree (fun c => c ≠ x.toNat) s t ∧ t.thisAddress = s.thisAddress ∧
    t.readAddrSlot IdleCreditVault.token.slot = s.readAddrSlot IdleCreditVault.token.slot ∧
    t.readAddrSlot IdleCreditVault.underlyingToken.slot =
      s.readAddrSlot IdleCreditVault.underlyingToken.slot
  I := fun s => s.thisAddress.toNat ≠ x.toNat ∧
    (s.readAddrSlot IdleCreditVault.token.slot).toNat ≠ x.toNat ∧
    (s.readAddrSlot IdleCreditVault.underlyingToken.slot).toNat ≠ x.toNat
  refl := fun s => ⟨keyAgree_refl _ _, rfl, rfl, rfl⟩
  trans := fun h1 h2 => ⟨keyAgree_trans h1.1 h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.trans h1.2.2.2⟩

/-- A hop from the strategy into an ERC-20 body at an address other than `x`. -/
theorem hop_mapOnly {x a : Address} {α : Type} {body : Contract α}
    (hb : Hoare mapFrm body) (ha : a.toNat ≠ x.toNat) :
    Hoare (stratFrm x) (Contract.hopCall a body) := by
  intro s v r hI h
  by_cases he : s.thisAddress = a
  · unfold Contract.hopCall at h
    rw [if_pos he] at h
    obtain ⟨t, ht, rfl⟩ := selfCall_success.mp h
    obtain ⟨hm, -⟩ := hb _ _ _ trivial ht
    have hm' : MapOnly s { t with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue } :=
      ⟨fun k hk => hm.1 k hk, rfl⟩
    refine ⟨⟨mapOnly_keyAgree hm', rfl, mapOnly_readAddrSlot hm' _, mapOnly_readAddrSlot hm' _⟩, ?_⟩
    refine ⟨hI.1, ?_, ?_⟩
    · rw [mapOnly_readAddrSlot hm']; exact hI.2.1
    · rw [mapOnly_readAddrSlot hm']; exact hI.2.2
  · obtain ⟨t, ht, rfl⟩ := (hopCall_success he).mp h
    obtain ⟨hm, -⟩ := hb _ _ _ trivial ht
    have hk1 : KeyAgree (fun c => c ≠ x.toNat) s (s.exitHop t s.thisAddress a) :=
      hopCall_keyAgree he hI.1 ha ht (mapOnly_keyAgree hm) rfl
    have hp := hopCall_plain (A := fun c => c ≠ s.thisAddress.toNat) (callee := a)
      (fun h => h rfl) (mapOnly_keyAgree hm)
    have ha1 : ∀ n, (s.exitHop t s.thisAddress a).readAddrSlot n = s.readAddrSlot n := fun n => by
      show wordToAddress _ = wordToAddress _
      rw [hp (.addr n) rfl]
    refine ⟨⟨hk1, rfl, ha1 _, ha1 _⟩, ?_⟩
    refine ⟨hI.1, ?_, ?_⟩
    · rw [ha1]; exact hI.2.1
    · rw [ha1]; exact hI.2.2

theorem readAddrSlot_writeMapUint (s : ContractState) (n : Nat) (k v : Uint256) (m : Nat) :
    (s.writeMapUint n k v).readAddrSlot m = s.readAddrSlot m := by
  simp [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeMapUint]

theorem readAddrSlot_writeMap2 (s : ContractState) (n : Nat) (k1 k2 : Address) (v : Uint256) (m : Nat) :
    (s.writeMap2 n k1 k2 v).readAddrSlot m = s.readAddrSlot m := by
  simp [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeMap2]

set_option hygiene false in
/-- Side conditions of `stratFrm`: plain writes, events, static calls. -/
macro "strat_side" : tactic => `(tactic| (all_goals (intros; refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩) <;>
    first
    | ka_close
    | rfl
    | simp [readAddrSlot_writeSlot, readAddrSlot_writeMapUint, readAddrSlot_writeMap2]
    | (simp only [stratFrm] at *; simp [readAddrSlot_writeSlot, readAddrSlot_writeMapUint,
        readAddrSlot_writeMap2, *])))

theorem tok_ne {x a : Address}
    (h : ∃ s, (stratFrm x).I s ∧ a = s.readAddrSlot IdleCreditVault.token.slot) : a.toNat ≠ x.toNat := by
  obtain ⟨s, hI, rfl⟩ := h; exact hI.2.1

theorem utok_ne {x a : Address}
    (h : ∃ s, (stratFrm x).I s ∧ a = s.readAddrSlot IdleCreditVault.underlyingToken.slot) :
    a.toNat ≠ x.toNat := by
  obtain ⟨s, hI, rfl⟩ := h; exact hI.2.2

set_option hygiene false in
/-- Hop leaves of `stratFrm` into the underlying token. -/
macro "strat_hop" : tactic => `(tactic| (first
    | exact hop_mapOnly (erc20_transfer_mapOnly _ _) (tok_ne ‹_›)
    | exact hop_mapOnly (erc20_transfer_mapOnly _ _) (utok_ne ‹_›)
    | exact hop_mapOnly (erc20_transferFrom_mapOnly _ _ _) (utok_ne ‹_›)
    | exact hop_mapOnly (erc20_transferFrom_mapOnly _ _ _) (tok_ne ‹_›)))

/-- A state change that keeps every parked key, `thisAddress` and every
address slot is a `stratFrm` step. -/
theorem stratFrm_of {x : Address} {s t : ContractState}
    (hk : ∀ k, Fixed (fun c => c ≠ x.toNat) k → t.storageWords k = s.storageWords k)
    (ht : t.thisAddress = s.thisAddress) (ha : ∀ n, t.readAddrSlot n = s.readAddrSlot n)
    (hI : (stratFrm x).I s) : (stratFrm x).R s t ∧ (stratFrm x).I t := by
  refine ⟨⟨hk, ht, ha _, ha _⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [ht]; exact hI.1
  · rw [ha]; exact hI.2.1
  · rw [ha]; exact hI.2.2

theorem stratFrm_writeSlot (x : Address) (n : Nat) (v : Uint256) :
    ∀ s, (stratFrm x).I s → (stratFrm x).R s (s.writeSlot n v) ∧ (stratFrm x).I (s.writeSlot n v) :=
  fun s hI => stratFrm_of (keyAgree_writeSlot _ s n v) rfl (fun m => readAddrSlot_writeSlot s n m v) hI

theorem stratFrm_writeMapUint (x : Address) (n : Nat) (k v : Uint256) :
    ∀ s, (stratFrm x).I s → (stratFrm x).R s (s.writeMapUint n k v) ∧
      (stratFrm x).I (s.writeMapUint n k v) :=
  fun s hI => stratFrm_of (keyAgree_writeMapUint _ s n k v) rfl
    (fun m => readAddrSlot_writeMapUint s n k v m) hI

theorem stratFrm_writeMap2 (x : Address) (n : Nat) (k1 k2 : Address) (v : Uint256) :
    ∀ s, (stratFrm x).I s → (stratFrm x).R s (s.writeMap2 n k1 k2 v) ∧
      (stratFrm x).I (s.writeMap2 n k1 k2 v) :=
  fun s hI => stratFrm_of (fun k hk => by
      rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;>
        simp [Fixed] at hk <;> simp [ContractState.writeMap2]) rfl
    (fun m => readAddrSlot_writeMap2 s n k1 k2 v m) hI

theorem readAddrSlot_writeMapChain (s : ContractState) (n : Nat) (ks : List Nat) (o : Nat) (v : Uint256)
    (m : Nat) : (s.writeMapChain n ks o v).readAddrSlot m = s.readAddrSlot m := by
  simp [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeMapChain,
    ContractState.withStorageWords]

theorem stratFrm_writeMapChain (x : Address) :
    ∀ s n ks o v, (stratFrm x).I s → (stratFrm x).R s (s.writeMapChain n ks o v) ∧
      (stratFrm x).I (s.writeMapChain n ks o v) :=
  fun s n ks o v hI => stratFrm_of (fun k hk => by
      rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;>
        simp [Fixed] at hk <;> simp [ContractState.writeMapChain, ContractState.withStorageWords]) rfl
    (fun m => readAddrSlot_writeMapChain s n ks o v m) hI

theorem stratFrm_mapState (x : Address) (n : Nat) (k : Address) (v : Uint256) :
    ∀ s, (stratFrm x).I s → (stratFrm x).R s (mapState s n k v) ∧ (stratFrm x).I (mapState s n k v) :=
  fun s hI => stratFrm_of (fun k' hk => by
      have := keyAgree_writeMap (fun c => c ≠ x.toNat) s n k v k' hk
      simpa using this) rfl (fun m => mapState_readAddrSlot s n k v m) hI

theorem stratFrm_withEvent (x : Address) :
    ∀ s e, (stratFrm x).I s → (stratFrm x).R s (withEvent s e) ∧ (stratFrm x).I (withEvent s e) :=
  fun s e hI => stratFrm_of (fun _ _ => rfl) rfl (fun _ => rfl) hI

theorem stratFrm_withCallsRd (x : Address) :
    ∀ s c r, (stratFrm x).I s → (stratFrm x).R s (withCallsRd s c r) ∧
      (stratFrm x).I (withCallsRd s c r) :=
  fun s c r hI => stratFrm_of (fun _ _ => rfl) rfl (fun _ => rfl) hI

set_option hygiene false in
macro "strat_body" : tactic => `(tactic| (repeat' hoare_step; all_goals first | strat_hop | exact stratFrm_writeSlot _ _ _ | exact stratFrm_writeMapUint _ _ _ _ | exact stratFrm_writeMap2 _ _ _ _ _ | exact stratFrm_mapState _ _ _ _ | exact stratFrm_withEvent _ | exact stratFrm_withCallsRd _ | exact fun s n w hI => stratFrm_writeSlot _ n w s hI | exact stratFrm_writeMapChain _ | skip))

theorem sendInterestAndDeposits_frame (x : Address) (ctx : Contracts.ExecutableCallContext)
    (amt : Uint256) : Hoare (stratFrm x) (IdleCreditVault.sendInterestAndDeposits ctx amt) := by
  simp only [IdleCreditVault.sendInterestAndDeposits, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._safeTransfer]
  strat_body

theorem collectInstantWithdrawFunds_frame (x : Address) (ctx : Contracts.ExecutableCallContext)
    (amt : Uint256) : Hoare (stratFrm x) (IdleCreditVault.collectInstantWithdrawFunds ctx amt) := by
  simp only [IdleCreditVault.collectInstantWithdrawFunds, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._safeTransferFrom]
  strat_body

theorem collectWithdrawFunds_frame (x : Address) (ctx : Contracts.ExecutableCallContext)
    (amt : Uint256) : Hoare (stratFrm x) (IdleCreditVault.collectWithdrawFunds ctx amt) := by
  simp only [IdleCreditVault.collectWithdrawFunds, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._safeTransferFrom]
  strat_body

theorem reserveDefaultRecovery_frame (x : Address) (amt : Uint256) :
    Hoare (stratFrm x) (IdleCreditVault.reserveDefaultRecovery amt) := by
  simp only [IdleCreditVault.reserveDefaultRecovery, IdleCreditVault._onlyIdleCDO]
  strat_body

theorem mintStrategyTokens_frame (x : Address) (amt : Uint256) :
    Hoare (stratFrm x) (IdleCreditVault.mintStrategyTokens amt) := by
  simp only [IdleCreditVault.mintStrategyTokens, IdleCreditVault._onlyIdleCDO, IdleCreditVault._mint,
    IdleCreditVault._beforeTokenTransfer, IdleCreditVault._afterTokenTransfer]
  strat_body

theorem burnStrategyTokens_frame (x : Address) (amt : Uint256) :
    Hoare (stratFrm x) (IdleCreditVault.burnStrategyTokens amt) := by
  simp only [IdleCreditVault.burnStrategyTokens, IdleCreditVault._onlyIdleCDO, IdleCreditVault._burn,
    IdleCreditVault._beforeTokenTransfer, IdleCreditVault._afterTokenTransfer]
  strat_body

theorem deposit_frame (x : Address) (ctx : Contracts.ExecutableCallContext) (amt : Uint256) :
    Hoare (stratFrm x) (IdleCreditVault.deposit ctx amt) := by
  simp only [IdleCreditVault.deposit, IdleCreditVault._onlyIdleCDO, IdleCreditVault._safeTransferFrom,
    IdleCreditVault._mint, IdleCreditVault._beforeTokenTransfer, IdleCreditVault._afterTokenTransfer,
    IdleCreditVault._cdoIsEpochRunning]
  strat_body

theorem setAprsWithBuffer_frame (x : Address) (ctx : Contracts.ExecutableCallContext) (a d b : Uint256) :
    Hoare (stratFrm x) (IdleCreditVault.setAprsWithBuffer ctx a d b) := by
  simp only [IdleCreditVault.setAprsWithBuffer, IdleCreditVault._setApr,
    IdleCreditVault._cdoIsEpochRunning]
  strat_body

theorem prepareStopEpochWithApr0Resolved_frame (x : Address) (ctx : Contracts.ExecutableCallContext)
    (i : Uint256) (res : Bool) : Hoare (stratFrm x) (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i res) := by
  simp -zeta only [IdleCreditVault.prepareStopEpochWithApr0Resolved, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoGetContractValue,
    IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoFee]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first | strat_hop | exact stratFrm_writeSlot _ _ _ | exact stratFrm_writeMapUint _ _ _ _ | exact stratFrm_writeMap2 _ _ _ _ _ | exact stratFrm_mapState _ _ _ _ | exact stratFrm_withEvent _ | exact stratFrm_withCallsRd _

theorem prepareStopEpochWithApr0_frame (x : Address) (ctx : Contracts.ExecutableCallContext)
    (i : Uint256) : Hoare (stratFrm x) (IdleCreditVault.prepareStopEpochWithApr0 ctx i) := by
  simp -zeta only [IdleCreditVault.prepareStopEpochWithApr0]
  have hr := prepareStopEpochWithApr0Resolved_frame x ctx i false
  repeat' (first | apply_assumption | hoare_jp | hoare_step)

/-! ### From the CDO: a strategy hop restores the CDO's own world -/

/-- The address a hop entry state sees in its own address slot `n`: the
callee's parked address word. -/
theorem enterHop_readAddrSlot (s : ContractState) (a b : Address) (n : Nat) :
    (s.enterHop a b).readAddrSlot n = wordToAddress (s.storageWords (.scoped b.toNat (.addr n))) := rfl

/-- Wiring of the strategy seen from the CDO state `s`: the strategy's two
token address fields (in its parked world) differ from the CDO. -/
def StratWired (s : ContractState) (strategy : Address) : Prop :=
  (wordToAddress (s.storageWords (.scoped strategy.toNat (.addr IdleCreditVault.token.slot)))).toNat ≠
      s.thisAddress.toNat ∧
  (wordToAddress (s.storageWords
      (.scoped strategy.toNat (.addr IdleCreditVault.underlyingToken.slot)))).toNat ≠ s.thisAddress.toNat

/-- A successful mutable hop from the CDO (`s.thisAddress`) into a strategy
body satisfying the strategy frame restores every plain storage key of the
CDO and keeps `thisAddress`. -/
theorem cdo_hop_restores {α : Type} {strategy : Address} {body : Contract α} {s r : ContractState}
    {v : α} (hb : Hoare (stratFrm s.thisAddress) body) (hne : s.thisAddress ≠ strategy)
    (hw : StratWired s strategy)
    (h : Contract.hopCall strategy body s = ContractResult.success v r) :
    (∀ k, Plain k → r.storageWords k = s.storageWords k) ∧ r.thisAddress = s.thisAddress ∧
      r.sender = s.sender := by
  obtain ⟨t, ht, rfl⟩ := (hopCall_success hne).mp h
  have hI : (stratFrm s.thisAddress).I (s.enterHop s.thisAddress strategy) :=
    ⟨fun e => hne (Verity.Core.Address.toNat_injective _ _ e).symm, hw.1, hw.2⟩
  obtain ⟨⟨hk, -⟩, -⟩ := hb _ _ _ hI ht
  exact ⟨hopCall_plain (A := fun c => c ≠ s.thisAddress.toNat) (fun h => h rfl) hk, rfl, rfl⟩

theorem cdo_hop_readSlot {α : Type} {strategy : Address} {body : Contract α} {s r : ContractState}
    {v : α} (hb : Hoare (stratFrm s.thisAddress) body) (hne : s.thisAddress ≠ strategy)
    (hw : StratWired s strategy)
    (h : Contract.hopCall strategy body s = ContractResult.success v r) (n : Nat) :
    r.readSlot n = s.readSlot n :=
  (cdo_hop_restores hb hne hw h).1 (.slot n) trivial

theorem cdo_hop_readAddrSlot {α : Type} {strategy : Address} {body : Contract α} {s r : ContractState}
    {v : α} (hb : Hoare (stratFrm s.thisAddress) body) (hne : s.thisAddress ≠ strategy)
    (hw : StratWired s strategy)
    (h : Contract.hopCall strategy body s = ContractResult.success v r) (n : Nat) :
    r.readAddrSlot n = s.readAddrSlot n := by
  show wordToAddress _ = wordToAddress _
  rw [(cdo_hop_restores hb hne hw h).1 (.addr n) rfl]

end ParetoCreditVault.Audit.Verity.Source.StepsStrategy
