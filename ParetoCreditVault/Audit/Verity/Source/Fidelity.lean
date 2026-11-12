import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant

/-!
Fidelity witnesses for the model after the Verity pin moved to the
integration commit `6171e73a` (branch `integ/pareto-g2-links`: main `9d0d56a6`
+ PR #2458 runtime-target dispatch / `withLinks` + PR #2459 symbolic `mapChain`
channel).  Every statement is T1 (for every state / argument) on the
generated definitions, except the stub audit, which is a build-time check of
the generated terms.

1. **Tranche calls are real hops (PR #2458).**  `AATranche` / `BBTranche :
   IdleCDOTranche` bind one interface to one callee contract, so every typed
   tranche call through a `_tranche` parameter runs the generated
   `Tokens.IdleCDOTranche` body at the RUNTIME target (`epoch_trancheMint_is_hopCall`,
   `epoch_trancheBurn_is_hopCall`, `epoch_trancheSupply_is_hopCallView`,
   `epoch_userTrancheBal_is_hopCallView`); before the pin these sites were
   answered by `AdversaryModel.stub` (mint did nothing, `totalSupply` = 26).
2. **`_trancheSupply` returns the tranche contract's `_totalSupply`**
   (`trancheSupply_reads_tranche_totalSupply`): the ERC-20 slot-2 word of the
   token's own namespaced world `.contractSlot t 2`; the CDO state is
   unchanged apart from the returndata buffer.
3. **Runtime-target namespacing of mints** (`trancheMint_supply`,
   `mintShares_supply`, `mintSharesAtCurrPrice_supply`): a successful mint of
   `n` shares on the tranche at `t` (the deposit path `_deposit` ->
   `_mintSharesAtCurrPrice` -> `_mintShares` -> `_trancheMint`) raises that
   token's `_totalSupply` by exactly `n` (the returned `_minted` for the
   deposit step; including the first-mint `MIN_LIQUIDITY` case) and leaves the
   supply of every other tranche token unchanged; so a deposit into AA does
   not move BB's supply.
4. **Hashed mappings on the symbolic channel (PR #2459)**
   (`withdrawsRequestsByEpoch_write_separated`, `apr0Users_write_separated`,
   `apr0Users_member_write_separated`): a write to
   `withdrawsRequestsByEpoch[u][e]` / `apr0Users[u].<member>` is read back,
   and leaves every other key, every other struct member, the other hashed
   field, every scalar slot and every address slot unchanged.  Separation is
   `StorageKey.mapChain` constructor injectivity; no
   `solidityMappingSlot_injective`.
5. **Stub audit** (`#eval` at the end, fails the build on regression): no
   generated definition reachable from an in-scope entry point of the
   deployed `IdleCDOEpochVariant` or of the strategy hard-codes
   `AdversaryModel.stub` / `ExecutableCallContext.stub`, except the
   programmable-borrower and keyring wrappers (unbound third-party
   interfaces: `IProgrammableBorrower`, out of scope with the vault variant,
   and `IKeyring`, the external credential oracle), and the only
   context-answered (deferred) call sites are the `IERC20Upgradeable` and
   `IIdleCDOEpochVariant` sites answered by `Source/Links.lean`.

No `sorry`, no `native_decide`, no project axiom (see `Source/Axioms.lean`).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Fidelity

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source.Cdo ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Strategy
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber StorageKey

/-! ### Generic success-inversion helpers -/

theorem bindM_success {α β : Type} {m : Contract α} {f : α → Contract β}
    {s s' : ContractState} {b : β} :
    (m >>= f) s = ContractResult.success b s' ↔
      ∃ a s1, m s = ContractResult.success a s1 ∧ f a s1 = ContractResult.success b s' := by
  show Verity.bind m f s = _ ↔ _
  unfold Verity.bind
  cases m s <;> simp

theorem pure_success {α : Type} {a b : α} {s s' : ContractState} :
    (Pure.pure a : Contract α) s = ContractResult.success b s' ↔ a = b ∧ s = s' := by
  show ContractResult.success a s = _ ↔ _
  simp

theorem require_inv {b : Bool} {msg : String} {s st : ContractState} {u : Unit}
    (h : Verity.require b msg s = ContractResult.success u st) : st = s ∧ b = true := by
  unfold Verity.require at h
  split at h
  · simp only [ContractResult.success.injEq] at h
    exact ⟨h.2.symm, by assumption⟩
  · exact absurd h (by simp)

theorem requireSomeUint_success {o : Option Verity.Core.Uint256} {msg : String}
    {s s' : ContractState} {v : Verity.Core.Uint256} :
    Verity.Stdlib.Math.requireSomeUint o msg s = ContractResult.success v s' ↔ o = some v ∧ s' = s := by
  cases o <;> simp [Verity.Stdlib.Math.requireSomeUint, Verity.require, Verity.bind, Bind.bind,
    Pure.pure, Verity.pure, eq_comm]

theorem safeAddU_some {a b v : Verity.Core.Uint256} (h : Verity.Stdlib.Math.safeAdd a b = some v) :
    v.val = a.val + b.val := by
  unfold Verity.Stdlib.Math.safeAdd at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    have hmax : Verity.Core.Uint256.modulus = Verity.Core.MAX_UINT256 + 1 :=
      Verity.Core.Uint256.max_uint256_succ_eq_modulus.symm
    have hmm : Verity.Stdlib.Math.MAX_UINT256 = Verity.Core.MAX_UINT256 := rfl
    exact Verity.Core.Uint256.add_eq_of_lt (by omega)

theorem setMapping_nonMap {f : StorageSlot (Address → Verity.Core.Uint256)} {k : Address}
    {v : Verity.Core.Uint256} {s st : ContractState} {u : Unit}
    (h : Verity.setMapping f k v s = ContractResult.success u st) (key : StorageKey)
    (hk : ∀ n a, key ≠ .map n a) : st.storageWords key = s.storageWords key := by
  simp only [Verity.setMapping, ContractResult.success.injEq] at h
  obtain ⟨-, rfl⟩ := h
  simp only [ContractState.writeMap]
  rw [if_neg]
  simp only [beq_iff_eq]
  exact hk _ _

/-- The storage keys a tranche `_mint` / `mint` may write: the scalar
`_totalSupply` word (slot 2) and the `_balances` mapping channel. -/
def Untouched (k : StorageKey) : Prop := k ≠ .slot 2 ∧ ∀ n a, k ≠ .map n a

theorem untouched_contractSlot (a m : Nat) : Untouched (.contractSlot a m) :=
  ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

/-- `Tokens.IdleCDOTranche._mint a n`: on success the `_totalSupply` word grows
by exactly `n` (checked addition) and no other non-mapping key moves. -/
theorem tranche_mint_internal (a : Address) (n : Verity.Core.Uint256) (s s' : ContractState)
    (h : Tokens.IdleCDOTranche._mint a n s = ContractResult.success () s') :
    (s'.readSlot 2).val = (s.readSlot 2).val + n.val ∧
      ∀ k, Untouched k → s'.storageWords k = s.storageWords k := by
  unfold Tokens.IdleCDOTranche._mint Tokens.IdleCDOTranche._beforeTokenTransfer
    Tokens.IdleCDOTranche._afterTokenTransfer at h
  rw [bindM_success] at h
  obtain ⟨_, s1, h1, h⟩ := h
  obtain ⟨rfl, -⟩ := require_inv h1
  rw [bindM_success] at h
  obtain ⟨_, s2, h2, h⟩ := h
  rw [pure_success] at h2
  obtain ⟨-, rfl⟩ := h2
  rw [bindM_success] at h
  obtain ⟨sup, s3, h3, h⟩ := h
  simp only [getStorage, ContractResult.success.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  rw [bindM_success] at h
  obtain ⟨ns, s4, h4, h⟩ := h
  rw [show Verity.Stdlib.Math.addPanic _ n = Verity.Stdlib.Math.requireSomeUint _ _ from rfl,
    requireSomeUint_success] at h4
  obtain ⟨h4, rfl⟩ := h4
  have hns := safeAddU_some h4
  rw [bindM_success] at h
  obtain ⟨_, s5, h5, h⟩ := h
  simp only [setStorage, ContractResult.success.injEq] at h5
  obtain ⟨-, rfl⟩ := h5
  rw [bindM_success] at h
  obtain ⟨bal, s6, h6, h⟩ := h
  simp only [Verity.getMapping, ContractResult.success.injEq] at h6
  obtain ⟨-, rfl⟩ := h6
  rw [bindM_success] at h
  obtain ⟨_, s7, h7, h⟩ := h
  have e7 := setMapping_nonMap h7
  rw [bindM_success] at h
  obtain ⟨_, s8, h8, h⟩ := h
  have e8 : s8.storageWords = s7.storageWords := by
    simp only [Contracts.emit, Verity.bind, Bind.bind, Pure.pure, Verity.pure,
      Contracts.EventArg.toWord, List.mapM, List.mapM.loop, Verity.emitEvent,
      ContractResult.success.injEq] at h8
    rw [← h8.2]
  rw [pure_success] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · show (s8.storageWords (.slot 2)).val = _
    rw [e8, e7 _ (fun _ _ h => by cases h)]
    simp only [ContractState.writeSlot]
    exact hns
  · intro k hk
    rw [e8, e7 _ hk.2]
    simp only [ContractState.writeSlot, show Tokens.IdleCDOTranche._totalSupply.slot = 2 from rfl]
    rw [if_neg (by simpa using hk.1 : ¬ (k == StorageKey.slot 2) = true)]


theorem safeSubU_some {a b v : Verity.Core.Uint256} (h : Verity.Stdlib.Math.safeSub a b = some v) :
    b.val ≤ a.val ∧ v.val = a.val - b.val := by
  unfold Verity.Stdlib.Math.safeSub at h
  split at h
  · cases h
  · cases h
    rename_i hb
    exact ⟨by omega, Verity.Core.Uint256.sub_eq_of_le (by omega)⟩

/-- The public tranche `mint(account, amount)` (source `IdleCDOTranche.sol`
L26-34): on success the token's `_totalSupply` grows by exactly `amount`
(including the first-mint case, where `MIN_LIQUIDITY` goes to the sink and
`amount - MIN_LIQUIDITY` to the account), and no key other than slot 2 and
the balance mapping moves. -/
theorem tranche_mint (a : Address) (n : Verity.Core.Uint256) (s s' : ContractState)
    (h : Tokens.IdleCDOTranche.mint a n s = ContractResult.success () s') :
    (s'.readSlot 2).val = (s.readSlot 2).val + n.val ∧
      ∀ k, Untouched k → s'.storageWords k = s.storageWords k := by
  unfold Tokens.IdleCDOTranche.mint at h
  rw [bindM_success] at h
  obtain ⟨_, s1, h1, h⟩ := h
  simp only [Verity.msgSender, ContractResult.success.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  rw [bindM_success] at h
  obtain ⟨_, s2, h2, h⟩ := h
  simp only [getStorageAddr, ContractResult.success.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  rw [bindM_success] at h
  obtain ⟨_, s3, h3, h⟩ := h
  obtain ⟨rfl, -⟩ := require_inv h3
  rw [bindM_success] at h
  obtain ⟨sup, s4, h4, h⟩ := h
  simp only [getStorage, ContractResult.success.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  dsimp only at h
  split at h
  · rename_i hz
    rw [bindM_success] at h
    obtain ⟨_, t1, m1, h⟩ := h
    obtain ⟨e1, f1⟩ := tranche_mint_internal _ _ _ _ m1
    rw [bindM_success] at h
    obtain ⟨rest, t2, m2, h⟩ := h
    rw [show Verity.Stdlib.Math.subPanic n _ = Verity.Stdlib.Math.requireSomeUint _ _ from rfl,
      requireSomeUint_success] at m2
    obtain ⟨m2, rfl⟩ := m2
    obtain ⟨hle, hrest⟩ := safeSubU_some m2
    rw [bindM_success] at h
    obtain ⟨_, t3, m3, h⟩ := h
    rw [pure_success] at m3
    obtain ⟨-, rfl⟩ := m3
    obtain ⟨e2, f2⟩ := tranche_mint_internal _ _ _ _ h
    have hz2 : ∀ x : Verity.Core.Uint256, (x == 0) = true → x.val = 0 := by
      intro x hx; simp at hx; subst hx; rfl
    have hz' := hz2 _ hz
    simp only [show Tokens.IdleCDOTranche._totalSupply.slot = 2 from rfl] at hz'
    have hmin : (Tokens.IdleCDOTranche.MIN_LIQUIDITY : Verity.Core.Uint256).val = 1000 := rfl
    refine ⟨?_, fun k hk => (f2 k hk).trans (f1 k hk)⟩
    rw [hmin] at hle hrest e1
    omega
  · rw [bindM_success] at h
    obtain ⟨_, t3, m3, h⟩ := h
    rw [pure_success] at m3
    obtain ⟨-, rfl⟩ := m3
    exact tranche_mint_internal _ _ _ _ h

/-- Runtime-target namespacing of a tranche mint through the CDO (the
`_trancheMint` wrapper, Verity PR #2458): minting `n` shares on the tranche at
`t` raises the `_totalSupply` of the token at `t` by exactly `n`, leaves the
supply of every other tranche token `u` unchanged, and changes no scalar slot
of the CDO. -/
theorem trancheMint_supply (ctx : Contracts.ExecutableCallContext) (t u rcpt : Address)
    (n : Verity.Core.Uint256) (s s' : ContractState) (hne : s.thisAddress ≠ t)
    (h : IdleCDOCreditVault._trancheMint ctx t rcpt n s = ContractResult.success () s') :
    (s'.storageWords (.contractSlot t.toNat 2)).val =
        (s.storageWords (.contractSlot t.toNat 2)).val + n.val ∧
      (u ≠ t → u ≠ s.thisAddress →
        s'.storageWords (.contractSlot u.toNat 2) = s.storageWords (.contractSlot u.toNat 2)) ∧
      (∀ m, s'.readSlot m = s.readSlot m) := by
  unfold IdleCDOCreditVault._trancheMint at h
  rw [Contract.hopCall_of_ne _ _ _ hne] at h
  split at h
  · rename_i r hr
    simp only [ContractResult.success.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨e, f⟩ := tranche_mint _ _ _ _ hr
    refine ⟨?_, ?_, ?_⟩
    · rw [ContractState.exitHop_contractSlot_callee]
      exact e
    · intro hut hus
      have h1 : u.toNat ≠ t.toNat := fun he => hut (Verity.Core.Address.ext he)
      have h2 : u.toNat ≠ s.thisAddress.toNat := fun he => hus (Verity.Core.Address.ext he)
      rw [show (s.exitHop r s.thisAddress t).storageWords =
        (r.switchSlotWorld t.toNat s.thisAddress.toNat).storageWords from rfl]
      rw [ContractState.switchSlotWorld_contractSlot_other _ _ _ _ _ h1,
        f _ (untouched_contractSlot _ _)]
      exact ContractState.switchSlotWorld_contractSlot_other s s.thisAddress.toNat t.toNat _ _ h2
    · intro m
      show (s.exitHop r s.thisAddress t).storageWords (.slot m) = s.storageWords (.slot m)
      rw [show (s.exitHop r s.thisAddress t).storageWords (.slot m) =
        r.storageWords (.contractSlot s.thisAddress.toNat m) from rfl]
      rw [f _ (untouched_contractSlot _ _)]
      exact ContractState.switchSlotWorld_contractSlot_park s s.thisAddress.toNat t.toNat m
  · exact absurd h (by simp)

/-! ### 1. Tranche calls dispatch at the runtime target -/

theorem epoch_trancheMint_is_hopCall (ctx : Contracts.ExecutableCallContext) (t r : Address)
    (n : Verity.Core.Uint256) :
    IdleCDOEpochVariant._trancheMint ctx t r n = Contract.hopCall t (Tokens.IdleCDOTranche.mint r n) :=
  rfl

theorem epoch_trancheBurn_is_hopCall (ctx : Contracts.ExecutableCallContext) (t r : Address)
    (n : Verity.Core.Uint256) :
    IdleCDOEpochVariant._trancheBurn ctx t r n = Contract.hopCall t (Tokens.IdleCDOTranche.burn r n) :=
  rfl

theorem epoch_trancheSupply_is_hopCallView (t : Address) :
    IdleCDOEpochVariant._trancheSupply t = (do
      let supply ← Contract.hopCallView t Tokens.IdleCDOTranche.totalSupply
      Pure.pure supply) :=
  rfl

theorem epoch_userTrancheBal_is_hopCallView (u t : Address) :
    IdleCDOEpochVariant._userTrancheBal u t = (do
      let bal ← Contract.hopCallView t (Tokens.ERC20.balanceOf u)
      Pure.pure bal) :=
  rfl

/-- The deployed contract's copy of the tranche mint wrapper is the parent's. -/
theorem epoch_trancheMint_eq (ctx : Contracts.ExecutableCallContext) (t r : Address)
    (n : Verity.Core.Uint256) :
    IdleCDOEpochVariant._trancheMint ctx t r n = IdleCDOCreditVault._trancheMint ctx t r n :=
  rfl

/-! ### 2. `_trancheSupply` reads the tranche token's `_totalSupply` -/

theorem totalSupply_slot : Tokens.IdleCDOTranche._totalSupply.slot = 2 := rfl

/-- `_trancheSupply t` (source L268-270, `IdleCDOTranche(_tranche).totalSupply()`)
returns the `_totalSupply` word of the tranche contract at `t` (ERC-20 slot 2
of its namespaced world) and leaves the CDO's state unchanged apart from the
cleared returndata buffer. -/
theorem trancheSupply_reads_tranche_totalSupply (t : Address) (s : ContractState)
    (h : s.thisAddress ≠ t) :
    IdleCDOEpochVariant._trancheSupply t s =
      ContractResult.success (s.storageWords (.contractSlot t.toNat 2)) { s with returndata := [] } := by
  rw [epoch_trancheSupply_is_hopCallView]
  simp [Contract.hopCallView, h, Tokens.IdleCDOTranche.totalSupply, Verity.bind, Bind.bind,
    Pure.pure, Verity.pure, getStorage, ContractState.readSlot, ContractState.enterHop]
  exact ⟨rfl, rfl, rfl⟩

/-! ### 3. Mints are namespaced per tranche token -/

theorem getStorage_inv {f : StorageSlot Verity.Core.Uint256} {s st : ContractState}
    {x : Verity.Core.Uint256} (h : getStorage f s = ContractResult.success x st) :
    x = s.readSlot f.slot ∧ st = s := by
  simp [getStorage] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem getStorageAddr_inv {f : StorageSlot Address} {s st : ContractState}
    {x : Address} (h : getStorageAddr f s = ContractResult.success x st) :
    x = s.readAddrSlot f.slot ∧ st = s := by
  simp [getStorageAddr] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem setStorage_inv {f : StorageSlot Verity.Core.Uint256} {v : Verity.Core.Uint256}
    {s st : ContractState} {u : Unit}
    (h : setStorage f v s = ContractResult.success u st) : st = s.writeSlot f.slot v := by
  simp [setStorage] at h
  exact h.symm

theorem addU_success {a b v : Verity.Core.Uint256} {s s' : ContractState} :
    (Verity.Stdlib.Math.addPanic a b : Contract Verity.Core.Uint256) s = ContractResult.success v s' ↔
      Verity.Stdlib.Math.safeAdd a b = some v ∧ s' = s :=
  requireSomeUint_success

theorem mulU_success {a b v : Verity.Core.Uint256} {s s' : ContractState} :
    (Verity.Stdlib.Math.mulPanic a b : Contract Verity.Core.Uint256) s = ContractResult.success v s' ↔
      Verity.Stdlib.Math.safeMul a b = some v ∧ s' = s :=
  requireSomeUint_success

theorem divU_success {a b v : Verity.Core.Uint256} {s s' : ContractState} :
    (Verity.Stdlib.Math.divPanic a b : Contract Verity.Core.Uint256) s = ContractResult.success v s' ↔
      Verity.Stdlib.Math.safeDiv a b = some v ∧ s' = s :=
  requireSomeUint_success

theorem writeSlot_contractSlot (s : ContractState) (n : Nat) (v : Verity.Core.Uint256) (a m : Nat) :
    (s.writeSlot n v).storageWords (.contractSlot a m) = s.storageWords (.contractSlot a m) := by
  simp [ContractState.writeSlot]

/-- A view hop changes no storage word and keeps the executing address. -/
theorem hopCallView_storage {α : Type} (c : Address) (body : Contract α) (s s1 : ContractState)
    (v : α) (h : Contract.hopCallView c body s = ContractResult.success v s1) :
    s1.storageWords = s.storageWords ∧ s1.thisAddress = s.thisAddress := by
  unfold Contract.hopCallView at h
  split at h
  · split at h
    · simp only [ContractResult.success.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · exact absurd h (by simp)
  · split at h
    · simp only [ContractResult.success.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · exact absurd h (by simp)

/-- `_mintShares` (source L355-363): minting `n` shares on the tranche at `t`
raises that token's `_totalSupply` by `n` and leaves every other tranche
token's supply unchanged (the NAV bookkeeping after the mint writes only CDO
scalar slots). -/
theorem mintShares_supply (ctx : Contracts.ExecutableCallContext) (t u rcpt : Address)
    (n und : Verity.Core.Uint256) (s s' : ContractState) (hne : s.thisAddress ≠ t)
    (h : IdleCDOEpochVariant._mintShares ctx t rcpt n und s = ContractResult.success () s') :
    (s'.storageWords (.contractSlot t.toNat 2)).val =
        (s.storageWords (.contractSlot t.toNat 2)).val + n.val ∧
      (u ≠ t → u ≠ s.thisAddress →
        s'.storageWords (.contractSlot u.toNat 2) = s.storageWords (.contractSlot u.toNat 2)) := by
  unfold IdleCDOEpochVariant._mintShares at h
  rw [bindM_success] at h
  obtain ⟨_, s1, h1, h⟩ := h
  rw [epoch_trancheMint_eq] at h1
  obtain ⟨e1, f1, -⟩ := trancheMint_supply ctx t u rcpt n s s1 hne h1
  have key : ∀ a, s'.storageWords (.contractSlot a 2) = s1.storageWords (.contractSlot a 2) := by
    intro a
    rw [bindM_success] at h
    obtain ⟨A, s2, h2, h⟩ := h
    obtain ⟨-, rfl⟩ := getStorageAddr_inv h2
    split at h <;>
    · rw [bindM_success] at h
      obtain ⟨nav, s3, h3, h⟩ := h
      obtain ⟨-, rfl⟩ := getStorage_inv h3
      rw [bindM_success] at h
      obtain ⟨nx, s4, h4, h⟩ := h
      rw [addU_success] at h4
      obtain ⟨-, rfl⟩ := h4
      rw [setStorage_inv h, writeSlot_contractSlot]
  exact ⟨by rw [key]; exact e1, fun hut hus => by rw [key]; exact f1 hut hus⟩

theorem tranchePrice_storage (t : Address) (s s1 : ContractState) (p : Verity.Core.Uint256)
    (h : IdleCDOEpochVariant._tranchePrice t s = ContractResult.success p s1) :
    s1.storageWords = s.storageWords ∧ s1.thisAddress = s.thisAddress := by
  unfold IdleCDOEpochVariant._tranchePrice at h
  rw [bindM_success] at h
  obtain ⟨sup, s2, h2, h⟩ := h
  have e2 : s2.storageWords = s.storageWords ∧ s2.thisAddress = s.thisAddress := by
    rw [epoch_trancheSupply_is_hopCallView, bindM_success] at h2
    obtain ⟨w, s3, h3, h2⟩ := h2
    rw [pure_success] at h2
    obtain ⟨-, rfl⟩ := h2
    exact hopCallView_storage _ _ _ _ _ h3
  rw [← e2.1, ← e2.2]
  clear e2 h2
  dsimp only at h
  split at h
  · rw [bindM_success] at h
    obtain ⟨o, s5, h5, h⟩ := h
    obtain ⟨-, rfl⟩ := getStorage_inv h5
    rw [pure_success] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · rw [bindM_success] at h
    obtain ⟨_, s5, h5, h⟩ := h
    rw [pure_success] at h5
    obtain ⟨-, rfl⟩ := h5
    rw [bindM_success] at h
    obtain ⟨A, s6, h6, h⟩ := h
    obtain ⟨-, rfl⟩ := getStorageAddr_inv h6
    split at h <;>
    · rw [bindM_success] at h
      obtain ⟨o, s7, h7, h⟩ := h
      obtain ⟨-, rfl⟩ := getStorage_inv h7
      rw [pure_success] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨rfl, rfl⟩

/-- The deposit mint step `_mintSharesAtCurrPrice` (source L344-348, reached
from `depositAA` / `depositBB` through `_deposit`): a successful run that
returns `minted` raises the `_totalSupply` of the tranche token at `t` by
exactly `minted` and leaves every other tranche token's supply unchanged.
With `t = AATranche`, `u = BBTranche`: a deposit into AA increases AA's supply
by the minted shares and leaves BB's supply unchanged. -/
theorem mintSharesAtCurrPrice_supply (ctx : Contracts.ExecutableCallContext)
    (amt : Verity.Core.Uint256) (rcpt t u : Address) (s s' : ContractState)
    (minted : Verity.Core.Uint256) (hne : s.thisAddress ≠ t)
    (h : IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amt rcpt t s =
      ContractResult.success minted s') :
    (s'.storageWords (.contractSlot t.toNat 2)).val =
        (s.storageWords (.contractSlot t.toNat 2)).val + minted.val ∧
      (u ≠ t → u ≠ s.thisAddress →
        s'.storageWords (.contractSlot u.toNat 2) = s.storageWords (.contractSlot u.toNat 2)) := by
  unfold IdleCDOEpochVariant._mintSharesAtCurrPrice at h
  rw [bindM_success] at h
  obtain ⟨p, s1, h1, h⟩ := h
  have hs1 : s1.storageWords = s.storageWords ∧ s1.thisAddress = s.thisAddress := by
    rw [epoch_trancheSupply_is_hopCallView, bindM_success] at h1
    obtain ⟨w, q, hq, hp⟩ := h1
    obtain ⟨-, rfl⟩ := pure_success.mp hp
    exact hopCallView_storage _ _ _ _ _ hq
  have finish : ∀ m q, q.storageWords = s.storageWords → q.thisAddress = s.thisAddress →
      (do let _ ← IdleCDOEpochVariant._mintShares ctx t rcpt m amt; Pure.pure m) q =
        ContractResult.success minted s' →
      (s'.storageWords (.contractSlot t.toNat 2)).val =
        (s.storageWords (.contractSlot t.toNat 2)).val + minted.val ∧
      (u ≠ t → u ≠ s.thisAddress → s'.storageWords (.contractSlot u.toNat 2) =
        s.storageWords (.contractSlot u.toNat 2)) := by
    intro m q hw ha hr
    rw [bindM_success] at hr
    obtain ⟨_, r, hm, hr⟩ := hr
    obtain ⟨rfl, rfl⟩ := pure_success.mp hr
    obtain ⟨e, f⟩ := mintShares_supply ctx t u rcpt m amt q r (by rw [ha]; exact hne) hm
    rw [hw] at e f
    rw [ha] at f
    exact ⟨e, f⟩
  split at h
  · rw [bindM_success] at h
    obtain ⟨one, s2, h2, h⟩ := h
    obtain ⟨-, eq2⟩ := getStorage_inv h2
    subst s2
    rw [bindM_success] at h
    obtain ⟨sc, s3, h3, h⟩ := h
    obtain ⟨-, eq3⟩ := mulU_success.mp h3
    subst s3
    rw [bindM_success] at h
    obtain ⟨m, s4, h4, h⟩ := h
    obtain ⟨-, eq4⟩ := divU_success.mp h4
    subst s4
    dsimp only at h
    exact finish m s1 hs1.1 hs1.2 h
  · rw [bindM_success] at h
    obtain ⟨nav, s2, h2, h⟩ := h
    unfold IdleCDOEpochVariant._lastSavedNAV at h2
    rw [bindM_success] at h2
    obtain ⟨a, q, hq, h2⟩ := h2
    obtain ⟨-, eqq⟩ := getStorageAddr_inv hq
    subst q
    have hs2 : s2 = s1 := by
      split at h2 <;> obtain ⟨_, r, hr, h2⟩ := bindM_success.mp h2 <;>
        obtain ⟨-, rfl⟩ := getStorage_inv hr <;> exact (pure_success.mp h2).2.symm
    subst s2
    rw [bindM_success] at h
    obtain ⟨sc, s3, h3, h⟩ := h
    obtain ⟨-, eq3⟩ := mulU_success.mp h3
    subst s3
    rw [bindM_success] at h
    obtain ⟨m, s4, h4, h⟩ := h
    obtain ⟨-, eq4⟩ := divU_success.mp h4
    subst s4
    dsimp only at h
    exact finish m s1 hs1.1 hs1.2 h

/-! ### 4. Hashed mappings: symbolic `mapChain` channel (PR #2459) -/

/-- `withdrawsRequestsByEpoch[u][e] = v` (the generated `setMappingN` on the
strategy's slot-226 nested mapping) is read back at `[u, e]`, and leaves every
other key pair, every scalar slot and every address slot unchanged. -/
theorem withdrawsRequestsByEpoch_write_separated (s s' : ContractState) (u u' : Address)
    (e e' v : Uint256) (hk : u' ≠ u ∨ e' ≠ e)
    (h : setMappingN IdleCreditVault.withdrawsRequestsByEpoch [u, e] v s = ContractResult.success () s') :
    s'.readMapChain 226 [u.toNat, e.val] 0 = v ∧
    s'.readMapChain 226 [u'.toNat, e'.val] 0 = s.readMapChain 226 [u'.toNat, e'.val] 0 ∧
    (∀ n, s'.readSlot n = s.readSlot n) ∧ (∀ n, s'.readAddrSlot n = s.readAddrSlot n) := by
  simp only [setMappingN, ContractResult.success.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have hne : [u'.toNat, e'.val] ≠ [u.toNat, e.val] := by
    intro he
    simp only [List.cons.injEq, and_true] at he
    rcases hk with hk | hk
    · exact hk (Verity.Core.Address.ext he.1)
    · exact hk (Verity.Core.Uint256.ext he.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ContractState.readMapChain_writeMapChain_same _ _ _ _ _
  · exact ContractState.readMapChain_writeMapChain_keys_ne _ hne _
  · intro n; exact ContractState.readSlot_writeMapChain _ _ _ _ _ _
  · intro n; rfl

/-- `apr0Users[u].principal = v` (the generated `setStructMember`, slot 219,
member word 0) is read back, and leaves every member of every other user,
the other members of `u`, the whole `withdrawsRequestsByEpoch` field, every
scalar slot and every address slot unchanged. -/
theorem apr0Users_write_separated (s s' : ContractState) (u u' : Address) (w : Nat)
    (v : Uint256) (hk : u' ≠ u)
    (h : IdleCreditVault.setStructMember "apr0Users" u "principal" v s = ContractResult.success () s') :
    s'.readMapChain 219 [u.toNat] 0 = v ∧
    s'.readMapChain 219 [u'.toNat] w = s.readMapChain 219 [u'.toNat] w ∧
    (w ≠ 0 → s'.readMapChain 219 [u.toNat] w = s.readMapChain 219 [u.toNat] w) ∧
    (∀ ks o, s'.readMapChain 226 ks o = s.readMapChain 226 ks o) ∧
    (∀ n, s'.readSlot n = s.readSlot n) ∧ (∀ n, s'.readAddrSlot n = s.readAddrSlot n) := by
  simp [IdleCreditVault.setStructMember, setStructMemberAt] at h
  subst h
  have hne : [u'.toNat] ≠ [u.toNat] := by
    intro he
    simp only [List.cons.injEq, and_true] at he
    exact hk (Verity.Core.Address.ext he)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContractState.readMapChain_writeMapChain_same _ _ _ _ _
  · exact ContractState.readMapChain_writeMapChain_keys_ne _ hne _
  · intro hw; exact ContractState.readMapChain_writeMapChain_offset_ne _ hw _
  · intro ks o; exact ContractState.readMapChain_writeMapChain_slot_ne _ (by decide) _
  · intro n; exact ContractState.readSlot_writeMapChain _ _ _ _ _ _
  · intro n; rfl

/-- The same separation for every member of `apr0Users` (word offset `w0`,
`setStructMemberAt 219 w0`, the lowering of all four `setStructMember` member
writes). -/
theorem apr0Users_member_write_separated (s s' : ContractState) (u u' : Address) (w0 w : Nat)
    (v : Uint256) (hk : u' ≠ u)
    (h : Contracts.setStructMemberAt (κ := Address) (α := Uint256) 219 w0 none u v s =
      ContractResult.success () s') :
    s'.readMapChain 219 [u.toNat] w0 = v ∧
    s'.readMapChain 219 [u'.toNat] w = s.readMapChain 219 [u'.toNat] w ∧
    (w ≠ w0 → s'.readMapChain 219 [u.toNat] w = s.readMapChain 219 [u.toNat] w) ∧
    (∀ ks o, s'.readMapChain 226 ks o = s.readMapChain 226 ks o) ∧
    (∀ n, s'.readSlot n = s.readSlot n) ∧ (∀ n, s'.readAddrSlot n = s.readAddrSlot n) := by
  simp [setStructMemberAt] at h
  subst h
  have hne : [u'.toNat] ≠ [u.toNat] := by
    intro he
    simp only [List.cons.injEq, and_true] at he
    exact hk (Verity.Core.Address.ext he)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContractState.readMapChain_writeMapChain_same _ _ _ _ _
  · exact ContractState.readMapChain_writeMapChain_keys_ne _ hne _
  · intro hw; exact ContractState.readMapChain_writeMapChain_offset_ne _ hw _
  · intro ks o; exact ContractState.readMapChain_writeMapChain_slot_ne _ (by decide) _
  · intro n; exact ContractState.readSlot_writeMapChain _ _ _ _ _ _
  · intro n; rfl

/-! ### 5. Stub audit of the generated code

Every `Contract`-valued definition generated for the deployed CDO
(`IdleCDOEpochVariant`, which carries re-elaborated copies of all inherited
functions), the strategy (`IdleCreditVault`), the tranche token and the
underlying ERC-20 is scanned:

* `stubbed`: definitions whose body hard-codes `AdversaryModel.stub` or
  `ExecutableCallContext.stub` (an unbound typed call in a context-free body);
* `sites`: the typed-call site names (`"Iface.method"`) left in bodies, i.e.
  calls that are neither bound (bound calls lower to `Contract.hopCall` /
  `hopCallView` and carry no site name) nor internal.

The check fails the build unless every stubbed definition is a wrapper of an
unbound third-party interface (`IProgrammableBorrower`, out of scope with the
programmable-borrower vault variant; `IKeyring`, the external credential
oracle) and every remaining site is one of those or a `deferred` site answered
by `Source/Links.lean` (`IERC20Upgradeable.balanceOf` / `.transfer`, the
eleven `IIdleCDOEpochVariant` getters). -/

namespace StubAudit

open Lean

/-- String literals of an expression. -/
partial def strLits (e : Expr) : StateM (Std.HashSet String) Unit := do
  match e with
  | .lit (.strVal s) => modify (·.insert s)
  | .app f a => strLits f; strLits a
  | .lam _ t b _ | .forallE _ t b _ => strLits t; strLits b
  | .letE _ t v b _ => strLits t; strLits v; strLits b
  | .mdata _ b => strLits b
  | .proj _ _ b => strLits b
  | _ => pure ()

def stubNames : List Name :=
  [`Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub,
   `Contracts.ExecutableCallContext.stub]

def contractNamespaces : List Name :=
  [`ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant,
   `ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault,
   `ParetoCreditVault.Audit.Verity.Source.Tokens.IdleCDOTranche,
   `ParetoCreditVault.Audit.Verity.Source.Tokens.ERC20]

/-- Is `ty` (after the binders) a `Contract _` type? -/
def isContractValued (ty : Expr) : Bool :=
  ty.getForallBody.getAppFn.constName? == some ``Verity.Contract

def isSiteName (l : String) : Bool :=
  (l.splitOn ".").length == 2 && l.front.isUpper && !l.contains ' '

def allowedSite (l : String) : Bool :=
  l.startsWith "IProgrammableBorrower." || l.startsWith "IKeyring." ||
  l == "IERC20Upgradeable.balanceOf" || l == "IERC20Upgradeable.transfer" ||
  l.startsWith "IIdleCDOEpochVariant." ||
  -- MI: deferred initialization rows, answered by LinksInitialization.
  l == "IDeploymentDecimals.decimals" || l == "IDeploymentERC20.allowance" ||
  l == "IDeploymentERC20.approve" || l == "ITrancheDeployment.deploy"

def audit : CoreM (List Name × List String) := do
  let env ← getEnv
  let mut stubbed : List Name := []
  let mut sites : Std.HashSet String := {}
  for (n, ci) in env.constants.toList do
    unless contractNamespaces.any (·.isPrefixOf n) do continue
    unless isContractValued ci.type do continue
    let some v := ci.value? | continue
    if v.getUsedConstants.any (stubNames.contains ·) then stubbed := n :: stubbed
    let ((), lits) := (strLits v).run {}
    for l in lits.toList do
      if isSiteName l then sites := sites.insert l
  return (stubbed, sites.toList)

end StubAudit

open Lean in
#eval show CoreM Unit from do
  let (stubbed, sites) ← StubAudit.audit
  let stubbed := stubbed.map (·.componentsRev.head!.toString) |>.toArray.qsort (· < ·)
  let sites := sites.toArray.qsort (· < ·)
  IO.println s!"stub-hard-coding definitions: {stubbed}"
  IO.println s!"context-answered / unbound call sites: {sites}"
  for l in sites do
    unless StubAudit.allowedSite l do
      throwError s!"stub audit: unexpected call site {l}"
  for n in stubbed do
    unless n.startsWith "_borrower" || n == "_keyringCheckCredential" do
      throwError s!"stub audit: {n} hard-codes the adversary stub"

end ParetoCreditVault.Audit.Verity.Source.Fidelity
