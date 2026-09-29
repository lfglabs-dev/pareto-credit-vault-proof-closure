import ParetoCreditVault.Audit.Verity.Source.Links
import ParetoCreditVault.Audit.Common.Exec

/-!
Core execution lemmas for RECOVERY-1 / CLAIM-1 / APR0-1 on the generated
strategy (`Strategy.IdleCreditVault`) running in the Pareto deployment
(`Links.paretoCtx`).

* Hop algebra: a mutable hop from the strategy into a body that only
  touches its own plain world restores the strategy's plain world, lands the
  callee's plain writes in the callee's parked world, and leaves every other
  parked world alone.
* CDO field reads: the deferred `IIdleCDOEpochVariant.<field>` static calls
  of the strategy return exactly the CDO's parked storage word.
* ERC-20 bodies (`Tokens.ERC20.transfer` / `transferFrom` / `balanceOf`):
  exact success characterisations in the token's own world.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ParetoCreditVault.Audit.Verity.Source.ClaimCore

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Strategy

/-! ## Hop algebra -/

/-- Keys owned by the executing contract: scalar slots and plain non-slot channels. -/
def IsPlain (k : StorageKey) : Prop := k = .slot (match k with | .slot n => n | _ => 0) ∨ k.isPlainNonSlot = true

/-- A body "only touches its own world": every parked key is unchanged. -/
def OwnWorld (e t : ContractState) : Prop :=
  (∀ c n, t.storageWords (.contractSlot c n) = e.storageWords (.contractSlot c n)) ∧
  (∀ c k, t.storageWords (.scoped c k) = e.storageWords (.scoped c k))

theorem ownWorld_refl (s : ContractState) : OwnWorld s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem ownWorld_trans {a b c : ContractState} (h1 : OwnWorld a b) (h2 : OwnWorld b c) : OwnWorld a c :=
  ⟨fun x n => (h2.1 x n).trans (h1.1 x n), fun x k => (h2.2 x k).trans (h1.2 x k)⟩

section hop
variable (s t : ContractState) (A B : Address)

/-- After a hop A → B whose body only touched its own world, A's scalar
slots are restored. -/
theorem exitHop_slot (hAB : A.toNat ≠ B.toNat) (hw : OwnWorld (s.enterHop A B) t) (n : Nat) :
    (s.exitHop t A B).storageWords (.slot n) = s.storageWords (.slot n) := by
  have := hw.1 A.toNat n
  simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords] at this ⊢
  rw [this]
  simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hAB]

theorem exitHop_plainNonSlot (hAB : A.toNat ≠ B.toNat) (hw : OwnWorld (s.enterHop A B) t)
    (k : StorageKey) (hk : k.isPlainNonSlot = true) :
    (s.exitHop t A B).storageWords k = s.storageWords k := by
  have := hw.2 A.toNat k
  rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;>
    simp [StorageKey.isPlainNonSlot] at hk <;>
  · simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords] at this ⊢
    rw [this]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]

/-- The callee's plain non-slot writes land in its parked world. -/
theorem exitHop_scoped_callee (hAB : A.toNat ≠ B.toNat) (k : StorageKey) (hk : k.isPlainNonSlot = true) :
    (s.exitHop t A B).storageWords (.scoped B.toNat k) = t.storageWords k := by
  simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hk]

theorem exitHop_contractSlot_callee (hAB : A.toNat ≠ B.toNat) (n : Nat) :
    (s.exitHop t A B).storageWords (.contractSlot B.toNat n) = t.storageWords (.slot n) := by
  simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords]

/-- Parked worlds of third contracts are untouched. -/
theorem exitHop_scoped_other (hAB : A.toNat ≠ B.toNat) (hw : OwnWorld (s.enterHop A B) t)
    (c : Nat) (hcA : c ≠ A.toNat) (hcB : c ≠ B.toNat) (k : StorageKey) :
    (s.exitHop t A B).storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
  have := hw.2 c k
  simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords] at this ⊢
  simp [hcB, this, ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hcA]

theorem exitHop_contractSlot_other (hAB : A.toNat ≠ B.toNat) (hw : OwnWorld (s.enterHop A B) t)
    (c : Nat) (hcA : c ≠ A.toNat) (hcB : c ≠ B.toNat) (n : Nat) :
    (s.exitHop t A B).storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
  have := hw.1 c n
  simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords] at this ⊢
  simp [hcA, hcB, this, ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]

/-- The callee sees its parked world as its plain world. -/
theorem enterHop_plainNonSlot (k : StorageKey) (hk : k.isPlainNonSlot = true) :
    (s.enterHop A B).storageWords k = s.storageWords (.scoped B.toNat k) := by
  rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;>
    simp [StorageKey.isPlainNonSlot] at hk <;>
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]

theorem enterHop_slot (n : Nat) :
    (s.enterHop A B).storageWords (.slot n) = s.storageWords (.contractSlot B.toNat n) := by
  simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]

end hop

/-! ## CDO field reads through the faithful responder -/

theorem wordField_hop (field : StorageSlot Uint256) (C : Address) (s : ContractState)
    (hne : s.thisAddress ≠ C) :
    Contract.hopCallView C (Links.wordFieldLink field []) s =
      ContractResult.success [s.storageWords (.contractSlot C.toNat field.slot)]
        { s with returndata := (s.enterHop s.thisAddress C).returndata,
                 calls := (s.enterHop s.thisAddress C).calls,
                 events := (s.enterHop s.thisAddress C).events } := by
  rw [Contract.hopCallView_of_ne _ _ _ hne]
  rfl

theorem boolField_hop (field : StorageSlot Uint256) (C : Address) (s : ContractState)
    (hne : s.thisAddress ≠ C) :
    Contract.hopCallView C (Links.boolFieldLink field []) s =
      ContractResult.success
        [if s.storageWords (.contractSlot C.toNat field.slot) != 0 then (1 : Uint256) else 0]
        { s with returndata := (s.enterHop s.thisAddress C).returndata,
                 calls := (s.enterHop s.thisAddress C).calls,
                 events := (s.enterHop s.thisAddress C).events } := by
  rw [Contract.hopCallView_of_ne _ _ _ hne]
  rfl

/-- A static typed call answered by a word field link returns the CDO word. -/
theorem static_wordField {name : String} {C S U : Address} {field : StorageSlot Uint256}
    {sid : Nat} {s t : ContractState} {v : Uint256}
    (hlink : Links.paretoLinks C S U name C = some (Links.wordFieldLink field))
    (hne : s.thisAddress ≠ C)
    (h : Contracts.externalStaticCallContractWordsTo (α := Uint256) name C []
      (Links.paretoCtx C S U).adversary 1 sid s = ContractResult.success v t) :
    v = s.storageWords (.contractSlot C.toNat field.slot) ∧ Frame s t := by
  have hf := staticCall_frame _ _ _ _ _ _ s t v h
  refine ⟨?_, hf⟩
  obtain ⟨post, hrun, -⟩ := Contracts.externalStaticCallContractWordsTo_withLinks (α := Uint256)
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub (Links.paretoLinks C S U)
    name C [] 1 sid s _ _ _ hlink (wordField_hop field C s hne) (by simp)
  have e : Contracts.externalStaticCallContractWordsTo (α := Uint256) name C []
      (Links.paretoCtx C S U).adversary 1 sid s =
      Contracts.externalStaticCallContractWordsTo (α := Uint256) name C []
      (Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub.withLinks
        (Links.paretoLinks C S U)) 1 sid s := rfl
  rw [e] at h
  rw [run_success_iff] at hrun
  rw [hrun] at h
  simp only [ContractResult.success.injEq] at h
  rw [← h.1]
  rfl

theorem static_boolField {name : String} {C S U : Address} {field : StorageSlot Uint256}
    {sid : Nat} {s t : ContractState} {v : Bool}
    (hlink : Links.paretoLinks C S U name C = some (Links.boolFieldLink field))
    (hne : s.thisAddress ≠ C)
    (h : Contracts.externalStaticCallContractWordsTo (α := Bool) name C []
      (Links.paretoCtx C S U).adversary 1 sid s = ContractResult.success v t) :
    v = (s.storageWords (.contractSlot C.toNat field.slot) != 0) ∧ Frame s t := by
  have hf := staticCall_frame _ _ _ _ _ _ s t v h
  refine ⟨?_, hf⟩
  obtain ⟨post, hrun, -⟩ := Contracts.externalStaticCallContractWordsTo_withLinks (α := Bool)
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub (Links.paretoLinks C S U)
    name C [] 1 sid s _ _ _ hlink (boolField_hop field C s hne) (by simp)
  have e : Contracts.externalStaticCallContractWordsTo (α := Bool) name C []
      (Links.paretoCtx C S U).adversary 1 sid s =
      Contracts.externalStaticCallContractWordsTo (α := Bool) name C []
      (Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub.withLinks
        (Links.paretoLinks C S U)) 1 sid s := rfl
  rw [e] at h
  rw [run_success_iff] at hrun
  rw [hrun] at h
  simp only [ContractResult.success.injEq] at h
  rw [← h.1]
  by_cases hw : s.storageWords (.contractSlot C.toNat field.slot) = 0
  · simp [hw, Contracts.ExternalResult.fromWords, Contracts.ExternalResult.fromWord]
  · have h1 : ((1 : Uint256) != 0) = true := by decide
    simp [hw, Contracts.ExternalResult.fromWords, Contracts.ExternalResult.fromWord, h1]

/-! ## ERC-20 bodies in the token's own world -/

/-- Balance map of an ERC-20 transfer (`_transfer` writes the sender first,
then re-reads and writes the recipient; wrapping `sub`/`add` as generated). -/
def xferMap (m : Address → Uint256) (f d : Address) (amt : Uint256) (a : Address) : Uint256 :=
  if a = d then Verity.EVM.Uint256.add (if d = f then Verity.EVM.Uint256.sub (m f) amt else m d) amt
  else if a = f then Verity.EVM.Uint256.sub (m f) amt else m a

/-- Plain balance word of the executing ERC-20. -/
abbrev tbal (s : ContractState) (a : Address) : Uint256 := s.storageWords (.map 0 a)
/-- Plain allowance word of the executing ERC-20. -/
abbrev tallow (s : ContractState) (a b : Address) : Uint256 := s.storageWords (.map2 1 a b)

def NotBalOrAllow (k : StorageKey) : Prop := (∀ a, k ≠ .map 0 a) ∧ (∀ a b, k ≠ .map2 1 a b)

theorem erc20_transfer_spec {dst : Address} {amt : Uint256} {s t : ContractState} {v : Bool}
    (h : Tokens.ERC20.transfer dst amt s = ContractResult.success v t) :
    amt ≤ tbal s s.sender ∧ dst ≠ zeroAddress ∧ s.sender ≠ zeroAddress ∧ v = true ∧
    OwnWorld s t ∧ t.thisAddress = s.thisAddress ∧
    (∀ k, NotBalOrAllow k → t.storageWords k = s.storageWords k) ∧
    (∀ a b, tallow t a b = tallow s a b) ∧
    (∀ a, tbal t a = xferMap (tbal s) s.sender dst amt a) := by
  simp only [Tokens.ERC20.transfer, Tokens.ERC20._transfer, Tokens.ERC20._beforeTokenTransfer,
    Tokens.ERC20._afterTokenTransfer, Contracts.emit, bind_assoc_c, pure_bind_c] at h
  vrun
  refine ⟨?_, ?_, ?_, rfl, ⟨fun c n => ?_, fun c k => ?_⟩, rfl, fun k hk => ?_, fun a b => ?_, fun a => ?_⟩
  all_goals try (obtain ⟨hk1, hk2⟩ := hk)
  all_goals simp_all [tbal, tallow, withEvent, mapState, ContractState.writeMap, ContractState.readMap,
    ContractState.storageMap, Tokens.ERC20._balances, xferMap]

theorem erc20_transferFrom_spec {f d : Address} {amt : Uint256} {s t : ContractState} {v : Bool}
    (h : Tokens.ERC20.transferFrom f d amt s = ContractResult.success v t) :
    amt ≤ tbal s f ∧ d ≠ zeroAddress ∧ f ≠ zeroAddress ∧ v = true ∧
    (tallow s f s.sender ≠ Tokens.ERC20.MAX_UINT256 → amt ≤ tallow s f s.sender) ∧
    OwnWorld s t ∧ t.thisAddress = s.thisAddress ∧
    (∀ k, NotBalOrAllow k → t.storageWords k = s.storageWords k) ∧
    (∀ a b, tallow t a b = if a = f ∧ b = s.sender ∧ tallow s f s.sender ≠ Tokens.ERC20.MAX_UINT256
        then Verity.EVM.Uint256.sub (tallow s f s.sender) amt else tallow s a b) ∧
    (∀ a, tbal t a = xferMap (tbal s) f d amt a) := by
  simp only [Tokens.ERC20.transferFrom, Tokens.ERC20._spendAllowance, Tokens.ERC20._approve,
    Tokens.ERC20._transfer, Tokens.ERC20._beforeTokenTransfer,
    Tokens.ERC20._afterTokenTransfer, Contracts.emit, bind_assoc_c, pure_bind_c, ite_bind_c] at h
  vrun
  all_goals
    refine ⟨?_, ?_, ?_, rfl, ?_, ⟨fun c n => ?_, fun c k => ?_⟩, rfl, fun k hk => ?_, fun a b => ?_, fun a => ?_⟩
    all_goals try (obtain ⟨hk1, hk2⟩ := hk)
    all_goals simp_all [tbal, tallow, withEvent, mapState, ContractState.writeMap, ContractState.readMap,
      ContractState.storageMap, ContractState.writeMap2, ContractState.readMap2, ContractState.storageMap2,
      Tokens.ERC20._balances, Tokens.ERC20._allowances, xferMap]

/-! ## Token hops from the strategy -/

/-- Underlying balance word of `a` as seen from a contract that is not the token. -/
abbrev ubal (s : ContractState) (U a : Address) : Uint256 := s.storageWords (.scoped U.toNat (.map 0 a))
abbrev uallow (s : ContractState) (U a b : Address) : Uint256 := s.storageWords (.scoped U.toNat (.map2 1 a b))

/-- Effect of a committed token hop from `s` (caller world restored, the
token's balance / allowance words replaced, everything else kept). -/
structure TokenHop (s s' : ContractState) (U : Address) (bal' : Address → Uint256)
    (allow' : Address → Address → Uint256) : Prop where
  hslot : ∀ n, s'.storageWords (.slot n) = s.storageWords (.slot n)
  hplain : ∀ k, k.isPlainNonSlot = true → s'.storageWords k = s.storageWords k
  hthis : s'.thisAddress = s.thisAddress
  hsender : s'.sender = s.sender
  hoc : ∀ c n, c ≠ s.thisAddress.toNat → c ≠ U.toNat →
    s'.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)
  hok : ∀ c k, c ≠ s.thisAddress.toNat → c ≠ U.toNat →
    s'.storageWords (.scoped c k) = s.storageWords (.scoped c k)
  htc : ∀ n, s'.storageWords (.contractSlot U.toNat n) = s.storageWords (.contractSlot U.toNat n)
  htk : ∀ k, k.isPlainNonSlot = true → NotBalOrAllow k →
    s'.storageWords (.scoped U.toNat k) = s.storageWords (.scoped U.toNat k)
  hbal : ∀ a, ubal s' U a = bal' a
  hallow : ∀ a b, uallow s' U a b = allow' a b

theorem tokenHop_of {s t : ContractState} {U : Address} (hSU : s.thisAddress.toNat ≠ U.toNat)
    (hw : OwnWorld (s.enterHop s.thisAddress U) t)
    (hk : ∀ k, NotBalOrAllow k → t.storageWords k = (s.enterHop s.thisAddress U).storageWords k) :
    TokenHop s (s.exitHop t s.thisAddress U) U (fun a => t.storageWords (.map 0 a))
      (fun a b => t.storageWords (.map2 1 a b)) where
  hslot n := exitHop_slot s t _ _ hSU hw n
  hplain k hk' := exitHop_plainNonSlot s t _ _ hSU hw k hk'
  hthis := rfl
  hsender := rfl
  hoc c n h1 h2 := exitHop_contractSlot_other s t _ _ hSU hw c h1 h2 n
  hok c k h1 h2 := exitHop_scoped_other s t _ _ hSU hw c h1 h2 k
  htc n := by
    rw [exitHop_contractSlot_callee s t _ _ hSU n, hk (.slot n) ⟨by simp, by simp⟩, enterHop_slot]
  htk k hp hn := by
    rw [exitHop_scoped_callee s t _ _ hSU k hp, hk k hn, enterHop_plainNonSlot _ _ _ k hp]
  hbal a := exitHop_scoped_callee s t _ _ hSU (.map 0 a) rfl
  hallow a b := exitHop_scoped_callee s t _ _ hSU (.map2 1 a b) rfl

theorem ne_of_toNat_ne {a b : Address} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (e ▸ rfl)

/-- `SafeERC20.safeTransfer` from the strategy (A2). -/
theorem safeTransfer_spec {ctx : Contracts.ExecutableCallContext} {U dst : Address} {amt : Uint256}
    {s s' : ContractState} {u : Unit} (hSU : s.thisAddress.toNat ≠ U.toNat)
    (h : IdleCreditVault._safeTransfer ctx U dst amt s = ContractResult.success u s') :
    amt ≤ ubal s U s.thisAddress ∧ dst ≠ zeroAddress ∧
    TokenHop s s' U (xferMap (ubal s U) s.thisAddress dst amt) (uallow s U) := by
  unfold IdleCreditVault._safeTransfer at h
  peel ok t1 h1
  obtain ⟨t, ht, rfl⟩ := (hopCall_success (ne_of_toNat_ne hSU)).mp h1
  obtain ⟨-, rfl⟩ := require_inv h
  obtain ⟨hb, hd, -, -, hw, -, hk, hal, hbal⟩ := erc20_transfer_spec ht
  have eb : ∀ a, tbal (s.enterHop s.thisAddress U) a = ubal s U a := fun a =>
    enterHop_plainNonSlot _ _ _ (.map 0 a) rfl
  have ea : ∀ a b, tallow (s.enterHop s.thisAddress U) a b = uallow s U a b := fun a b =>
    enterHop_plainNonSlot _ _ _ (.map2 1 a b) rfl
  have hT := tokenHop_of hSU hw hk
  refine ⟨?_, hd, ?_⟩
  · rw [← eb]; exact hb
  · refine { hT with hbal := fun a => ?_, hallow := fun a b => ?_ }
    · rw [hT.hbal a]; show tbal t a = _
      rw [hbal a]; simp only [xferMap, eb]; rfl
    · rw [hT.hallow a b]; show tallow t a b = _
      rw [hal, ea]

/-- `SafeERC20.safeTransferFrom` from the strategy (A2): the strategy is the spender. -/
theorem safeTransferFrom_spec {ctx : Contracts.ExecutableCallContext} {U f dst : Address} {amt : Uint256}
    {s s' : ContractState} {u : Unit} (hSU : s.thisAddress.toNat ≠ U.toNat)
    (h : IdleCreditVault._safeTransferFrom ctx U f dst amt s = ContractResult.success u s') :
    amt ≤ ubal s U f ∧ dst ≠ zeroAddress ∧ f ≠ zeroAddress ∧
    (uallow s U f s.thisAddress ≠ Tokens.ERC20.MAX_UINT256 → amt ≤ uallow s U f s.thisAddress) ∧
    TokenHop s s' U (xferMap (ubal s U) f dst amt)
      (fun a b => if a = f ∧ b = s.thisAddress ∧ uallow s U f s.thisAddress ≠ Tokens.ERC20.MAX_UINT256
        then Verity.EVM.Uint256.sub (uallow s U f s.thisAddress) amt else uallow s U a b) := by
  unfold IdleCreditVault._safeTransferFrom at h
  peel ok t1 h1
  obtain ⟨t, ht, rfl⟩ := (hopCall_success (ne_of_toNat_ne hSU)).mp h1
  obtain ⟨-, rfl⟩ := require_inv h
  obtain ⟨hb, hd, hf, -, hal0, hw, -, hk, hal, hbal⟩ := erc20_transferFrom_spec ht
  have eb : ∀ a, tbal (s.enterHop s.thisAddress U) a = ubal s U a := fun a =>
    enterHop_plainNonSlot _ _ _ (.map 0 a) rfl
  have ea : ∀ a b, tallow (s.enterHop s.thisAddress U) a b = uallow s U a b := fun a b =>
    enterHop_plainNonSlot _ _ _ (.map2 1 a b) rfl
  have hT := tokenHop_of hSU hw hk
  have es : (s.enterHop s.thisAddress U).sender = s.thisAddress := rfl
  refine ⟨?_, hd, hf, ?_, ?_⟩
  · rw [← eb]; exact hb
  · rw [← ea, ← es]; exact hal0
  · refine { hT with hbal := fun a => ?_, hallow := fun a b => ?_ }
    · rw [hT.hbal a]; show tbal t a = _
      rw [hbal a]; simp only [xferMap, eb]
    · rw [hT.hallow a b]; show tallow t a b = _
      rw [hal, ea, ea, es]

/-- `_erc20BalanceOf` from the strategy: the token's balance word, storage untouched. -/
theorem erc20BalanceOf_spec {U a : Address} {s s' : ContractState} {v : Uint256}
    (hSU : s.thisAddress.toNat ≠ U.toNat)
    (h : IdleCreditVault._erc20BalanceOf U a s = ContractResult.success v s') :
    v = ubal s U a ∧ s' = viewRet s s' := by
  unfold IdleCreditVault._erc20BalanceOf at h
  peel w t1 h1
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  obtain ⟨t, ht, rfl⟩ := (hopCallView_success (ne_of_toNat_ne hSU)).mp h1
  simp only [Tokens.ERC20.balanceOf] at ht
  obtain ⟨w', t2, h2, h3⟩ := bindM_success.mp ht
  obtain ⟨rfl, rfl⟩ := getMapping_inv h2
  obtain ⟨rfl, rfl⟩ := pure_success.mp h3
  exact ⟨enterHop_plainNonSlot _ _ _ (.map 0 a) rfl, rfl⟩

end ParetoCreditVault.Audit.Verity.Source.ClaimCore
