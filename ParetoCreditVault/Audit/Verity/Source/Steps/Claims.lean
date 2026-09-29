import ParetoCreditVault.Audit.Verity.Source.ClaimCore
import ParetoCreditVault.Audit.Verity.Source.StepsLinks
import ParetoCreditVault.Audit.Verity.Source.Fidelity

/-!
M3c: success summaries and frames for the generated claims/default bodies.
All arithmetic in the summaries is Uint256 arithmetic; successful execution
supplies the checked-arithmetic side conditions, rather than assuming them.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ParetoCreditVault.Audit.Verity.Source.Steps

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.ClaimCore

/-- Successful checked addition has the ordinary word sum as its result. -/
theorem checkedAdd_value {a b v : Uint256}
    (h : Verity.Stdlib.Math.safeAdd a b = some v) : v = a + b := by
  unfold Verity.Stdlib.Math.safeAdd at h
  dsimp only at h
  split at h <;> simp_all

/-- Successful checked multiplication has the ordinary word product as its result. -/
theorem checkedMul_value {a b v : Uint256}
    (h : Verity.Stdlib.Math.safeMul a b = some v) : v = a * b := by
  unfold Verity.Stdlib.Math.safeMul at h
  dsimp only at h
  split at h <;> simp_all

/-- Successful checked division has the ordinary word quotient as its result. -/
theorem checkedDiv_value {a b v : Uint256}
    (h : Verity.Stdlib.Math.safeDiv a b = some v) : v = a / b := by
  unfold Verity.Stdlib.Math.safeDiv at h
  split at h <;> simp_all

set_option hygiene false in
/-- Extend the shared execution tactic with generated mapping-struct primitives. -/
macro "claims_prim " hs:ident : tactic => `(tactic| first
  | vprim! $hs
  | (simp only [Contracts.structMemberAt, Contracts.setStructMemberAt,
      Contracts.getMappingN, Contracts.setMappingN, ContractResult.success.injEq] at $hs
     obtain ⟨rfl, rfl⟩ := $hs))

set_option hygiene false in
macro "claims_run" : tactic => `(tactic| repeat' (first
  | with_reducible (exact absurd h revertCustomError_not_success)
  | with_reducible (exact absurd hs revertCustomError_not_success)
  | (exfalso; contradiction)
  | (split at hs; try claims_prim hs)
  | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h; try claims_prim hs)
  | (split at h)
  | claims_prim h))

/-- The four APR0 receipt words in the generated mapping-struct channel. -/
abbrev apr0Word (s : ContractState) (user : Address) (offset : Nat) : Uint256 :=
  s.storageWords (.mapChain 219 [user.toNat] offset)

/-- Whether the open APR0 principal is settled by this call. -/
abbrev settlesApr0 (s : ContractState) (user : Address) : Prop :=
  apr0Word s user 0 ≠ 0 ∧ apr0Word s user 1 < s.readSlot 216

/-- The interest added on settling the open receipt. -/
def settlingInterest (s : ContractState) (user : Address) : Uint256 :=
  apr0Word s user 0 * s.readMapUint 220 (apr0Word s user 1) / 1000000000000000000

/-- Post-storage of APR0 settlement, expressed entirely using the pre-state. -/
def settledWords (s : ContractState) (user : Address) (k : StorageKey) : Uint256 :=
      if settlesApr0 s user then
        if k = .mapChain 219 [user.toNat] 0 then 0
        else if k = .mapChain 219 [user.toNat] 1 then 0
        else if k = .mapChain 219 [user.toNat] 2 then apr0Word s user 2 + apr0Word s user 0
        else if k = .mapChain 219 [user.toNat] 3 then apr0Word s user 3 + settlingInterest s user
        else s.storageWords k
      else s.storageWords k

/-- Exact storage of the generated APR0 settlement, including every untouched key. -/
theorem _settleApr0_success {user : Address} {s t : ContractState} {u : Unit}
    (h : IdleCreditVault._settleApr0 user s = ContractResult.success u t) :
    ∀ k, t.storageWords k = settledWords s user k := by
  simp only [IdleCreditVault._settleApr0, bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals
    repeat' first
      | (match goal with | h : Verity.Stdlib.Math.safeAdd _ _ = some _ |- _ => have hv := checkedAdd_value h; clear h; subst_vars)
      | (match goal with | h : Verity.Stdlib.Math.safeMul _ _ = some _ |- _ => have hv := checkedMul_value h; clear h; subst_vars)
      | (match goal with | h : Verity.Stdlib.Math.safeDiv _ _ = some _ |- _ => have hv := checkedDiv_value h; clear h; subst_vars)
    intro k
    simp_all [settledWords, settlesApr0, settlingInterest, apr0Word, ContractState.writeMapChain,
      ContractState.withStorageWords, ContractState.readMapChain, ContractState.readMapUint, ContractState.storageMapUint,
      IdleCreditVault.epochNumber, IdleCreditVault.apr0RateByEpoch, IdleCreditVault.ZERO]

/-- APR0 settlement preserves every key outside the four receipt words. -/
theorem _settleApr0_frame {user : Address} {s t : ContractState} {u : Unit}
    (h : IdleCreditVault._settleApr0 user s = ContractResult.success u t)
    (k : StorageKey)
    (h0 : k ≠ .mapChain 219 [user.toNat] 0)
    (h1 : k ≠ .mapChain 219 [user.toNat] 1)
    (h2 : k ≠ .mapChain 219 [user.toNat] 2)
    (h3 : k ≠ .mapChain 219 [user.toNat] 3) :
    t.storageWords k = s.storageWords k := by
  rw [_settleApr0_success h k]
  simp [settledWords, h0, h1, h2, h3]

/-- Receipt settlement preserves the call's addresses. -/
theorem _settleApr0_addresses {user : Address} {s t : ContractState} {u : Unit}
    (h : IdleCreditVault._settleApr0 user s = ContractResult.success u t) :
    t.thisAddress = s.thisAddress ∧ t.sender = s.sender := by
  simp only [IdleCreditVault._settleApr0, bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals exact ⟨rfl, rfl⟩

/-- A strategy-token burn changes exactly the user's balance and total supply.
The event journal is deliberately outside this storage statement. -/
theorem strategyBurn_success {user : Address} {amount : Uint256}
    {s t : ContractState} {u : Unit}
    (h : IdleCreditVault._burn user amount s = ContractResult.success u t) :
    user ≠ zeroAddress ∧ amount ≤ s.readMap 101 user ∧
    t.thisAddress = s.thisAddress ∧ t.sender = s.sender ∧
    ∀ k, t.storageWords k =
      if k = .slot 103 then Verity.EVM.Uint256.sub (s.readSlot 103) amount
      else if k = .map 101 user then Verity.EVM.Uint256.sub (s.readMap 101 user) amount
      else s.storageWords k := by
  simp only [IdleCreditVault._burn, IdleCreditVault._beforeTokenTransfer,
    IdleCreditVault._afterTokenTransfer, Contracts.emit, bind_assoc_c, pure_bind_c] at h
  vrun
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  all_goals simp_all [withEvent, mapState, ContractState.writeMap, ContractState.writeSlot,
    ContractState.readMap, ContractState.storageMap, ContractState.readSlot, ContractState.storage,
    IdleCreditVault._balances,
    IdleCreditVault._totalSupply]

/-- Principal receipts consumed by the funded claim, after settlement. -/
def fundedPrincipal (s : ContractState) (user : Address) : Uint256 :=
  settledWords s user (.mapChain 219 [user.toNat] 2) +
    settledWords s user (.mapChain 219 [user.toNat] 0)

/-- Interest paid by the funded claim. -/
def fundedInterest (s : ContractState) (user : Address) : Uint256 :=
  settledWords s user (.mapChain 219 [user.toNat] 3)

/-- Strategy-token burn excludes the separately settled APR0 interest. -/
def fundedBurn (s : ContractState) (user : Address) : Uint256 :=
  s.readMap 209 user + fundedPrincipal s user

/-- Underlying payout includes the APR0 interest. -/
def fundedAmount (s : ContractState) (user : Address) : Uint256 :=
  fundedBurn s user + fundedInterest s user

/-- Receipt and strategy-token post-values before the underlying-token hop.
This is a storage formula, not an executable replacement for the generated body. -/
def fundedWords (s : ContractState) (user : Address) (k : StorageKey) : Uint256 :=
  if (fundedPrincipal s user ≠ 0 ∨ fundedInterest s user ≠ 0) ∧
      (k = .mapChain 219 [user.toNat] 0 ∨ k = .mapChain 219 [user.toNat] 1 ∨
       k = .mapChain 219 [user.toNat] 2 ∨ k = .mapChain 219 [user.toNat] 3) then 0
  else if k = .map 209 user ∨ k = .map 215 user then 0
  else if k = .slot 103 then Verity.EVM.Uint256.sub (s.readSlot 103) (fundedBurn s user)
  else if k = .map 101 user then Verity.EVM.Uint256.sub (s.readMap 101 user) (fundedBurn s user)
  else settledWords s user k

/-- Strategy-local keys that a funded claim can write. -/
def FundedKey (user : Address) (k : StorageKey) : Prop :=
  k = .slot 103 ∨ k = .map 101 user ∨ k = .map 209 user ∨ k = .map 215 user ∨
  k = .mapChain 219 [user.toNat] 0 ∨ k = .mapChain 219 [user.toNat] 1 ∨
  k = .mapChain 219 [user.toNat] 2 ∨ k = .mapChain 219 [user.toNat] 3

/-- The accounting formula preserves every other storage key. -/
theorem fundedWords_frame (s : ContractState) (user : Address) (k : StorageKey)
    (hk : ¬ FundedKey user k) : fundedWords s user k = s.storageWords k := by
  simp only [FundedKey, not_or] at hk
  obtain ⟨h103, h101, h209, h215, h0, h1, h2, h3⟩ := hk
  simp [fundedWords, settledWords, h103, h101, h209, h215, h0, h1, h2, h3]

/-- Funded payments leave receipts/reserve untouched and move exactly the
underlying amount, including the zero-amount no-call branch. -/
theorem _transferFundedClaim_success {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState} {u : Unit}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._transferFundedClaim ctx user amount s = ContractResult.success u t) :
    (amount = 0 ∧ t = s) ∨
    (amount ≠ 0 ∧ amount ≤ ubal s (s.readAddrSlot 204) s.thisAddress ∧
      user ≠ zeroAddress ∧
      TokenHop s t (s.readAddrSlot 204)
        (xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user amount)
        (uallow s (s.readAddrSlot 204))) := by
  simp only [IdleCreditVault._transferFundedClaim, bind_assoc_c, pure_bind_c] at h
  vrun
  all_goals try (solve | simp_all)
  all_goals
    try
      have hb := erc20BalanceOf_spec hSU (by assumption)
      rcases hb with ⟨hv, ht⟩
      simp only [IdleCreditVault.underlyingToken] at ht hv
      rw [ht] at *
    match goal with
    | hp : IdleCreditVault._safeTransfer _ _ _ _ _ = ContractResult.success _ _ |- _ =>
      have hx := safeTransfer_spec (h := hp) (by simpa [viewRet] using hSU)
      right
      simpa [TokenHop, viewRet, ubal, uallow, IdleCreditVault.underlyingToken, *] using
        And.intro (by simpa using ‹¬ (amount == 0) = true› : amount ≠ 0) hx

/-- The payment helper preserves every strategy-local accounting channel;
its external-world frame and exact token movement are in the success summary. -/
theorem _transferFundedClaim_frame {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState} {u : Unit}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._transferFundedClaim ctx user amount s = ContractResult.success u t) :
    (∀ n, t.storageWords (.slot n) = s.storageWords (.slot n)) ∧
    (∀ k, k.isPlainNonSlot = true → t.storageWords k = s.storageWords k) ∧
    t.thisAddress = s.thisAddress ∧ t.sender = s.sender := by
  rcases _transferFundedClaim_success hSU h with ⟨_, rfl⟩ | ⟨_, _, _, ht⟩
  · exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  · exact ⟨ht.hslot, ht.hplain, ht.hthis, ht.hsender⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
