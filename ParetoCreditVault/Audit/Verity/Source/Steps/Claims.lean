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

/-- Successful checked subtraction has the ordinary word difference as its result. -/
theorem checkedSub_value {a b v : Uint256}
    (h : Verity.Stdlib.Math.safeSub a b = some v) : v = a - b := by
  unfold Verity.Stdlib.Math.safeSub at h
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

/-- Read inversion for an unpacked generated receipt word. -/
theorem receiptRead_inv {b o : Nat} {user : Address} {s t : ContractState} {v : Uint256}
    (h : Contracts.structMemberAt (α := Uint256) b o none user s = ContractResult.success v t) :
    v = s.readMapChain b [user.toNat] o ∧ t = s := by
  simp only [Contracts.structMemberAt, ContractResult.success.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- Write inversion for an unpacked generated receipt word. -/
theorem receiptWrite_inv {b o : Nat} {user : Address} {s t : ContractState} {v : Uint256} {u : Unit}
    (h : Contracts.setStructMemberAt b o none user v s = ContractResult.success u t) :
    t = s.writeMapChain b [user.toNat] o v := by
  simp only [Contracts.setStructMemberAt, ContractResult.success.injEq] at h
  exact h.2.symm

set_option hygiene false in
/-- Extend shared execution with receipt primitives and explicit arithmetic results. -/
macro "claims_prim " hs:ident : tactic => `(tactic| first
  | with_reducible (obtain ⟨hv, rfl⟩ := addU_success.mp $hs; obtain rfl := checkedAdd_value hv; try clear $hs)
  | with_reducible (obtain ⟨hv, rfl⟩ := subU_success.mp $hs; obtain rfl := checkedSub_value hv; try clear $hs)
  | with_reducible (obtain ⟨hv, rfl⟩ := mulU_success.mp $hs; obtain rfl := checkedMul_value hv; try clear $hs)
  | with_reducible (obtain ⟨hv, rfl⟩ := divU_success.mp $hs; obtain rfl := checkedDiv_value hv; try clear $hs)
  | with_reducible (obtain ⟨rfl, rfl⟩ := receiptRead_inv $hs; try clear $hs)
  | with_reducible (obtain rfl := receiptWrite_inv $hs; try clear $hs)
  | vprim! $hs)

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

set_option maxHeartbeats 2000000 in
/-- Exact storage of the generated APR0 settlement, including every untouched key. -/
theorem _settleApr0_success {user : Address} {s t : ContractState} {u : Unit}
    (h : IdleCreditVault._settleApr0 user s = ContractResult.success u t) :
    ∀ k, t.storageWords k = settledWords s user k := by
  simp only [IdleCreditVault._settleApr0, IdleCreditVault.structMember,
    IdleCreditVault.setStructMember, bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals
    intro k
    simp_all [settledWords, settlesApr0, settlingInterest, apr0Word, ContractState.writeMapChain,
      ContractState.withStorageWords, ContractState.readMapChain, ContractState.storageMapChain,
      ContractState.readMapUint, ContractState.storageMapUint,
      IdleCreditVault.epochNumber, IdleCreditVault.apr0RateByEpoch, IdleCreditVault.ZERO]
    all_goals split_ifs <;> simp_all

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
  simp only [IdleCreditVault._settleApr0, IdleCreditVault.structMember,
    IdleCreditVault.setStructMember, bind_assoc_c, pure_bind_c] at h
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

/-- Token storage effects ignore the journal changes of a preceding view call. -/
theorem tokenHop_view_base {s r t : ContractState} {U : Address}
    {bal : Address → Uint256} {allow : Address → Address → Uint256}
    (h : TokenHop (viewRet s r) t U bal allow) : TokenHop s t U bal allow :=
  ⟨h.hslot, h.hplain, h.hthis, h.hsender, h.hoc, h.hok, h.htc, h.htk, h.hbal, h.hallow⟩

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
  · obtain ⟨hv, ht⟩ := erc20BalanceOf_spec (h := hs) hSU
    rw [ht] at h
    have hx := safeTransfer_spec (h := h)
    have hy := hx hSU
    right
    exact ⟨by simpa using ‹¬ (amount == 0) = true›, hy.1, hy.2.1, tokenHop_view_base hy.2.2⟩
  · have hx := safeTransfer_spec (h := h) hSU
    right
    exact ⟨by simpa using ‹¬ (amount == 0) = true›, hx⟩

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

/-- A nonzero funded payment cannot consume the recovery reserve. -/
theorem _transferFundedClaim_reserve {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState} {u : Unit}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._transferFundedClaim ctx user amount s = ContractResult.success u t)
    (hn : amount ≠ 0) :
    s.readSlot 222 ≤ ubal s (s.readAddrSlot 204) s.thisAddress ∧
    amount ≤ ubal s (s.readAddrSlot 204) s.thisAddress - s.readSlot 222 := by
  simp only [IdleCreditVault._transferFundedClaim, bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals try (solve | simp_all)
  · obtain ⟨hbalance, hview⟩ := erc20BalanceOf_spec (h := hs) hSU
    simp only [IdleCreditVault.defaultRecoveryReserve, IdleCreditVault.underlyingToken] at *
    rw [← hbalance]
    simp only [Core.Uint256.le_def, Core.Uint256.lt_def] at *
    omega
  · have hb := (safeTransfer_spec (h := h) hSU).1
    simp_all [IdleCreditVault.defaultRecoveryReserve, IdleCreditVault.underlyingToken]

/-- Exact token effects of a funded payment from its accounting post-state. -/
def FundedPayment (s t : ContractState) (user : Address) (amount : Uint256) : Prop :=
  ((amount = 0 ∧ t = s) ∨
    (amount ≠ 0 ∧ amount ≤ ubal s (s.readAddrSlot 204) s.thisAddress ∧
      user ≠ zeroAddress ∧
      TokenHop s t (s.readAddrSlot 204)
        (xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user amount)
        (uallow s (s.readAddrSlot 204)))) ∧
  (amount ≠ 0 → s.readSlot 222 ≤ ubal s (s.readAddrSlot 204) s.thisAddress ∧
    amount ≤ ubal s (s.readAddrSlot 204) s.thisAddress - s.readSlot 222)

/-- Package token effects together with the reserve-protection guard. -/
theorem _transferFundedClaim_post {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState} {u : Unit}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._transferFundedClaim ctx user amount s = ContractResult.success u t) :
    FundedPayment s t user amount :=
  ⟨_transferFundedClaim_success hSU h, _transferFundedClaim_reserve hSU h⟩

/-- The amount and all accounting words are functions of the pre-state.
The intermediate state fixes the accounting before the token hop; it carries
no opaque execution premise. `FundedPayment` gives the final token balances
and the external-world frame. -/
def FundedPost (s t : ContractState) (user : Address) (amount : Uint256) : Prop :=
  amount = fundedAmount s user ∧ ∃ m : ContractState,
    (∀ k, m.storageWords k = fundedWords s user k) ∧
    m.thisAddress = s.thisAddress ∧ m.sender = s.sender ∧ FundedPayment m t user amount

/-- Eliminate the accounting intermediate: every final underlying balance
is given directly by the original balance map and the returned payout. -/
theorem fundedPost_balances {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : FundedPost s t user amount) (a : Address) :
    ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user amount a := by
  obtain ⟨hamt, m, hm, ha, _, hp⟩ := hf
  clear hamt
  have hU : m.readAddrSlot 204 = s.readAddrSlot 204 := by
    show wordToAddress (m.storageWords (.addr 204)) = wordToAddress (s.storageWords (.addr 204))
    rw [hm]
    simp [fundedWords, settledWords]
  have hbal : ∀ U a, ubal m U a = ubal s U a := by
    intro U a
    change m.storageWords (.scoped U.toNat (.map 0 a)) = s.storageWords (.scoped U.toNat (.map 0 a))
    rw [hm]
    simp [fundedWords, settledWords]
  rcases hp.1 with ⟨hz, rfl⟩ | ⟨_, _, _, ht⟩
  · rw [hbal]
    simp only [hz, xferMap]
    have hsub : ∀ x : Uint256, EVM.Uint256.sub x 0 = x := fun x => Core.Uint256.sub_zero x
    have hadd : ∀ x : Uint256, EVM.Uint256.add x 0 = x := fun x => Core.Uint256.add_zero x
    split_ifs <;> simp_all only [hz, hsub, hadd]
  · have he := ht.hbal a
    simpa only [hU, ha, xferMap, hbal] using he

set_option maxHeartbeats 4000000 in
/-- Generated funded claim: exact payout, receipts, strategy-token burn and
underlying-token movement. This holds for every executable call context;
the CDO view response affects eligibility, not the successful post-values. -/
theorem _claimFundedWithdrawRequest_success {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = ContractResult.success amount t) :
    FundedPost s t user amount := by
  unfold FundedPost
  simp only [IdleCreditVault._claimFundedWithdrawRequest, IdleCreditVault._cdoEpochEndDate,
    IdleCreditVault.structMember, IdleCreditVault.setStructMember, bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals
    obtain ⟨c, r, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ (by assumption)
    have he := _settleApr0_success (h := by assumption)
    have ha := _settleApr0_addresses (h := by assumption)
    have hb := strategyBurn_success (h := by assumption)
    have hp := _transferFundedClaim_post (h := by assumption)
    have hpaid := hp (by
      simpa [he, ha.1, ha.2, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, settledWords, withCallsRd, mapState, ContractState.readAddrSlot,
        ContractState.storageAddr, ContractState.writeMap, ContractState.writeSlot,
        ContractState.writeMapChain, ContractState.withStorageWords] using hSU)
    refine ⟨?_, _, ?_, ?_, ?_, hpaid⟩
    all_goals simp [he, ha.1, ha.2, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, fundedAmount, fundedBurn, fundedPrincipal, fundedInterest,
      fundedWords, settledWords, settlesApr0, settlingInterest, apr0Word, withCallsRd, mapState,
      ContractState.readMap, ContractState.storageMap, ContractState.readMapUint, ContractState.storageMapUint, ContractState.readMapChain,
      ContractState.storageMapChain, ContractState.readSlot, ContractState.storage,
      ContractState.writeMap, ContractState.writeSlot, ContractState.writeMapChain,
      ContractState.withStorageWords, IdleCreditVault.withdrawsRequests,
      IdleCreditVault.lastWithdrawRequest, IdleCreditVault.ZERO]
    all_goals try assumption
    all_goals
      -- Name the generated receipt-clearing guard, then discard unrelated
      -- execution hypotheses before the finite storage-key case split.
      run_tac Lean.Elab.Tactic.withMainContext do
        for d in ← Lean.getLCtx do
          let ty := if d.type.isAppOfArity ``Not 1 then d.type.appArg! else d.type
          if ty.isAppOfArity ``Eq 3 && (ty.getAppArgs[1]!).isAppOfArity ``Bool.or 2 then
            Lean.Elab.Tactic.liftMetaTactic1 fun g => g.rename d.fvarId `hc
            break
      simp [he, settledWords, settlesApr0, settlingInterest, apr0Word, withCallsRd,
        ContractState.readSlot, ContractState.storage, ContractState.readMapUint,
        ContractState.storageMapUint, ContractState.readMapChain, ContractState.storageMapChain] at hc
      clear * - hc
      intro k
      by_cases h0 : k = .mapChain 219 [user.toNat] 0
      · subst k; simp_all
      by_cases h1 : k = .mapChain 219 [user.toNat] 1
      · subst k; simp_all
      by_cases h2 : k = .mapChain 219 [user.toNat] 2
      · subst k; simp_all
      by_cases h3 : k = .mapChain 219 [user.toNat] 3
      · subst k; simp_all
      by_cases h209 : k = .map 209 user
      · subst k; simp_all
      by_cases h215 : k = .map 215 user
      · subst k; simp_all
      by_cases h103 : k = .slot 103
      · subst k; simp_all
      by_cases h101 : k = .map 101 user
      · subst k; simp_all
      simp_all

/-- All strategy-local keys outside the funded receipt/burn footprint are
unchanged, including reserve, recovery price and every finalized flag. -/
theorem _claimFundedWithdrawRequest_frame {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = ContractResult.success amount t)
    (k : StorageKey) (hplain : IsPlain k) (hkeep : ¬ FundedKey user k) :
    t.storageWords k = s.storageWords k := by
  obtain ⟨_, m, hm, _, _, hp⟩ := _claimFundedWithdrawRequest_success hSU h
  have he : t.storageWords k = m.storageWords k := by
    rcases hp.1 with ⟨_, rfl⟩ | ⟨_, _, _, ht⟩
    · rfl
    · rcases hplain with hs | hn
      · rw [hs]; exact ht.hslot _
      · exact ht.hplain k hn
  rw [he, hm k, fundedWords_frame s user k hkeep]

/-- Direct balance projection of the generated funded-claim summary. -/
theorem _claimFundedWithdrawRequest_balances {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = ContractResult.success amount t)
    (a : Address) :
    ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user (fundedAmount s user) a := by
  have hp := _claimFundedWithdrawRequest_success hSU h
  rw [← hp.1]
  exact fundedPost_balances hp a

end ParetoCreditVault.Audit.Verity.Source.Steps
