import ParetoCreditVault.Audit.Verity.Source.ClaimCore
import ParetoCreditVault.Audit.Verity.Source.StepsLinks
import ParetoCreditVault.Audit.Verity.Source.Fidelity
import ParetoCreditVault.Audit.Verity.Source.StepsCdo
import ParetoCreditVault.Audit.Verity.Source.Steps.RequestLinks
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochOps
import ParetoCreditVault.Audit.Verity.Source.Steps.StopEpoch
import ParetoCreditVault.Audit.Verity.Source.Steps.StopFinish
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Read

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

theorem checkedSub_bound {a b v : Uint256} (h : Stdlib.Math.safeSub a b = some v) : b ≤ a := by
  unfold Stdlib.Math.safeSub at h
  split at h
  · contradiction
  · simp only [Core.Uint256.le_def]; omega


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
  | (simp only [bind_assoc_c, pure_bind_c] at hs)
  | (split at hs; try claims_prim hs)
  | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h; try claims_prim hs)
  | (split at h)
  | claims_prim h))

set_option hygiene false in
macro "claims_to_pure" : tactic => `(tactic| repeat' (first
  | with_reducible (exact absurd h revertCustomError_not_success)
  | with_reducible (exact absurd hs revertCustomError_not_success)
  | (exfalso; contradiction)
  | (split at hs; try claims_prim hs)
  | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h; try claims_prim hs)
  | (split at h)))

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
def FundedPostWorld (s t : ContractState) (user : Address) (amount : Uint256) : Prop :=
  amount = fundedAmount s user ∧ ∃ m : ContractState,
    (∀ k, m.storageWords k = fundedWords s user k) ∧
    m.thisAddress = s.thisAddress ∧ m.sender = s.sender ∧ FundedPayment m t user amount

/-- Faithful-context eligibility for Solidity L326. Arbitrary contexts still
have the world summary; this guard is activated by the deployment refinement. -/
def FundedPost (ctx : Contracts.ExecutableCallContext) (s t : ContractState)
    (user : Address) (amount : Uint256) : Prop :=
  FundedPostWorld s t user amount ∧
  (RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204) →
    s.thisAddress ≠ s.readAddrSlot 205 →
    s.storageWords (.contractSlot (s.readAddrSlot 205).toNat Cdo.IdleCDOEpochVariant.epochEndDate.slot) = 0 ∨
      s.readMap IdleCreditVault.lastWithdrawRequest.slot user < s.readSlot IdleCreditVault.epochNumber.slot)

/-- Eliminate the accounting intermediate: every final underlying balance
is given directly by the original balance map and the returned payout. -/
theorem fundedPost_balances {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : FundedPost ctx s t user amount) (a : Address) :
    ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user amount a := by
  obtain ⟨hamt, m, hm, ha, _, hp⟩ := hf.1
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
theorem _claimFundedWithdrawRequest_world {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = ContractResult.success amount t) :
    FundedPostWorld s t user amount := by
  unfold FundedPostWorld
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

theorem _claimFundedWithdrawRequest_eligibility {ctx : Contracts.ExecutableCallContext} {s t : ContractState}
    {user : Address} {amount : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = .success amount t) :
    s.storageWords (.contractSlot (s.readAddrSlot 205).toNat Cdo.IdleCDOEpochVariant.epochEndDate.slot) = 0 ∨
    s.readMap IdleCreditVault.lastWithdrawRequest.slot user < s.readSlot IdleCreditVault.epochNumber.slot := by
  simp only [IdleCreditVault._claimFundedWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  peel cdo q1 hcdo
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hcdo
  peel endDate q2 hend
  have hv := request_endDate_value href hne hend
  simp only [IdleCreditVault._cdoEpochEndDate] at hend
  rw [bindM_success] at hend
  obtain ⟨v,qend,hcall,hend⟩ := hend
  obtain ⟨rfl,rfl⟩ := pure_success.mp hend
  obtain ⟨c,r,rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hcall
  peel epoch q3 hepoch
  obtain ⟨rfl,rfl⟩ := getStorage_inv hepoch
  peel last q4 hlast
  obtain ⟨rfl,rfl⟩ := getMapping_inv hlast
  split at h
  · peel bad q hbad; exact absurd hbad revertCustomError_not_success
  · simp only [Bool.and_eq_true,Bool.not_eq_true,Core.Uint256.le_def] at *
    simp only [IdleCreditVault.epochNumber,IdleCreditVault.lastWithdrawRequest,
      Cdo.IdleCDOEpochVariant.epochEndDate,withCallsRd_readSlot,withCallsRd] at *
    change q1.storageWords (.contractSlot (q1.readAddrSlot 205).toNat 290) = 0 ∨ q1.readMap 215 user < q1.readSlot 216
    by_cases he : v = 0
    · left; exact hv.symm.trans he
    · right
      simp only [Core.Uint256.lt_def]
      simp_all [withCallsRd,ContractState.readMap,ContractState.storageMap,
        ContractState.readSlot,ContractState.storage]

theorem _claimFundedWithdrawRequest_success {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = .success amount t) :
    FundedPost ctx s t user amount :=
  ⟨_claimFundedWithdrawRequest_world hSU h,
    fun href hne => _claimFundedWithdrawRequest_eligibility href hne h⟩

/-- All strategy-local keys outside the funded receipt/burn footprint are
unchanged, including reserve, recovery price and every finalized flag. -/
theorem _claimFundedWithdrawRequest_frame {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = ContractResult.success amount t)
    (k : StorageKey) (hplain : IsPlain k) (hkeep : ¬ FundedKey user k) :
    t.storageWords k = s.storageWords k := by
  obtain ⟨_, m, hm, _, _, hp⟩ := (_claimFundedWithdrawRequest_success hSU h).1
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
  rw [← hp.1.1]
  exact fundedPost_balances hp a

set_option maxHeartbeats 2000000 in
/-- The strategy recovery finalizer preserves its caller's world and both
strategy token address fields. This is the wiring frame needed by the CDO. -/
theorem finalizeDefaultRecovery_wiring_frame (x : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (source : Address) :
    Hoare (StepsStrategy.stratFrm x)
      (IdleCreditVault.finalizeDefaultRecovery ctx amount source) := by
  simp -zeta only [IdleCreditVault.finalizeDefaultRecovery, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._ensureDefaultRecoveryInitialized, IdleCreditVault._cdoEpochEndDate,
    IdleCreditVault._cdoDefaulted, IdleCreditVault._cdoGetContractValue,
    IdleCreditVault._defaultActiveInterestBasis,
    IdleCreditVault._defaultBBBasis, IdleCreditVault._defaultPrefundedInstantReserve,
    IdleCreditVault.defaultPendingClaimBasis, IdleCreditVault._cdoExpectedEpochInterest,
    IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoFee,
    IdleCreditVault._cdoLastNAVAA, IdleCreditVault._cdoLastNAVBB,
    IdleCreditVault._cdoTrancheAPRSplitRatio, IdleCreditVault._safeTransferFrom,
    IdleCreditVault._burn, IdleCreditVault._mint, IdleCreditVault._beforeTokenTransfer,
    IdleCreditVault._afterTokenTransfer]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | (apply StepsStrategy.hop_mapOnly (StepsStrategy.erc20_transferFrom_mapOnly _ _ _); apply StepsStrategy.utok_ne; assumption)
    | strat_hop
    | exact StepsStrategy.stratFrm_writeSlot _ _ _
    | exact StepsStrategy.stratFrm_writeMapUint _ _ _ _
    | exact StepsStrategy.stratFrm_writeMap2 _ _ _ _ _
    | exact StepsStrategy.stratFrm_mapState _ _ _ _
    | exact StepsStrategy.stratFrm_withEvent _
    | exact StepsStrategy.stratFrm_withCallsRd _

/-- Setting the scaled APR through the bound strategy preserves all CDO
accounting words selected by the caller, together with deployment wiring. -/
theorem _setScaledApr_frame (strat tok : Address) (keep : Nat → Prop) (ctx : Contracts.ExecutableCallContext) (apr : Uint256) :
    Hoare (StepsCdo.cdoFrm strat tok keep) (Cdo.IdleCDOEpochVariant._setScaledApr ctx apr) := by
  simp only [Cdo.IdleCDOEpochVariant._setScaledApr,
    Cdo.IdleCDOEpochVariant._strategySetAprsWithBuffer]
  repeat' hoare_step
  obtain ⟨s, hI, rfl⟩ := ha
  rw [hI.strat_eq]
  exact StepsCdo.cdo_hop_strategy (fun x => StepsStrategy.setAprsWithBuffer_frame x _ _ _ _)

/-- The owner/manager check only reads state and performs a view call. -/
theorem _checkOnlyOwnerOrManager_frame (strat tok : Address) (keep : Nat → Prop) :
    Hoare (StepsCdo.cdoFrm strat tok keep) Cdo.IdleCDOEpochVariant._checkOnlyOwnerOrManager := by
  simp only [Cdo.IdleCDOEpochVariant._checkOnlyOwnerOrManager, Cdo.IdleCDOEpochVariant.owner,
    Cdo.IdleCDOEpochVariant._strategyManager, Cdo.IdleCDOEpochVariant._checkNotAllowed]
  repeat' hoare_step
  all_goals exact StepsCdo.cdo_viewRet

/-- Successful checked signed multiplication does not change state. -/
theorem hoare_mulI (F : Frm) (a b : Core.Int256) :
    Hoare F (Verity.Stdlib.Math.mulPanic a b : Contract Core.Int256) :=
  Hoare.stateless fun _ _ _ h => (mulI_success.mp h).2

/-- Successful checked signed division does not change state. -/
theorem hoare_divI (F : Frm) (a b : Core.Int256) :
    Hoare F (Verity.Stdlib.Math.divPanic a b : Contract Core.Int256) :=
  Hoare.stateless fun _ _ _ h => (divI_success h).2.2.2

/-- The CDO scalar footprint of default finalization, including accounting
and the emergency-shutdown branch of the inherited accounting helper. -/
def FinalizeCdoKeep (n : Nat) : Prop :=
  n ∉ [51, 204, 218, 220, 221, 222, 223, 225, 227, 241, 243, 1211023,
    1286001, 1286002, 287, 289, 290, 294, 296, 1296001]

private theorem _updateSplitRatio_cdo_frame (strat tok : Address) (keep : Nat → Prop)
    (h218 : ¬ keep 218) (ratio : Uint256) :
    Hoare (StepsCdo.cdoFrm strat tok keep) (Cdo.IdleCDOEpochVariant._updateSplitRatio ratio) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant._updateSplitRatio,
    Cdo.IdleCDOCreditVault._updateSplitRatio]
  repeat' hoare_step
  all_goals exact StepsCdo.cdo_writeSlot _ _ h218 (by decide)

/-- Skimming donated underlying assets preserves CDO-local accounting and wiring. -/
theorem _skimDonatedAssets_frame (strat tok : Address) (keep : Nat → Prop)
    (ctx : Contracts.ExecutableCallContext) :
    Hoare (StepsCdo.cdoFrm strat tok keep) (Cdo.IdleCDOEpochVariant._skimDonatedAssets ctx) := by
  simp only [Cdo.IdleCDOEpochVariant._skimDonatedAssets,
    Cdo.IdleCDOEpochVariant._contractTokenBalance, Cdo.IdleCDOEpochVariant._transferUnderlyings,
    Cdo.IdleCDOEpochVariant._safeTransfer]
  repeat' hoare_step
  all_goals first
    | exact StepsCdo.cdo_withCallsRd
    | exact StepsCdo.cdo_viewRet
    | (apply StepsCdo.cdo_hop_token (StepsStrategy.erc20_transfer_mapOnly _ _); assumption)

set_option maxHeartbeats 4000000 in
/-- The inherited accounting update changes only the declared CDO footprint. -/
theorem _forceUpdateAccounting_frame (strat tok : Address)
    (ctx : Contracts.ExecutableCallContext) :
    Hoare (StepsCdo.cdoFrm strat tok FinalizeCdoKeep)
      (Cdo.IdleCDOEpochVariant._forceUpdateAccounting ctx) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant._forceUpdateAccounting,
    Cdo.IdleCDOEpochVariant._updateAccounting, Cdo.IdleCDOEpochVariant._accrueManagementFee,
    Cdo.IdleCDOEpochVariant._managedContractValue, Cdo.IdleCDOEpochVariant._calculateManagementFee,
    Cdo.IdleCDOEpochVariant._strategyEpochNumber,
    Cdo.IdleCDOEpochVariant.getContractValue, Cdo.IdleCDOEpochVariant._contractTokenBalance,
    Cdo.IdleCDOEpochVariant._erc20BalanceOf, Cdo.IdleCDOEpochVariant._virtualPriceAux,
    Cdo.IdleCDOEpochVariant._trancheSupply, Cdo.IdleCDOEpochVariant._tranchePrice,
    Cdo.IdleCDOEpochVariant._emergencyShutdown, Cdo.IdleCDOEpochVariant.paused,
    Cdo.IdleCDOEpochVariant._pause, Cdo.IdleCDOEpochVariant._msgSender]
  repeat' (first | apply_assumption | exact _updateSplitRatio_cdo_frame _ _ _ (by unfold FinalizeCdoKeep; decide) _ | exact hoare_mulI _ _ _ | exact hoare_divI _ _ _ | hoare_jp | hoare_step)
  all_goals first
    | exact StepsCdo.cdo_withCallsRd
    | exact StepsCdo.cdo_viewRet
    | exact StepsCdo.cdo_withEvent
    | exact StepsCdo.cdo_writeSlot _ _ (by unfold FinalizeCdoKeep; decide) (by decide)

/-- Default finalization preserves every CDO scalar outside its declared
footprint, all address fields, and the strategy/underlying wiring. -/
theorem finalizeDefault_frame (strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (source : Address) :
    Hoare (StepsCdo.cdoFrm strat tok FinalizeCdoKeep)
      (Cdo.IdleCDOEpochVariant.finalizeDefault ctx amount source) := by
  simp only [Cdo.IdleCDOEpochVariant.finalizeDefault,
    Cdo.IdleCDOEpochVariant._strategyFinalizeDefaultRecovery,
    Cdo.IdleCDOEpochVariant._contractTokenBalance]
  repeat' (first
    | exact _checkOnlyOwnerOrManager_frame _ _ _
    | exact _skimDonatedAssets_frame _ _ _ _
    | exact _forceUpdateAccounting_frame _ _ _
    | exact _setScaledApr_frame _ _ _ _ _
    | hoare_step)
  all_goals first
    | exact StepsCdo.cdo_withCallsRd
    | exact StepsCdo.cdo_viewRet
    | exact StepsCdo.cdo_writeSlot _ _ (by unfold FinalizeCdoKeep; decide) (by decide)
    | (obtain ⟨s, hI, rfl⟩ := ha
       rw [hI.strat_eq]
       exact StepsCdo.cdo_hop_strategy (fun x => finalizeDefaultRecovery_wiring_frame x ctx amount source))

/-- Apply a verified execution frame with its success equation first. -/
theorem hoare_result {F : Frm} {α : Type} {body : Contract α}
    {s t : ContractState} {v : α} (hb : Hoare F body)
    (h : body s = ContractResult.success v t) (hI : F.I s) : F.R s t ∧ F.I t :=
  hb s v t hI h

/-- A local scalar write outside the programmable-borrower flag preserves wiring. -/
theorem cdoInv_writeSlot {strat tok : Address} {s : ContractState} {n : Nat} {v : Uint256}
    (hn : n ≠ StepsCdo.pbSlot) (hI : StepsCdo.CdoInv strat tok s) :
    StepsCdo.CdoInv strat tok (s.writeSlot n v) :=
  (StepsCdo.cdo_writeSlot (keep := fun _ => False) n v (by simp) hn s hI).2

/-- View-call journals do not change deployment wiring. -/
theorem cdoInv_withCallsRd {strat tok : Address} {s : ContractState}
    {c : List ExternalCall} {r : List Nat} (hI : StepsCdo.CdoInv strat tok s) :
    StepsCdo.CdoInv strat tok (withCallsRd s c r) :=
  (StepsCdo.cdo_withCallsRd (keep := fun _ => False) s c r hI).2

/-- Successful default finalization closes the epoch and enables the generated
post-default withdrawal modes. Recovery accounting is summarized separately. -/
theorem finalizeDefault_epochModes {strat tok : Address} {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {source : Address} {s t : ContractState} {u : Unit}
    (hI : StepsCdo.CdoInv strat tok s)
    (h : Cdo.IdleCDOEpochVariant.finalizeDefault ctx amount source s = ContractResult.success u t) :
    t.readSlot 289 = 0 ∧ t.readSlot 294 = 0 ∧
    t.readSlot 1286001 = 1 ∧ t.readSlot 1286002 = 1 ∧
    t.readSlot 296 = 1 ∧ t.readSlot 1296001 = 1 ∧
    t.readSlot 287 = 0 ∧ t.readSlot 290 = 0 := by
  simp only [Cdo.IdleCDOEpochVariant.finalizeDefault,
    Cdo.IdleCDOEpochVariant._strategyFinalizeDefaultRecovery,
    Cdo.IdleCDOEpochVariant._contractTokenBalance, bind_assoc_c, pure_bind_c] at h
  claims_run
  obtain ⟨c, r, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ (by assumption)
  have hc := hoare_result (_checkOnlyOwnerOrManager_frame strat tok FinalizeCdoKeep)
    (by assumption) hI
  have hk := hoare_result (_skimDonatedAssets_frame strat tok FinalizeCdoKeep ctx)
    (by assumption) hc.2
  simp only [hk.2.strat_eq] at *
  have hr := hoare_result (StepsCdo.cdo_hop_strategy (strat := strat) (tok := tok)
    (keep := FinalizeCdoKeep) (fun x => finalizeDefaultRecovery_wiring_frame x ctx amount source))
    (by assumption) hk.2
  have ha := hoare_result (_forceUpdateAccounting_frame strat tok ctx) (by assumption) (by
    repeat' (first | exact hr.2 | apply cdoInv_withCallsRd | (apply cdoInv_writeSlot; on_goal 1 => decide)))
  have hf := hoare_result (_setScaledApr_frame strat tok (fun _ => True) ctx 0) (by assumption) (by
    repeat' (first | exact ha.2 | apply cdoInv_withCallsRd | (apply cdoInv_writeSlot; on_goal 1 => decide)))
  have hw := fun n => hf.1.keep_eq n (Or.inl trivial)
  simp only [hw]
  simp [ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
    ContractState.withStorageWords, Cdo.IdleCDOEpochVariant.expectedEpochInterest,
    Cdo.IdleCDOEpochVariant.pendingWithdrawFees, Cdo.IdleCDOEpochVariant.allowAAWithdrawRequest,
    Cdo.IdleCDOEpochVariant.allowBBWithdrawRequest, Cdo.IdleCDOEpochVariant.allowInstantWithdraw,
    Cdo.IdleCDOEpochVariant.disableInstantWithdraw, Cdo.IdleCDOEpochVariant.epochDuration,
    Cdo.IdleCDOEpochVariant.epochEndDate]

/-- Reserving recovery funds increments only the reserve, and requires both
CDO authorization and an unfinalized recovery. -/
theorem reserveDefaultRecovery_success {amount : Uint256} {s t : ContractState} {u : Unit}
    (h : IdleCreditVault.reserveDefaultRecovery amount s = ContractResult.success u t) :
    s.sender = s.readAddrSlot 205 ∧ s.readSlot 225 = 0 ∧
    t = s.writeSlot 222 (s.readSlot 222 + amount) := by
  simp only [IdleCreditVault.reserveDefaultRecovery, IdleCreditVault._onlyIdleCDO,
    bind_assoc_c, pure_bind_c] at h
  claims_run
  obtain ⟨_, rfl⟩ := pure_success.mp hs
  simp_all [IdleCreditVault.idleCDO, IdleCreditVault.defaultRecoveryFinalized,
    IdleCreditVault.defaultRecoveryReserve]

/-- Reserving funds preserves every other raw storage key and every external token balance. -/
theorem reserveDefaultRecovery_frame {amount : Uint256} {s t : ContractState} {u : Unit}
    (h : IdleCreditVault.reserveDefaultRecovery amount s = ContractResult.success u t)
    (k : StorageKey) (hk : k ≠ .slot 222) : t.storageWords k = s.storageWords k := by
  rw [(reserveDefaultRecovery_success h).2.2]
  simp [ContractState.writeSlot, ContractState.withStorageWords, hk]

/-- The prefunded instant reserve is the excess of epoch claims over unfunded
pending instant withdrawals; a zero pending amount returns zero. -/
def prefundedInstantReserve (s : ContractState) : Uint256 :=
  if s.readSlot 212 = 0 then 0
  else if s.readMapUint 229 (s.readSlot 216) > s.readSlot 212 then
    s.readMapUint 229 (s.readSlot 216) - s.readSlot 212
  else 0

theorem _defaultPrefundedInstantReserve_success {s t : ContractState} {v : Uint256}
    (h : IdleCreditVault._defaultPrefundedInstantReserve s = ContractResult.success v t) :
    v = prefundedInstantReserve s ∧ t = s := by
  simp only [IdleCreditVault._defaultPrefundedInstantReserve, bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals simp_all [prefundedInstantReserve, IdleCreditVault.pendingInstantWithdraws,
    IdleCreditVault.instantWithdrawClaimsByEpoch, IdleCreditVault.epochNumber]

theorem _defaultPrefundedInstantReserve_frame {s t : ContractState} {v : Uint256}
    (h : IdleCreditVault._defaultPrefundedInstantReserve s = ContractResult.success v t) : t = s :=
  (_defaultPrefundedInstantReserve_success h).2

/-- Normal pending claims plus the full epoch instant-claim basis when an
instant withdrawal remains pending. -/
def pendingClaimBasis (s : ContractState) : Uint256 :=
  if s.readSlot 212 ≠ 0 then s.readSlot 211 + s.readMapUint 229 (s.readSlot 216)
  else s.readSlot 211

theorem defaultPendingClaimBasis_success {s t : ContractState} {v : Uint256}
    (h : IdleCreditVault.defaultPendingClaimBasis s = ContractResult.success v t) :
    v = pendingClaimBasis s ∧ t = s := by
  simp only [IdleCreditVault.defaultPendingClaimBasis, bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals simp_all [pendingClaimBasis, IdleCreditVault.pendingWithdraws,
    IdleCreditVault.pendingInstantWithdraws, IdleCreditVault.instantWithdrawClaimsByEpoch,
    IdleCreditVault.epochNumber]

theorem defaultPendingClaimBasis_frame {s t : ContractState} {v : Uint256}
    (h : IdleCreditVault.defaultPendingClaimBasis s = ContractResult.success v t) : t = s :=
  (defaultPendingClaimBasis_success h).2

/-- A deployment link table may add bindings but must preserve every Pareto
binding. The fallback executable context is unrestricted. -/
def RefinesParetoLinks (C S U : Address) (links : Links.LinkTable) : Prop :=
  ∀ name target body, Links.paretoLinks C S U name target = some body →
    links name target = some body

/-- A field read remains faithful under any fallback context and link-table
extension that retains the selected generated field binding. -/
theorem cdoWordField_refined {ctx : Contracts.ExecutableCallContext} {links : Links.LinkTable}
    {C : Address} {name : String} {fld : StorageSlot Uint256}
    {inst : Contracts.ExternalResult Uint256}
    (hinst : ∀ w : Uint256, inst.fromWords [w] = w)
    (hl : links name C = some (Links.wordFieldLink fld))
    {s t : ContractState} {v : Uint256} {sid : Nat}
    (h : @Contracts.externalStaticCallContractWordsTo Uint256 inst name C [].flatten
      (ctx.withLinks links).adversary 1 sid s = ContractResult.success v t)
    (hne : s.thisAddress ≠ C) :
    v = s.storageWords (.contractSlot C.toNat fld.slot) := by
  have hres : (ctx.withLinks links).adversary.result
      (Contracts.linkedCallSite name [].flatten 1 .staticcall C.toNat 0 [] sid) s =
      .success [(s.storageWords (.contractSlot C.toNat fld.slot)).val] := by
    simp only [Contracts.ExecutableCallContext.withLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
      Contracts.linkedCallSite, StepsLinks.addr_ofNat_toNat, hl]
    rw [Contract.hopCallView_of_ne _ _ _ hne]
    rfl
  have hv := staticCall_value _ _ _ _ _ _ _ _ _ _ hres h
  rw [hv]
  simp only [List.take, List.map, hinst]
  apply Core.Uint256.ext
  simp only [Core.Uint256.val_ofNat]
  exact Nat.mod_eq_of_lt (s.storageWords _).isLt

/-- CDO words as visible from the strategy's parked external world. -/
abbrev cdoWord (s : ContractState) (C : Address) (n : Nat) : Uint256 :=
  s.storageWords (.contractSlot C.toNat n)

/-- The active interest basis is expected interest minus pending fees and
then the CDO fee on that difference, with a zero floor before subtraction. -/
def activeInterestBasis (s : ContractState) (C : Address) : Uint256 :=
  if cdoWord s C 289 ≤ cdoWord s C 294 then 0
  else (cdoWord s C 289 - cdoWord s C 294) -
    (cdoWord s C 289 - cdoWord s C 294) * cdoWord s C 227 / 100000

theorem _defaultActiveInterestBasis_success {ctx : Contracts.ExecutableCallContext}
    {links : Links.LinkTable} {C S U : Address} {s t : ContractState} {v : Uint256}
    (hl : RefinesParetoLinks C S U links) (hne : s.thisAddress ≠ C)
    (h : IdleCreditVault._defaultActiveInterestBasis (ctx.withLinks links) C s =
      ContractResult.success v t) : v = activeInterestBasis s C ∧ Frame s t := by
  simp only [IdleCreditVault._defaultActiveInterestBasis,
    IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoPendingWithdrawFees,
    IdleCreditVault._cdoFee, bind_assoc_c, pure_bind_c] at h
  peel interest s1 h1
  have e1 := cdoWordField_refined (name := "IIdleCDOEpochVariant.expectedEpochInterest") (fld := Cdo.IdleCDOEpochVariant.expectedEpochInterest)
    (fun _ => rfl) (hl _ _ _ (by simp [Links.paretoLinks, Links.cdoLinks])) h1 hne
  subst interest
  obtain ⟨c1, r1, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h1
  peel fees s2 h2
  have e2 := cdoWordField_refined (name := "IIdleCDOEpochVariant.pendingWithdrawFees") (fld := Cdo.IdleCDOEpochVariant.pendingWithdrawFees)
    (fun _ => rfl) (hl _ _ _ (by simp [Links.paretoLinks, Links.cdoLinks])) h2 hne
  subst fees
  obtain ⟨c2, r2, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h2
  claims_run
  all_goals try (solve | (refine ⟨?_, ⟨_, _, rfl⟩⟩; simp_all [activeInterestBasis, cdoWord,
    withCallsRd, Cdo.IdleCDOEpochVariant.expectedEpochInterest, Cdo.IdleCDOEpochVariant.pendingWithdrawFees]))
  have ef := cdoWordField_refined (name := "IIdleCDOEpochVariant.fee") (fld := Cdo.IdleCDOEpochVariant.fee)
    (fun _ => rfl) (hl _ _ _ (by simp [Links.paretoLinks, Links.cdoLinks])) hs hne
  obtain ⟨cf, rf, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs
  constructor
  · simp_all [activeInterestBasis, cdoWord, withCallsRd, Cdo.IdleCDOEpochVariant.fee,
      Cdo.IdleCDOEpochVariant.expectedEpochInterest, Cdo.IdleCDOEpochVariant.pendingWithdrawFees,
      IdleCreditVault.FULL_ALLOC]
  · exact ⟨_, _, rfl⟩

theorem _defaultActiveInterestBasis_frame {ctx : Contracts.ExecutableCallContext}
    {links : Links.LinkTable} {C S U : Address} {s t : ContractState} {v : Uint256}
    (hl : RefinesParetoLinks C S U links) (hne : s.thisAddress ≠ C)
    (h : IdleCreditVault._defaultActiveInterestBasis (ctx.withLinks links) C s =
      ContractResult.success v t) : Frame s t :=
  (_defaultActiveInterestBasis_success hl hne h).2

/-- BB's recovery basis combines its share of active principal and the
BB share of active interest. Degenerate NAV cases follow the source branches. -/
def bbRecoveryBasis (s : ContractState) (C : Address) (balance interest : Uint256) : Uint256 :=
  if cdoWord s C 223 = 0 ∨ balance + interest = 0 then 0
  else if cdoWord s C 222 = 0 then balance + interest
  else balance * cdoWord s C 223 / (cdoWord s C 222 + cdoWord s C 223) +
    interest * (100000 - cdoWord s C 218) / 100000

theorem _defaultBBBasis_success {ctx : Contracts.ExecutableCallContext}
    {links : Links.LinkTable} {C S U : Address} {balance interest : Uint256}
    {s t : ContractState} {v : Uint256}
    (hl : RefinesParetoLinks C S U links) (hne : s.thisAddress ≠ C)
    (h : IdleCreditVault._defaultBBBasis (ctx.withLinks links) C balance interest s =
      ContractResult.success v t) : v = bbRecoveryBasis s C balance interest ∧ Frame s t := by
  simp only [IdleCreditVault._defaultBBBasis, IdleCreditVault._cdoLastNAVAA,
    IdleCreditVault._cdoLastNAVBB, IdleCreditVault._cdoTrancheAPRSplitRatio,
    bind_assoc_c, pure_bind_c] at h
  peel aa s1 h1
  have e1 := cdoWordField_refined (name := "IIdleCDOEpochVariant.lastNAVAA")
    (fld := Cdo.IdleCDOEpochVariant.lastNAVAA) (fun _ => rfl)
    (hl _ _ _ (by simp [Links.paretoLinks, Links.cdoLinks])) h1 hne
  subst aa
  obtain ⟨c1, r1, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h1
  peel bb s2 h2
  have e2 := cdoWordField_refined (name := "IIdleCDOEpochVariant.lastNAVBB")
    (fld := Cdo.IdleCDOEpochVariant.lastNAVBB) (fun _ => rfl)
    (hl _ _ _ (by simp [Links.paretoLinks, Links.cdoLinks])) h2 hne
  subst bb
  obtain ⟨c2, r2, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h2
  claims_run
  all_goals try (solve | (refine ⟨?_, ⟨_, _, rfl⟩⟩; simp_all [bbRecoveryBasis, cdoWord,
    withCallsRd, Cdo.IdleCDOEpochVariant.lastNAVAA, Cdo.IdleCDOEpochVariant.lastNAVBB]))
  have er := cdoWordField_refined (name := "IIdleCDOEpochVariant.trancheAPRSplitRatio")
    (fld := Cdo.IdleCDOEpochVariant.trancheAPRSplitRatio) (fun _ => rfl)
    (hl _ _ _ (by simp [Links.paretoLinks, Links.cdoLinks])) hs hne
  obtain ⟨cr, rr, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs
  constructor
  · simp_all [bbRecoveryBasis, cdoWord, withCallsRd, Cdo.IdleCDOEpochVariant.lastNAVAA,
      Cdo.IdleCDOEpochVariant.lastNAVBB, Cdo.IdleCDOEpochVariant.trancheAPRSplitRatio,
      IdleCreditVault.FULL_ALLOC]
  · exact ⟨_, _, rfl⟩

theorem _defaultBBBasis_frame {ctx : Contracts.ExecutableCallContext}
    {links : Links.LinkTable} {C S U : Address} {balance interest : Uint256}
    {s t : ContractState} {v : Uint256}
    (hl : RefinesParetoLinks C S U links) (hne : s.thisAddress ≠ C)
    (h : IdleCreditVault._defaultBBBasis (ctx.withLinks links) C balance interest s =
      ContractResult.success v t) : Frame s t := (_defaultBBBasis_success hl hne h).2

/-- Split a contract conditional without simplifying either continuation. -/
theorem contractIte_success {α : Type} {p : Prop} [Decidable p]
    {a b : Contract α} {s t : ContractState} {v : α}
    (h : (if p then a else b) s = ContractResult.success v t) :
    (p ∧ a s = ContractResult.success v t) ∨ (¬ p ∧ b s = ContractResult.success v t) := by
  by_cases hp : p <;> simp_all [hp]

/-- Normal per-epoch withdraw request of a user. -/
abbrev epochReq (s : ContractState) (user : Address) (epoch : Uint256) : Uint256 :=
  s.storageWords (.mapChain 226 [user.toNat, epoch.val] 0)

/-- APR0 principal word of a user. -/
abbrev apr0Principal (s : ContractState) (user : Address) : Uint256 :=
  apr0Word s user 0

/-- Epoch the open APR0 principal was requested in. -/
abbrev apr0Epoch (s : ContractState) (user : Address) : Uint256 :=
  apr0Word s user 1

/-- The open APR0 principal belongs to this claim epoch. -/
abbrev apr0InEpoch (s : ContractState) (user : Address) (epoch : Uint256) : Prop :=
  apr0Principal s user ≠ 0 ∧ apr0Epoch s user = epoch

/-- Interest counted in the claim basis when the epoch rate is nonzero. -/
def epochApr0Interest (s : ContractState) (user : Address) (epoch : Uint256) : Uint256 :=
  if apr0InEpoch s user epoch ∧ s.readMapUint 220 epoch ≠ 0 then
    0 + apr0Principal s user * s.readMapUint 220 epoch / 1000000000000000000
  else 0

/-- Claim basis returned by the generated epoch-amount helper. -/
def epochClaimBasis (s : ContractState) (user : Address) (epoch : Uint256) : Uint256 :=
  (epochReq s user epoch + (if apr0InEpoch s user epoch then apr0Principal s user else 0)) +
    epochApr0Interest s user epoch

/-- Strategy-token burn returned by the generated epoch-amount helper. -/
def epochBurn (s : ContractState) (user : Address) (epoch : Uint256) : Uint256 :=
  epochReq s user epoch + (if apr0InEpoch s user epoch then apr0Principal s user else 0)

/-- Post-storage of clearing one epoch claim, as a function of the pre-state. -/
def clearedWords (s : ContractState) (user : Address) (epoch : Uint256)
    (clearApr0 : Bool) (k : StorageKey) : Uint256 :=
  if epochClaimBasis s user epoch = 0 then s.storageWords k
  else if k = .mapChain 226 [user.toNat, epoch.val] 0 then
    if epochReq s user epoch ≠ 0 then 0 else s.storageWords k
  else if k = .map 209 user then
    if epochReq s user epoch ≠ 0 then
      Verity.EVM.Uint256.sub (s.readMap 209 user) (epochReq s user epoch)
    else s.storageWords k
  else if k = .slot 218 then
    if apr0InEpoch s user epoch ∧ clearApr0 = true then
      if s.readSlot 218 ≤ apr0Principal s user then 0
      else Verity.EVM.Uint256.sub (s.readSlot 218) (apr0Principal s user)
    else s.storageWords k
  else if k = .mapChain 219 [user.toNat] 0 ∨ k = .mapChain 219 [user.toNat] 1 then
    if apr0InEpoch s user epoch then 0 else s.storageWords k
  else if k = .map 215 user then
    if s.readMap 215 user = epoch then 0 else s.storageWords k
  else s.storageWords k


set_option maxHeartbeats 2000000 in
/-- The generated per-epoch amount helper is a pure view: both returned words
are fixed by the pre-state. -/
theorem _withdrawClaimAmountsForEpoch_success
    {user : Address} {epoch : Uint256} {s t : ContractState} {basis burn : Uint256}
    (h : IdleCreditVault._withdrawClaimAmountsForEpoch user epoch s =
      ContractResult.success (basis, burn) t) :
    basis = epochClaimBasis s user epoch ∧ burn = epochBurn s user epoch ∧ t = s := by
  simp only [IdleCreditVault._withdrawClaimAmountsForEpoch, IdleCreditVault.structMember,
    bind_assoc_c, pure_bind_c] at h
  claims_to_pure
  all_goals (obtain ⟨⟨rfl, rfl⟩, rfl⟩ := pure_success.mp h)
  all_goals simp only [IdleCreditVault.withdrawsRequestsByEpoch] at *
  all_goals simp_all [epochClaimBasis, epochBurn, epochApr0Interest, epochReq, apr0InEpoch,
    apr0Principal, apr0Epoch, apr0Word, Core.Uint256.add_zero,
    ContractState.readMapUint, ContractState.storageMapUint,
    ContractState.readMapChain, ContractState.storageMapChain,
    IdleCreditVault.apr0RateByEpoch, IdleCreditVault.RECOVERY_FULL]
  case h_1.isFalse =>
    generalize hreq : epochReq _ _ _ = req at *
    split_ifs <;> simp_all [Core.Uint256.add_zero]

@[simp] theorem ubal_writeSlot (s : ContractState) (n : Nat) (v : Uint256) (U : Address) :
    ubal (s.writeSlot n v) U = ubal s U := by
  funext a
  simp [ubal, ContractState.writeSlot, ContractState.withStorageWords]
@[simp] theorem uallow_writeSlot (s : ContractState) (n : Nat) (v : Uint256) (U : Address) :
    uallow (s.writeSlot n v) U = uallow s U := by
  funext a b
  simp [uallow, ContractState.writeSlot, ContractState.withStorageWords]
set_option maxHeartbeats 2000000 in
theorem _transferDefaultRecovery_world {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState} {u : Unit}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._transferDefaultRecovery ctx user amount s = ContractResult.success u t) :
    (amount = 0 ∧ t = s) ∨
    (amount ≠ 0 ∧ TokenHop
      (s.writeSlot 222 (s.readSlot 222 - amount)) t (s.readAddrSlot 204)
      (xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user amount)
      (uallow s (s.readAddrSlot 204))) := by
  simp only [IdleCreditVault._transferDefaultRecovery, bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals try (solve | simp_all)
  have ht := safeTransfer_spec (h := h) (by
    simpa [ContractState.writeSlot, ContractState.withStorageWords,
      ContractState.readAddrSlot, ContractState.storageAddr,
      IdleCreditVault.defaultRecoveryReserve, IdleCreditVault.underlyingToken] using hSU)
  right
  refine ⟨by simpa using ‹¬ (amount == 0) = true›, ?_⟩
  simp only [ubal_writeSlot, uallow_writeSlot, readAddrSlot_writeSlot] at ht
  simpa [ContractState.writeSlot, ContractState.withStorageWords,
    ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot,
    ContractState.storage, ubal, uallow,
    IdleCreditVault.defaultRecoveryReserve, IdleCreditVault.underlyingToken] using ht.2.2
theorem _transferDefaultRecovery_bounds {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState} {u : Unit}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._transferDefaultRecovery ctx user amount s = .success u t)
    (hn : amount ≠ 0) :
    amount ≤ s.readSlot IdleCreditVault.defaultRecoveryReserve.slot ∧
    user ≠ zeroAddress ∧ amount ≤ ubal s (s.readAddrSlot 204) s.thisAddress := by
  simp only [IdleCreditVault._transferDefaultRecovery,bind_assoc_c,pure_bind_c] at h
  split at h
  · simp_all
  · peel reserve q1 hr
    obtain ⟨rfl,rfl⟩ := getStorage_inv hr
    peel newReserve q2 hsub
    obtain ⟨hv,rfl⟩ := subU_success.mp hsub
    have hb := checkedSub_bound hv
    peel write q3 hw
    obtain rfl := setStorage_inv hw
    peel underlying q4 hu
    obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hu
    have ht := safeTransfer_spec (h := h) (by simpa [IdleCreditVault.underlyingToken,readAddrSlot_writeSlot] using hSU)
    exact ⟨hb,ht.2.1,ht.1⟩

/-- A nonzero recovery payout satisfies both checked reserve subtraction and
native ERC-20 transfer guards; zero payouts preserve the entire state. -/
theorem _transferDefaultRecovery_success {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState} {u : Unit}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._transferDefaultRecovery ctx user amount s = .success u t) :
    ((amount = 0 ∧ t = s) ∨
      (amount ≠ 0 ∧ TokenHop
        (s.writeSlot 222 (s.readSlot 222 - amount)) t (s.readAddrSlot 204)
        (xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user amount)
        (uallow s (s.readAddrSlot 204)))) ∧
    (amount ≠ 0 → amount ≤ s.readSlot IdleCreditVault.defaultRecoveryReserve.slot ∧
      user ≠ zeroAddress ∧ amount ≤ ubal s (s.readAddrSlot 204) s.thisAddress) :=
  ⟨_transferDefaultRecovery_world hSU h, _transferDefaultRecovery_bounds hSU h⟩

theorem _transferDefaultRecovery_frame {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState} {u : Unit}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._transferDefaultRecovery ctx user amount s = ContractResult.success u t) :
    (∀ n, n ≠ IdleCreditVault.defaultRecoveryReserve.slot → t.readSlot n = s.readSlot n) ∧
    (∀ k, k.isPlainNonSlot = true → t.storageWords k = s.storageWords k) ∧
    t.thisAddress = s.thisAddress ∧ t.sender = s.sender := by
  rcases (_transferDefaultRecovery_success hSU h).1 with ⟨_, rfl⟩ | ⟨_, hp⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  · refine ⟨?_, ?_, hp.hthis, hp.hsender⟩
    · intro n hn
      unfold ContractState.readSlot ContractState.storage
      rw [hp.hslot]
      simp only [IdleCreditVault.defaultRecoveryReserve] at hn
      simp [ContractState.writeSlot, ContractState.withStorageWords, hn]
    · intro k hk
      rw [hp.hplain k hk]
      have hks : k ≠ .slot 222 := by
        intro e; subst k; simp [StorageKey.isPlainNonSlot] at hk
      simp [ContractState.writeSlot, ContractState.withStorageWords, hks]

theorem _transferDefaultRecovery_reserve {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState} {u : Unit}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._transferDefaultRecovery ctx user amount s = ContractResult.success u t) :
    t.readSlot IdleCreditVault.defaultRecoveryReserve.slot =
      s.readSlot IdleCreditVault.defaultRecoveryReserve.slot - amount := by
  rcases (_transferDefaultRecovery_success hSU h).1 with ⟨hz, rfl⟩ | ⟨_, hp⟩
  · simp [hz, Core.Uint256.sub_zero]
  · unfold ContractState.readSlot ContractState.storage
    rw [hp.hslot]
    simp [IdleCreditVault.defaultRecoveryReserve, ContractState.writeSlot,
      ContractState.withStorageWords, ContractState.readSlot, ContractState.storage]


def postDefaultBurnWords (s : ContractState) (user : Address) (k : StorageKey) : Uint256 :=
  if k = .slot 103 then EVM.Uint256.sub (s.readSlot 103) (s.readMap 227 user)
  else if k = .map 101 user then EVM.Uint256.sub (s.readMap 101 user) (s.readMap 227 user)
  else if k = .map 227 user then 0
  else s.storageWords k

def RecoveryPayment (s t : ContractState) (user : Address) (amount : Uint256) : Prop :=
  ((amount = 0 ∧ t = s) ∨
    (amount ≠ 0 ∧ TokenHop
      (s.writeSlot 222 (s.readSlot 222 - amount)) t (s.readAddrSlot 204)
      (xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user amount)
      (uallow s (s.readAddrSlot 204)))) ∧
    (amount ≠ 0 → amount ≤ s.readSlot IdleCreditVault.defaultRecoveryReserve.slot ∧
      user ≠ zeroAddress ∧ amount ≤ ubal s (s.readAddrSlot 204) s.thisAddress)

def PostDefaultClaimPost (s t : ContractState) (user : Address) (amount : Uint256) : Prop :=
  amount = s.readMap 227 user ∧
    ((amount = 0 ∧ t = s) ∨ (amount ≠ 0 ∧ ∃ m : ContractState,
      (∀ k, m.storageWords k = postDefaultBurnWords s user k) ∧
      m.thisAddress = s.thisAddress ∧ m.sender = s.sender ∧ RecoveryPayment m t user amount))

set_option maxHeartbeats 2000000 in
theorem _claimPostDefaultWithdrawRequest_success {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimPostDefaultWithdrawRequest ctx user s = ContractResult.success amount t) :
    PostDefaultClaimPost s t user amount := by
  unfold PostDefaultClaimPost
  simp only [IdleCreditVault._claimPostDefaultWithdrawRequest, bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals try (solve | simp_all [IdleCreditVault.postDefaultRequests])
  have hb := strategyBurn_success (h := by assumption)
  have hp := _transferDefaultRecovery_success (h := by assumption)
  have hpaid := hp (by
    simpa [hb.2.2.1, hb.2.2.2.2, ContractState.readAddrSlot,
      ContractState.storageAddr, ContractState.writeMap,
      ContractState.withStorageWords] using hSU)
  refine ⟨rfl, Or.inr ⟨by simp_all [IdleCreditVault.postDefaultRequests], _, ?_, ?_, ?_, hpaid⟩⟩
  · intro k
    simp [hb.2.2.2.2, postDefaultBurnWords, ContractState.writeMap,
      ContractState.withStorageWords, ContractState.readSlot, ContractState.storage,
      ContractState.readMap, ContractState.storageMap, IdleCreditVault.postDefaultRequests]
  · simpa [hb.2.2.1, ContractState.writeMap, ContractState.withStorageWords]
  · simpa [hb.2.2.2.1, ContractState.writeMap, ContractState.withStorageWords]
def PostDefaultKey (user : Address) (k : StorageKey) : Prop :=
  k = .slot 103 ∨ k = .map 101 user ∨ k = .map 227 user ∨ k = .slot 222

theorem _claimPostDefaultWithdrawRequest_frame {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimPostDefaultWithdrawRequest ctx user s = ContractResult.success amount t)
    (k : StorageKey) (hplain : IsPlain k) (hkeep : ¬ PostDefaultKey user k) :
    t.storageWords k = s.storageWords k := by
  obtain ⟨_, hp⟩ := _claimPostDefaultWithdrawRequest_success hSU h
  rcases hp with ⟨_, rfl⟩ | ⟨_, m, hm, ha, hs, hp⟩
  · rfl
  · have he : t.storageWords k = m.storageWords k := by
      rcases hp.1 with ⟨_, rfl⟩ | ⟨_, ht⟩
      · rfl
      · have hn : k ≠ .slot 222 := by simpa [PostDefaultKey] using fun he => hkeep (Or.inr (Or.inr (Or.inr he)))
        rcases hplain with hslot | hp
        · rw [hslot, ht.hslot]
          simp [ContractState.writeSlot, hn, ← hslot]
        · rw [ht.hplain k hp]
          simp [ContractState.writeSlot, hn]
    rw [he, hm]
    simp only [PostDefaultKey, not_or] at hkeep
    obtain ⟨h103, h101, h227, h222⟩ := hkeep
    simp [postDefaultBurnWords, h103, h101, h227]

theorem _claimPostDefaultWithdrawRequest_local {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimPostDefaultWithdrawRequest ctx user s = ContractResult.success amount t)
    (k : StorageKey) (hplain : IsPlain k) :
    t.storageWords k = if amount = 0 then s.storageWords k
      else if k = .slot 222 then s.readSlot 222 - amount else postDefaultBurnWords s user k := by
  obtain ⟨_, hp⟩ := _claimPostDefaultWithdrawRequest_success hSU h
  rcases hp with ⟨hz, rfl⟩ | ⟨hn, m, hm, ha, hs, hp⟩
  · simp [hz]
  · rcases hp.1 with ⟨hz, _⟩ | ⟨_, ht⟩
    · exact absurd hz hn
    · have he : t.storageWords k =
          if k = .slot 222 then m.readSlot 222 - amount else m.storageWords k := by
        rcases hplain with hk | hk
        · rw [hk, ht.hslot]
          simp [ContractState.writeSlot, ← hk]
        · rw [ht.hplain k hk]
          simp [ContractState.writeSlot]
      rw [he]
      simp [hn, ContractState.readSlot, ContractState.storage, hm, postDefaultBurnWords]

theorem _claimPostDefaultWithdrawRequest_receipt {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimPostDefaultWithdrawRequest ctx user s = ContractResult.success amount t) :
    t.readMap IdleCreditVault.postDefaultRequests.slot user = 0 := by
  have hamt := (_claimPostDefaultWithdrawRequest_success hSU h).1
  unfold ContractState.readMap ContractState.storageMap
  rw [_claimPostDefaultWithdrawRequest_local hSU h _ (Or.inr rfl)]
  split_ifs <;> simp_all [postDefaultBurnWords, IdleCreditVault.postDefaultRequests,
    ContractState.readMap, ContractState.storageMap]

theorem _claimPostDefaultWithdrawRequest_reserve {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimPostDefaultWithdrawRequest ctx user s = ContractResult.success amount t) :
    t.readSlot IdleCreditVault.defaultRecoveryReserve.slot =
      s.readSlot IdleCreditVault.defaultRecoveryReserve.slot - amount := by
  unfold ContractState.readSlot ContractState.storage
  rw [_claimPostDefaultWithdrawRequest_local hSU h _ (Or.inl rfl)]
  split_ifs <;> simp_all [IdleCreditVault.defaultRecoveryReserve, Core.Uint256.sub_zero,
    postDefaultBurnWords, ContractState.readSlot, ContractState.storage]

theorem _claimPostDefaultWithdrawRequest_balances {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimPostDefaultWithdrawRequest ctx user s = ContractResult.success amount t)
    (a : Address) :
    ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user amount a := by
  obtain ⟨_, hp⟩ := _claimPostDefaultWithdrawRequest_success hSU h
  rcases hp with ⟨hz, rfl⟩ | ⟨hn, m, hm, ha, hs, hp⟩
  · have hsub : ∀ x : Uint256, EVM.Uint256.sub x 0 = x := fun x => Core.Uint256.sub_zero x
    have hadd : ∀ x : Uint256, EVM.Uint256.add x 0 = x := fun x => Core.Uint256.add_zero x
    simp only [hz, xferMap]
    split_ifs <;> simp_all [hsub, hadd]
  · have hU : m.readAddrSlot 204 = s.readAddrSlot 204 := by
      simp [ContractState.readAddrSlot, ContractState.storageAddr, hm, postDefaultBurnWords]
    have hbal : ∀ U a, ubal m U a = ubal s U a := by
      intro U a
      simp [ubal, hm, postDefaultBurnWords]
    rcases hp.1 with ⟨hz, _⟩ | ⟨_, ht⟩
    · exact absurd hz hn
    · simpa only [hU, ha, xferMap, ubal_writeSlot, hbal] using ht.hbal a


theorem _claimFundedWithdrawRequest_local {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = ContractResult.success amount t)
    (k : StorageKey) (hplain : IsPlain k) :
    t.storageWords k = fundedWords s user k := by
  obtain ⟨_, m, hm, _, _, hp⟩ := (_claimFundedWithdrawRequest_success hSU h).1
  have he : t.storageWords k = m.storageWords k := by
    rcases hp.1 with ⟨_, rfl⟩ | ⟨_, _, _, ht⟩
    · rfl
    · rcases hplain with hs | hn
      · rw [hs]; exact ht.hslot _
      · exact ht.hplain k hn
  exact he.trans (hm k)

theorem _claimFundedWithdrawRequest_receipts {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = ContractResult.success amount t) :
    t.readMap IdleCreditVault.withdrawsRequests.slot user = 0 ∧
    t.readMap IdleCreditVault.lastWithdrawRequest.slot user = 0 := by
  unfold ContractState.readMap ContractState.storageMap
  constructor <;> rw [_claimFundedWithdrawRequest_local hSU h _ (Or.inr rfl)]
  all_goals simp [fundedWords, IdleCreditVault.withdrawsRequests, IdleCreditVault.lastWithdrawRequest]

theorem _claimFundedWithdrawRequest_recovery {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx user s = ContractResult.success amount t) :
    t.readSlot IdleCreditVault.defaultRecoveryReserve.slot = s.readSlot IdleCreditVault.defaultRecoveryReserve.slot ∧
    t.readSlot IdleCreditVault.defaultRecoveryPrice.slot = s.readSlot IdleCreditVault.defaultRecoveryPrice.slot ∧
    t.readSlot IdleCreditVault.defaultRecoveryEpoch.slot = s.readSlot IdleCreditVault.defaultRecoveryEpoch.slot ∧
    t.readSlot IdleCreditVault.defaultRecoveryFinalized.slot = s.readSlot IdleCreditVault.defaultRecoveryFinalized.slot ∧
    t.readSlot IdleCreditVault.defaultInstantWithdrawsFinalized.slot = s.readSlot IdleCreditVault.defaultInstantWithdrawsFinalized.slot := by
  unfold ContractState.readSlot ContractState.storage
  repeat' constructor
  all_goals apply _claimFundedWithdrawRequest_frame hSU h _ (Or.inl rfl)
  all_goals simp [FundedKey, IdleCreditVault.defaultRecoveryReserve,
    IdleCreditVault.defaultRecoveryPrice, IdleCreditVault.defaultRecoveryEpoch,
    IdleCreditVault.defaultRecoveryFinalized, IdleCreditVault.defaultInstantWithdrawsFinalized]

/-- A concrete funded request of one word, with matching strategy supply,
user shares, and parked underlying balance. CDO epoch-end storage is zero. -/
def fundedWitnessState : ContractState :=
  { storageArray := fun _ => []
    msgValue := 0
    blockTimestamp := 0
    knownAddresses := fun _ => Core.FiniteAddressSet.empty
    thisAddress := Core.Address.ofNat 2
    sender := Core.Address.ofNat 1
    storageWords := fun k =>
      if k = .addr 204 then 3
      else if k = .addr 205 then 4
      else if k = .slot 103 then 1
      else if k = .map 101 (Core.Address.ofNat 1) then 1
      else if k = .map 209 (Core.Address.ofNat 1) then 1
      else if k = .contractSlot 3 2 then 2
      else if k = .scoped 3 (.map 0 (Core.Address.ofNat 2)) then 1
      else 0 }

set_option maxHeartbeats 2000000 in
/-- Kernel-checked nonzero payout in the generated funded claim. -/
theorem fundedClaim_nonvacuous : ∃ t : ContractState,
    IdleCreditVault._claimFundedWithdrawRequest
      (Links.paretoCtx (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3))
      (Core.Address.ofNat 1) fundedWitnessState = ContractResult.success 1 t := by
  exact ⟨_, rfl⟩

set_option hygiene false in
macro "claims_fast_to_pure" : tactic => `(tactic| repeat' (first
  | with_reducible (exact absurd h revertCustomError_not_success)
  | with_reducible (exact absurd hs revertCustomError_not_success)
  | (exfalso; contradiction)
  | claims_prim hs
  | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h; try claims_prim hs)
  | (split at h)
  | (split at hs; try claims_prim hs)))
set_option maxHeartbeats 4000000 in
/-- Exact amounts and storage of the generated per-epoch claim clearing. -/
theorem _clearWithdrawClaimForEpoch_success
    {user : Address} {epoch : Uint256} {clearApr0 : Bool}
    {s t : ContractState} {basis burn : Uint256}
    (h : IdleCreditVault._clearWithdrawClaimForEpoch user epoch clearApr0 s =
      ContractResult.success (basis, burn) t) :
    basis = epochClaimBasis s user epoch ∧ burn = epochBurn s user epoch ∧
    (∀ k, t.storageWords k = clearedWords s user epoch clearApr0 k) ∧
    t.thisAddress = s.thisAddress ∧ t.sender = s.sender := by
  have hpr : IdleCreditVault.structMember "apr0Users" user "principal" =
      Contracts.structMemberAt (α := Uint256) 219 0 none user := rfl
  have hpe : IdleCreditVault.structMember "apr0Users" user "principalEpoch" =
      Contracts.structMemberAt (α := Uint256) 219 1 none user := rfl
  have hspr : IdleCreditVault.setStructMember "apr0Users" user "principal" IdleCreditVault.ZERO =
      Contracts.setStructMemberAt 219 0 none user IdleCreditVault.ZERO := rfl
  have hspe : IdleCreditVault.setStructMember "apr0Users" user "principalEpoch" IdleCreditVault.ZERO =
      Contracts.setStructMemberAt 219 1 none user IdleCreditVault.ZERO := rfl
  simp only [IdleCreditVault._clearWithdrawClaimForEpoch, hpr, hpe, hspr, hspe,
    bind_assoc_c, pure_bind_c] at h
  clear hpr hpe hspr hspe
  rw [bindM_success] at h
  obtain ⟨⟨basis, burn⟩, s1, ha, h⟩ := h
  have hamt := _withdrawClaimAmountsForEpoch_success (h := ha)
  obtain ⟨rfl, rfl, rfl⟩ := hamt
  clear ha
  try simp only [bind_assoc_c, pure_bind_c] at h
  by_cases hz0 : (epochClaimBasis s1 user epoch == 0) = true
  · simp only [hz0, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, pure_success] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    refine ⟨rfl, rfl, ?_, rfl, rfl⟩
    have hz : epochClaimBasis s1 user epoch = 0 := by
      simpa using hz0
    intro k; simp [clearedWords, hz]
  · simp only [hz0, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at h
    claims_fast_to_pure
    all_goals
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := pure_success.mp h
      clear h
      refine ⟨rfl, rfl, ?_, rfl, rfl⟩
      intro k
      simp_all [clearedWords, epochReq, apr0InEpoch, apr0Principal, apr0Epoch, apr0Word,
        epochClaimBasis, epochBurn, withCallsRd,
        ContractState.readMapChain, ContractState.storageMapChain, ContractState.writeMapChain,
        ContractState.readMap, ContractState.storageMap, ContractState.writeMap,
        ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
        ContractState.withStorageWords,
        IdleCreditVault.withdrawsRequestsByEpoch, IdleCreditVault.withdrawsRequests,
        IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.lastWithdrawRequest,
        IdleCreditVault.ZERO]
      all_goals split_ifs <;> simp_all
      all_goals try (first | rfl | omega)

/-- Clearing one epoch leaves every other strategy-local key unchanged. -/
theorem _clearWithdrawClaimForEpoch_frame
    {user : Address} {epoch : Uint256} {clearApr0 : Bool}
    {s t : ContractState} {basis burn : Uint256}
    (h : IdleCreditVault._clearWithdrawClaimForEpoch user epoch clearApr0 s =
      ContractResult.success (basis, burn) t)
    (k : StorageKey)
    (hk226 : k ≠ .mapChain 226 [user.toNat, epoch.val] 0) (hk209 : k ≠ .map 209 user)
    (hk218 : k ≠ .slot 218)
    (hk0 : k ≠ .mapChain 219 [user.toNat] 0) (hk1 : k ≠ .mapChain 219 [user.toNat] 1)
    (hk215 : k ≠ .map 215 user) :
    t.storageWords k = s.storageWords k := by
  rw [(_clearWithdrawClaimForEpoch_success h).2.2.1]
  simp [clearedWords, hk226, hk209, hk218, hk0, hk1, hk215]


theorem _clearWithdrawClaimForEpoch_addresses
    {user : Address} {epoch : Uint256} {clearApr0 : Bool}
    {s t : ContractState} {basis burn : Uint256}
    (h : IdleCreditVault._clearWithdrawClaimForEpoch user epoch clearApr0 s =
      ContractResult.success (basis, burn) t) :
    t.thisAddress = s.thisAddress ∧ t.sender = s.sender :=
  (_clearWithdrawClaimForEpoch_success h).2.2.2

theorem _clearWithdrawClaimForEpoch_epochReceipt
    {user : Address} {epoch : Uint256} {clearApr0 : Bool}
    {s t : ContractState} {basis burn : Uint256}
    (h : IdleCreditVault._clearWithdrawClaimForEpoch user epoch clearApr0 s =
      ContractResult.success (basis, burn) t) :
    t.readMapChain IdleCreditVault.withdrawsRequestsByEpoch.slot [user.toNat, epoch.val] 0 =
      if epochClaimBasis s user epoch = 0 then epochReq s user epoch else 0 := by
  unfold ContractState.readMapChain ContractState.storageMapChain
  rw [(_clearWithdrawClaimForEpoch_success h).2.2.1]
  simp [clearedWords, IdleCreditVault.withdrawsRequestsByEpoch]
  split_ifs <;> simp_all [epochReq]

theorem _clearWithdrawClaimForEpoch_totalPrincipal
    {user : Address} {epoch : Uint256} {clearApr0 : Bool}
    {s t : ContractState} {basis burn : Uint256}
    (h : IdleCreditVault._clearWithdrawClaimForEpoch user epoch clearApr0 s =
      ContractResult.success (basis, burn) t) :
    t.readSlot IdleCreditVault.apr0TotalPrincipal.slot =
      if epochClaimBasis s user epoch = 0 then s.readSlot IdleCreditVault.apr0TotalPrincipal.slot
      else if apr0InEpoch s user epoch ∧ clearApr0 = true then
        if s.readSlot IdleCreditVault.apr0TotalPrincipal.slot ≤ apr0Principal s user then 0
        else EVM.Uint256.sub (s.readSlot IdleCreditVault.apr0TotalPrincipal.slot) (apr0Principal s user)
      else s.readSlot IdleCreditVault.apr0TotalPrincipal.slot := by
  unfold ContractState.readSlot ContractState.storage
  rw [(_clearWithdrawClaimForEpoch_success h).2.2.1]
  simp [clearedWords, IdleCreditVault.apr0TotalPrincipal, ContractState.readSlot, ContractState.storage]


/-- Exact generated mint: checked total-supply addition, user shares,
caller addresses, and all untouched storage words. -/
theorem strategyMint_success {user : Address} {amount : Uint256}
    {s t : ContractState} {u : Unit}
    (h : IdleCreditVault._mint user amount s = ContractResult.success u t) :
    user ≠ zeroAddress ∧ t.thisAddress = s.thisAddress ∧ t.sender = s.sender ∧
    ∀ k, t.storageWords k =
      if k = .slot 103 then EVM.Uint256.add (s.readSlot 103) amount
      else if k = .map 101 user then EVM.Uint256.add (s.readMap 101 user) amount
      else s.storageWords k := by
  simp only [IdleCreditVault._mint, IdleCreditVault._beforeTokenTransfer,
    IdleCreditVault._afterTokenTransfer, Contracts.emit, bind_assoc_c, pure_bind_c] at h
  claims_run
  refine ⟨?_, rfl, rfl, ?_⟩
  all_goals simp_all [withEvent, mapState, ContractState.writeMap, ContractState.writeSlot,
    ContractState.readMap, ContractState.storageMap, ContractState.readSlot, ContractState.storage,
    IdleCreditVault._balances, IdleCreditVault._totalSupply]
  all_goals intro k
  all_goals split_ifs <;> simp_all
  all_goals
    have ho : ∀ x : Uint256, Core.Uint256.ofNat x.val = x := fun x =>
      Core.Uint256.ext (Nat.mod_eq_of_lt x.isLt)
    apply Core.Uint256.ext
    simp [ho, EVM.Uint256.add, Core.Uint256.add, Nat.add_comm]

def defaultedBasis (s : ContractState) (user : Address) : Uint256 :=
  epochClaimBasis s user (s.readSlot 224)
def defaultedBurn (s : ContractState) (user : Address) : Uint256 :=
  epochBurn s user (s.readSlot 224)
def defaultedAmount (s : ContractState) (user : Address) : Uint256 :=
  if defaultedBasis s user = 0 then 0
  else defaultedBasis s user * s.readSlot 223 / IdleCreditVault.RECOVERY_FULL

def defaultedBurnWords (s : ContractState) (user : Address) (k : StorageKey) : Uint256 :=
  if defaultedBasis s user = 0 then clearedWords s user (s.readSlot 224) true k
  else if k = .slot 103 then EVM.Uint256.sub (s.readSlot 103) (defaultedBurn s user)
  else if k = .map 101 user then EVM.Uint256.sub (s.readMap 101 user) (defaultedBurn s user)
  else if k = .slot 211 then s.readSlot 211 - defaultedBasis s user
  else clearedWords s user (s.readSlot 224) true k

def DefaultedClaimPost (s t : ContractState) (user : Address) (amount : Uint256) : Prop :=
  amount = defaultedAmount s user ∧ ∃ m : ContractState,
    (∀ k, m.storageWords k = defaultedBurnWords s user k) ∧
    m.thisAddress = s.thisAddress ∧ m.sender = s.sender ∧ RecoveryPayment m t user amount

theorem defaultedBasis_ne_zero {s : ContractState} {user : Address} {basis : Uint256}
    (hc : basis = defaultedBasis s user) (h : ¬ (basis == 0) = true) :
    defaultedBasis s user ≠ 0 := by
  rw [← hc]
  simpa using h

set_option maxHeartbeats 4000000 in
theorem _claimDefaultedWithdrawRequest_success {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user s = ContractResult.success amount t) :
    DefaultedClaimPost s t user amount := by
  unfold DefaultedClaimPost
  simp only [IdleCreditVault._claimDefaultedWithdrawRequest, bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals have hc := _clearWithdrawClaimForEpoch_success (h := by assumption)
  · refine ⟨?_, _, ?_, hc.2.2.2.1, hc.2.2.2.2, ⟨Or.inl ⟨rfl,rfl⟩,fun hn => False.elim (hn rfl)⟩⟩
    · simp_all [defaultedAmount, defaultedBasis, IdleCreditVault.defaultRecoveryEpoch]
    · intro k
      simp_all [defaultedBurnWords, defaultedBasis, IdleCreditVault.defaultRecoveryEpoch]
  · have hn := defaultedBasis_ne_zero hc.1 (by assumption)
    simp only [defaultedBasis, ContractState.readSlot, ContractState.storage] at hn
    have hb := strategyBurn_success (h := by assumption)
    have hp := _transferDefaultRecovery_success (h := by assumption)
    have hpaid := hp (by
      simpa [hb.2.2.1, hb.2.2.2.2, hc.2.2.1, hc.2.2.2.1,
        clearedWords, ContractState.readAddrSlot, ContractState.storageAddr,
        ContractState.writeSlot, ContractState.withStorageWords,
        IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryEpoch] using hSU)
    refine ⟨?_, _, ?_, ?_, ?_, hpaid⟩
    all_goals simp [hn, hc.1, hc.2.1, defaultedAmount, defaultedBasis, defaultedBurn,
      defaultedBurnWords, clearedWords, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
      hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
      ContractState.readSlot, ContractState.storage, ContractState.readMap,
      ContractState.storageMap, ContractState.writeSlot, ContractState.withStorageWords,
      IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryEpoch,
      IdleCreditVault.defaultRecoveryPrice, IdleCreditVault.RECOVERY_FULL]
    all_goals try intro k
    all_goals try (split_ifs <;> simp_all [hn])
theorem _claimDefaultedWithdrawRequest_local {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user s = ContractResult.success amount t)
    (k : StorageKey) (hplain : IsPlain k) :
    t.storageWords k = if k = .slot 222 then s.readSlot 222 - amount
      else defaultedBurnWords s user k := by
  obtain ⟨_, m, hm, ha, hs, hp⟩ := _claimDefaultedWithdrawRequest_success hSU h
  have hr : m.readSlot 222 = s.readSlot 222 := by
    simp [ContractState.readSlot, ContractState.storage, hm, defaultedBurnWords, clearedWords]
  rcases hp.1 with ⟨hz, rfl⟩ | ⟨_, ht⟩
  · by_cases hk : k = .slot 222
    · subst k
      simpa [hz, Core.Uint256.sub_zero, ContractState.readSlot, ContractState.storage] using hr
    · simp [hk, hm]
  · have he : t.storageWords k =
        if k = .slot 222 then m.readSlot 222 - amount else m.storageWords k := by
      rcases hplain with hk | hk
      · rw [hk, ht.hslot]
        simp [ContractState.writeSlot, ← hk]
      · rw [ht.hplain k hk]
        simp [ContractState.writeSlot]
    rw [he, hr]
    simp only [hm]

def DefaultedKey (user : Address) (epoch : Uint256) (k : StorageKey) : Prop :=
  k = .slot 103 ∨ k = .map 101 user ∨ k = .slot 211 ∨ k = .slot 222 ∨
  k = .mapChain 226 [user.toNat, epoch.val] 0 ∨ k = .map 209 user ∨
  k = .slot 218 ∨ k = .mapChain 219 [user.toNat] 0 ∨
  k = .mapChain 219 [user.toNat] 1 ∨ k = .map 215 user

theorem _claimDefaultedWithdrawRequest_frame {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user s = ContractResult.success amount t)
    (k : StorageKey) (hplain : IsPlain k)
    (hkeep : ¬ DefaultedKey user (s.readSlot 224) k) :
    t.storageWords k = s.storageWords k := by
  rw [_claimDefaultedWithdrawRequest_local hSU h k hplain]
  simp only [DefaultedKey, not_or] at hkeep
  obtain ⟨h103,h101,h211,h222,h226,h209,h218,h0,h1,h215⟩ := hkeep
  simp [defaultedBurnWords, clearedWords,h103,h101,h211,h222,h226,h209,h218,h0,h1,h215]

theorem _claimDefaultedWithdrawRequest_reserve {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user s = ContractResult.success amount t) :
    t.readSlot IdleCreditVault.defaultRecoveryReserve.slot =
      s.readSlot IdleCreditVault.defaultRecoveryReserve.slot - amount := by
  unfold ContractState.readSlot ContractState.storage
  rw [_claimDefaultedWithdrawRequest_local hSU h _ (Or.inl rfl)]
  simp [IdleCreditVault.defaultRecoveryReserve, ContractState.readSlot, ContractState.storage]

theorem _claimDefaultedWithdrawRequest_pending {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user s = ContractResult.success amount t) :
    t.readSlot IdleCreditVault.pendingWithdraws.slot =
      s.readSlot IdleCreditVault.pendingWithdraws.slot - defaultedBasis s user := by
  unfold ContractState.readSlot ContractState.storage
  rw [_claimDefaultedWithdrawRequest_local hSU h _ (Or.inl rfl)]
  simp [IdleCreditVault.pendingWithdraws, defaultedBurnWords, clearedWords,
    ContractState.readSlot, ContractState.storage]
  intro hz
  simp [hz, Core.Uint256.sub_zero]

theorem _claimDefaultedWithdrawRequest_balances {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user s = ContractResult.success amount t)
    (a : Address) :
    ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user amount a := by
  obtain ⟨_, m, hm, ha, hs, hp⟩ := _claimDefaultedWithdrawRequest_success hSU h
  have hU : m.readAddrSlot 204 = s.readAddrSlot 204 := by
    simp [ContractState.readAddrSlot, ContractState.storageAddr, hm, defaultedBurnWords, clearedWords]
  have hbal : ∀ U a, ubal m U a = ubal s U a := by
    intro U a
    simp [ubal, hm, defaultedBurnWords, clearedWords]
  rcases hp.1 with ⟨hz, rfl⟩ | ⟨_, ht⟩
  · rw [hbal]
    have hsub : ∀ x : Uint256, EVM.Uint256.sub x 0 = x := fun x => Core.Uint256.sub_zero x
    have hadd : ∀ x : Uint256, EVM.Uint256.add x 0 = x := fun x => Core.Uint256.add_zero x
    simp only [hz, xferMap]
    split_ifs <;> simp_all [hsub, hadd]
  · simpa only [hU, ha, xferMap, ubal_writeSlot, hbal] using ht.hbal a


def recoveryInitializedWords (s : ContractState) (k : StorageKey) : Uint256 :=
  if s.readSlot 231 ≠ 0 then s.storageWords k
  else if k = .slot 231 then 1
  else if k = .slot 214 then 0
  else if s.readSlot 211 ≠ 0 ∧ (k = .slot 211 ∨ k = .slot 218) then 0
  else s.storageWords k

set_option maxHeartbeats 2000000 in
theorem _ensureDefaultRecoveryInitialized_success {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {u : Unit}
    (h : IdleCreditVault._ensureDefaultRecoveryInitialized ctx s = ContractResult.success u t) :
    (∀ k, t.storageWords k = recoveryInitializedWords s k) ∧
    t.thisAddress = s.thisAddress ∧ t.sender = s.sender := by
  simp only [IdleCreditVault._ensureDefaultRecoveryInitialized,
    IdleCreditVault._cdoEpochEndDate, IdleCreditVault._cdoDefaulted,
    bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals try (solve |
    refine ⟨?_,rfl,rfl⟩
    intro k
    simp_all [recoveryInitializedWords,
      IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.pendingWithdraws,
      IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.canTransfer,
      ContractState.writeSlot, ContractState.withStorageWords]
    all_goals try (split_ifs <;> simp_all))
  obtain ⟨c1,r1,rfl⟩ := staticCall_frame "IIdleCDOEpochVariant.epochEndDate" _ _ _ _ _ _ _ _ (by assumption)
  obtain ⟨c2,r2,rfl⟩ := staticCall_frame "IIdleCDOEpochVariant.defaulted" _ _ _ _ _ _ _ _ (by assumption)
  refine ⟨?_,rfl,rfl⟩
  intro k
  simp_all [recoveryInitializedWords, withCallsRd,
    IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.pendingWithdraws,
    IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.canTransfer,
    ContractState.writeSlot, ContractState.withStorageWords]
  all_goals try (split_ifs <;> simp_all)

theorem _ensureDefaultRecoveryInitialized_frame {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {u : Unit}
    (h : IdleCreditVault._ensureDefaultRecoveryInitialized ctx s = ContractResult.success u t)
    (k : StorageKey) (h231 : k ≠ .slot 231) (h214 : k ≠ .slot 214)
    (h211 : k ≠ .slot 211) (h218 : k ≠ .slot 218) :
    t.storageWords k = s.storageWords k := by
  rw [(_ensureDefaultRecoveryInitialized_success h).1]
  simp [recoveryInitializedWords,h231,h214,h211,h218]

def lossEpoch (s : ContractState) (user : Address) : Uint256 := s.readMap 215 user
def lossPrice (s : ContractState) (user : Address) : Uint256 := s.readMapUint 230 (lossEpoch s user)
def lossBasis (s : ContractState) (user : Address) : Uint256 := epochClaimBasis s user (lossEpoch s user)
def lossBurn (s : ContractState) (user : Address) : Uint256 := epochBurn s user (lossEpoch s user)
def lossAmount (s : ContractState) (user : Address) : Uint256 :=
  if lossPrice s user = 0 then 0 else if lossBasis s user = 0 then 0
  else lossBasis s user * lossPrice s user / IdleCreditVault.RECOVERY_FULL

def lossBurnWords (s : ContractState) (user : Address) (k : StorageKey) : Uint256 :=
  if lossPrice s user = 0 then s.storageWords k
  else if lossBasis s user = 0 then clearedWords s user (lossEpoch s user) false k
  else if k = .slot 103 then EVM.Uint256.sub (s.readSlot 103) (lossBurn s user)
  else if k = .map 101 user then EVM.Uint256.sub (s.readMap 101 user) (lossBurn s user)
  else clearedWords s user (lossEpoch s user) false k

def LossAdjustedClaimPost (s t : ContractState) (user : Address) (amount : Uint256) : Prop :=
  amount = lossAmount s user ∧ ∃ m : ContractState,
    (∀ k, m.storageWords k = lossBurnWords s user k) ∧
    m.thisAddress = s.thisAddress ∧ m.sender = s.sender ∧ FundedPayment m t user amount

theorem lossBasis_ne_zero {s : ContractState} {user : Address} {basis : Uint256}
    (hc : basis = lossBasis s user) (h : ¬ (basis == 0) = true) : lossBasis s user ≠ 0 := by
  rw [← hc]; simpa using h

theorem lossPrice_ne_zero {s : ContractState} {user : Address}
    (h : ¬ (lossPrice s user == 0) = true) : lossPrice s user ≠ 0 := by simpa using h

set_option maxHeartbeats 4000000 in
theorem _claimLossAdjustedWithdrawRequest_success {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimLossAdjustedWithdrawRequest ctx user s = ContractResult.success amount t) :
    LossAdjustedClaimPost s t user amount := by
  unfold LossAdjustedClaimPost
  simp only [IdleCreditVault._claimLossAdjustedWithdrawRequest, bind_assoc_c, pure_bind_c] at h
  claims_run
  · refine ⟨?_, _, ?_, rfl, rfl, ⟨Or.inl ⟨rfl,rfl⟩, fun hn => absurd rfl hn⟩⟩
    · simp_all [lossAmount,lossPrice,lossEpoch,IdleCreditVault.lastWithdrawRequest,
        IdleCreditVault.lossRecoveryPriceByEpoch]
    · intro k
      simp_all [lossBurnWords,lossPrice,lossEpoch,IdleCreditVault.lastWithdrawRequest,
        IdleCreditVault.lossRecoveryPriceByEpoch]
  · have hc := _clearWithdrawClaimForEpoch_success (h := by assumption)
    refine ⟨?_, _, ?_, hc.2.2.2.1, hc.2.2.2.2, ⟨Or.inl ⟨rfl,rfl⟩,fun hn => absurd rfl hn⟩⟩
    · simp_all [lossAmount,lossBasis,lossPrice,lossEpoch,IdleCreditVault.lastWithdrawRequest,
        IdleCreditVault.lossRecoveryPriceByEpoch]
    · intro k
      simp_all [lossBurnWords,lossBasis,lossPrice,lossEpoch,IdleCreditVault.lastWithdrawRequest,
        IdleCreditVault.lossRecoveryPriceByEpoch]
  · have hc := _clearWithdrawClaimForEpoch_success (h := by assumption)
    have hn := lossBasis_ne_zero hc.1 (by assumption)
    have hnp := lossPrice_ne_zero (by assumption)
    simp only [lossBasis,lossEpoch,ContractState.readMap,ContractState.storageMap] at hn
    simp only [lossPrice,lossEpoch,ContractState.readMapUint,ContractState.storageMapUint,
      ContractState.readMap,ContractState.storageMap] at hnp
    have hb := strategyBurn_success (h := by assumption)
    have hp := _transferFundedClaim_post (h := by assumption)
    have hpaid := hp (by
      simpa [hb.2.2.1,hb.2.2.2.2,hc.2.2.1,hc.2.2.2.1,clearedWords,
        ContractState.readAddrSlot,ContractState.storageAddr,IdleCreditVault.lastWithdrawRequest] using hSU)
    refine ⟨?_, _, ?_, ?_, ?_, hpaid⟩
    all_goals simp [hn,hnp,hc.1,hc.2.1,lossAmount,lossBasis,lossBurn,lossPrice,lossEpoch,
      lossBurnWords,clearedWords,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2,
      hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2,
      ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,
      ContractState.readMapUint,ContractState.storageMapUint,
      IdleCreditVault.lastWithdrawRequest,IdleCreditVault.lossRecoveryPriceByEpoch,IdleCreditVault.RECOVERY_FULL]
    all_goals try intro k
    all_goals try (split_ifs <;> simp_all [hn,hnp])
theorem _claimLossAdjustedWithdrawRequest_local {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimLossAdjustedWithdrawRequest ctx user s = ContractResult.success amount t)
    (k : StorageKey) (hplain : IsPlain k) :
    t.storageWords k = lossBurnWords s user k := by
  obtain ⟨_, m, hm, _, _, hp⟩ := _claimLossAdjustedWithdrawRequest_success hSU h
  have he : t.storageWords k = m.storageWords k := by
    rcases hp.1 with ⟨_, rfl⟩ | ⟨_, _, _, ht⟩
    · rfl
    · rcases hplain with hs | hn
      · rw [hs]; exact ht.hslot _
      · exact ht.hplain k hn
  exact he.trans (hm k)

def LossAdjustedKey (user : Address) (epoch : Uint256) (k : StorageKey) : Prop :=
  k = .slot 103 ∨ k = .map 101 user ∨
  k = .mapChain 226 [user.toNat, epoch.val] 0 ∨ k = .map 209 user ∨
  k = .mapChain 219 [user.toNat] 0 ∨ k = .mapChain 219 [user.toNat] 1 ∨ k = .map 215 user

theorem _claimLossAdjustedWithdrawRequest_frame {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimLossAdjustedWithdrawRequest ctx user s = ContractResult.success amount t)
    (k : StorageKey) (hplain : IsPlain k) (hkeep : ¬ LossAdjustedKey user (lossEpoch s user) k) :
    t.storageWords k = s.storageWords k := by
  rw [_claimLossAdjustedWithdrawRequest_local hSU h k hplain]
  simp only [LossAdjustedKey, not_or] at hkeep
  obtain ⟨h103,h101,h226,h209,h0,h1,h215⟩ := hkeep
  simp [lossBurnWords,clearedWords,h103,h101,h226,h209,h0,h1,h215]

theorem _claimLossAdjustedWithdrawRequest_lastRequest {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimLossAdjustedWithdrawRequest ctx user s = ContractResult.success amount t) :
    t.readMap IdleCreditVault.lastWithdrawRequest.slot user =
      if lossPrice s user = 0 then s.readMap IdleCreditVault.lastWithdrawRequest.slot user
      else if lossBasis s user = 0 then s.readMap IdleCreditVault.lastWithdrawRequest.slot user else 0 := by
  unfold ContractState.readMap ContractState.storageMap
  rw [_claimLossAdjustedWithdrawRequest_local hSU h _ (Or.inr rfl)]
  simp [lossBurnWords,clearedWords,lossBasis,lossEpoch,IdleCreditVault.lastWithdrawRequest,
    ContractState.readMap,ContractState.storageMap]

theorem _claimLossAdjustedWithdrawRequest_recovery {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimLossAdjustedWithdrawRequest ctx user s = ContractResult.success amount t) :
    t.readSlot IdleCreditVault.defaultRecoveryReserve.slot = s.readSlot IdleCreditVault.defaultRecoveryReserve.slot ∧
    t.readSlot IdleCreditVault.defaultRecoveryPrice.slot = s.readSlot IdleCreditVault.defaultRecoveryPrice.slot ∧
    t.readSlot IdleCreditVault.defaultRecoveryEpoch.slot = s.readSlot IdleCreditVault.defaultRecoveryEpoch.slot ∧
    t.readSlot IdleCreditVault.defaultRecoveryFinalized.slot = s.readSlot IdleCreditVault.defaultRecoveryFinalized.slot ∧
    t.readSlot IdleCreditVault.defaultInstantWithdrawsFinalized.slot = s.readSlot IdleCreditVault.defaultInstantWithdrawsFinalized.slot := by
  unfold ContractState.readSlot ContractState.storage
  repeat' constructor
  all_goals apply _claimLossAdjustedWithdrawRequest_frame hSU h _ (Or.inl rfl)
  all_goals simp [LossAdjustedKey,IdleCreditVault.defaultRecoveryReserve,
    IdleCreditVault.defaultRecoveryPrice,IdleCreditVault.defaultRecoveryEpoch,
    IdleCreditVault.defaultRecoveryFinalized,IdleCreditVault.defaultInstantWithdrawsFinalized]

theorem lossAdjustedPost_balances {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : LossAdjustedClaimPost s t user amount) (a : Address) :
    ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user amount a := by
  obtain ⟨hamt, m, hm, ha, _, hp⟩ := hf
  clear hamt
  have hU : m.readAddrSlot 204 = s.readAddrSlot 204 := by
    show wordToAddress (m.storageWords (.addr 204)) = wordToAddress (s.storageWords (.addr 204))
    rw [hm]
    simp [lossBurnWords, clearedWords]
  have hbal : ∀ U a, ubal m U a = ubal s U a := by
    intro U a
    change m.storageWords (.scoped U.toNat (.map 0 a)) = s.storageWords (.scoped U.toNat (.map 0 a))
    rw [hm]
    simp [lossBurnWords, clearedWords]
  rcases hp.1 with ⟨hz, rfl⟩ | ⟨_, _, _, ht⟩
  · rw [hbal]
    simp only [hz, xferMap]
    have hsub : ∀ x : Uint256, EVM.Uint256.sub x 0 = x := fun x => Core.Uint256.sub_zero x
    have hadd : ∀ x : Uint256, EVM.Uint256.add x 0 = x := fun x => Core.Uint256.add_zero x
    split_ifs <;> simp_all only [hz, hsub, hadd]
  · have he := ht.hbal a
    simpa only [hU, ha, xferMap, hbal] using he

theorem _claimLossAdjustedWithdrawRequest_balances {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimLossAdjustedWithdrawRequest ctx user s = ContractResult.success amount t)
    (a : Address) :
    ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user amount a :=
  lossAdjustedPost_balances (_claimLossAdjustedWithdrawRequest_success hSU h) a


def defaultInstantBasis (s : ContractState) (user : Address) : Uint256 :=
  s.storageWords (.mapChain 228 [user.toNat,(s.readSlot 224).val] 0)
def defaultInstantPayout (s : ContractState) (user : Address) : Uint256 :=
  if defaultInstantBasis s user = 0 then 0
  else defaultInstantBasis s user * s.readSlot 223 / IdleCreditVault.RECOVERY_FULL

def defaultInstantBurnWords (s : ContractState) (user : Address) (k : StorageKey) : Uint256 :=
  if defaultInstantBasis s user = 0 then s.storageWords k
  else if k = .slot 103 then EVM.Uint256.sub (s.readSlot 103) (defaultInstantBasis s user)
  else if k = .map 101 user then EVM.Uint256.sub (s.readMap 101 user) (defaultInstantBasis s user)
  else if k = .mapChain 228 [user.toNat,(s.readSlot 224).val] 0 then 0
  else if k = .map 210 user then s.readMap 210 user - defaultInstantBasis s user
  else if k = .slot 212 then
    if s.readSlot 212 ≤ defaultInstantBasis s user then 0 else s.readSlot 212 - defaultInstantBasis s user
  else if k = .mapUint 229 (s.readSlot 224) then s.readMapUint 229 (s.readSlot 224) - defaultInstantBasis s user
  else s.storageWords k

def DefaultInstantClaimPost (s t : ContractState) (user : Address) (basis : Uint256) : Prop :=
  basis = defaultInstantBasis s user ∧ ∃ m : ContractState,
    (∀ k, m.storageWords k = defaultInstantBurnWords s user k) ∧
    m.thisAddress = s.thisAddress ∧ m.sender = s.sender ∧
    RecoveryPayment m t user (defaultInstantPayout s user)

set_option maxHeartbeats 4000000 in
theorem _claimDefaultedInstantWithdrawRequest_success {ctx : Contracts.ExecutableCallContext}
    {user : Address} {basis : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user s = ContractResult.success basis t) :
    DefaultInstantClaimPost s t user basis := by
  unfold DefaultInstantClaimPost
  simp only [IdleCreditVault._claimDefaultedInstantWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  claims_run
  all_goals try (solve |
    refine ⟨rfl,_,?_,rfl,rfl,?_⟩
    all_goals simp_all [RecoveryPayment,defaultInstantBurnWords,defaultInstantPayout,defaultInstantBasis,
      IdleCreditVault.instantWithdrawsRequestsByEpoch,IdleCreditVault.defaultRecoveryEpoch,
      ContractState.readMapChain,ContractState.storageMapChain])
  all_goals
    have hb := strategyBurn_success (h := by assumption)
    have hp := _transferDefaultRecovery_success (h := by assumption)
    have hpaid := hp (by
      simpa [hb.2.2.1,hb.2.2.2.2,ContractState.readAddrSlot,ContractState.storageAddr,
        ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapChain,
        ContractState.writeMapUint,ContractState.withStorageWords,mapState,
        IdleCreditVault.instantWithdrawsRequestsByEpoch,IdleCreditVault.instantWithdrawsRequests,
        IdleCreditVault.pendingInstantWithdraws,IdleCreditVault.instantWithdrawClaimsByEpoch] using hSU)
    have hstep : ∃ m : ContractState, m = _ ∧ RecoveryPayment m _ user _ :=
      ⟨_,rfl,hpaid⟩
    obtain ⟨m,hm,hpm⟩ := hstep
    refine ⟨rfl,m,?_,?_,?_,?_⟩
    all_goals simp [hm,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2,defaultInstantBurnWords,
      defaultInstantPayout,defaultInstantBasis,RecoveryPayment,
      ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,
      ContractState.readMapChain,ContractState.storageMapChain,ContractState.readMapUint,ContractState.storageMapUint,
      ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapChain,
      ContractState.writeMapUint,ContractState.withStorageWords,mapState,
      IdleCreditVault.instantWithdrawsRequestsByEpoch,IdleCreditVault.instantWithdrawsRequests,
      IdleCreditVault.pendingInstantWithdraws,IdleCreditVault.instantWithdrawClaimsByEpoch,
      IdleCreditVault.defaultRecoveryEpoch,IdleCreditVault.defaultRecoveryPrice,IdleCreditVault.RECOVERY_FULL] at *
    all_goals try intro k
    all_goals try (split_ifs <;> simp_all)
    all_goals try (first | rfl | omega)
theorem _claimDefaultedInstantWithdrawRequest_local {ctx : Contracts.ExecutableCallContext}
    {user : Address} {basis : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user s = ContractResult.success basis t)
    (k : StorageKey) (hplain : IsPlain k) :
    t.storageWords k = if k = .slot 222 then s.readSlot 222 - defaultInstantPayout s user
      else defaultInstantBurnWords s user k := by
  obtain ⟨_, m, hm, ha, hs, hp⟩ := _claimDefaultedInstantWithdrawRequest_success hSU h
  have hr : m.readSlot 222 = s.readSlot 222 := by
    simp [ContractState.readSlot, ContractState.storage, hm, defaultInstantBurnWords, clearedWords]
  rcases hp.1 with ⟨hz, rfl⟩ | ⟨_, ht⟩
  · by_cases hk : k = .slot 222
    · subst k
      simpa [hz, Core.Uint256.sub_zero, ContractState.readSlot, ContractState.storage] using hr
    · simp [hk, hm]
  · have he : t.storageWords k =
        if k = .slot 222 then m.readSlot 222 - defaultInstantPayout s user else m.storageWords k := by
      rcases hplain with hk | hk
      · rw [hk, ht.hslot]
        simp [ContractState.writeSlot, ← hk]
      · rw [ht.hplain k hk]
        simp [ContractState.writeSlot]
    rw [he, hr]
    simp only [hm]

def DefaultInstantKey (user : Address) (epoch : Uint256) (k : StorageKey) : Prop :=
  k = .slot 103 ∨ k = .map 101 user ∨ k = .slot 222 ∨
  k = .mapChain 228 [user.toNat,epoch.val] 0 ∨ k = .map 210 user ∨
  k = .slot 212 ∨ k = .mapUint 229 epoch

theorem _claimDefaultedInstantWithdrawRequest_frame {ctx : Contracts.ExecutableCallContext}
    {user : Address} {basis : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user s = ContractResult.success basis t)
    (k : StorageKey) (hplain : IsPlain k) (hkeep : ¬ DefaultInstantKey user (s.readSlot 224) k) :
    t.storageWords k = s.storageWords k := by
  rw [_claimDefaultedInstantWithdrawRequest_local hSU h k hplain]
  simp only [DefaultInstantKey,not_or] at hkeep
  obtain ⟨h103,h101,h222,h228,h210,h212,h229⟩ := hkeep
  simp [defaultInstantBurnWords,h103,h101,h222,h228,h210,h212,h229]

theorem _claimDefaultedInstantWithdrawRequest_epochReceipt {ctx : Contracts.ExecutableCallContext}
    {user : Address} {basis : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user s = ContractResult.success basis t) :
    t.readMapChain IdleCreditVault.instantWithdrawsRequestsByEpoch.slot
      [user.toNat,(s.readSlot IdleCreditVault.defaultRecoveryEpoch.slot).val] 0 = 0 := by
  unfold ContractState.readMapChain ContractState.storageMapChain
  rw [_claimDefaultedInstantWithdrawRequest_local hSU h _ (Or.inr rfl)]
  simp [defaultInstantBurnWords,IdleCreditVault.instantWithdrawsRequestsByEpoch,
    IdleCreditVault.defaultRecoveryEpoch]
  intro hz
  simpa [defaultInstantBasis] using hz

theorem _claimDefaultedInstantWithdrawRequest_reserve {ctx : Contracts.ExecutableCallContext}
    {user : Address} {basis : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user s = ContractResult.success basis t) :
    t.readSlot IdleCreditVault.defaultRecoveryReserve.slot =
      s.readSlot IdleCreditVault.defaultRecoveryReserve.slot - defaultInstantPayout s user := by
  unfold ContractState.readSlot ContractState.storage
  rw [_claimDefaultedInstantWithdrawRequest_local hSU h _ (Or.inl rfl)]
  simp [IdleCreditVault.defaultRecoveryReserve,ContractState.readSlot,ContractState.storage]

theorem _claimDefaultedInstantWithdrawRequest_pending {ctx : Contracts.ExecutableCallContext}
    {user : Address} {basis : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user s = ContractResult.success basis t) :
    t.readSlot IdleCreditVault.pendingInstantWithdraws.slot =
      if defaultInstantBasis s user = 0 then s.readSlot IdleCreditVault.pendingInstantWithdraws.slot
      else if s.readSlot IdleCreditVault.pendingInstantWithdraws.slot ≤ defaultInstantBasis s user then 0
      else s.readSlot IdleCreditVault.pendingInstantWithdraws.slot - defaultInstantBasis s user := by
  unfold ContractState.readSlot ContractState.storage
  rw [_claimDefaultedInstantWithdrawRequest_local hSU h _ (Or.inl rfl)]
  simp [defaultInstantBurnWords,IdleCreditVault.pendingInstantWithdraws,
    ContractState.readSlot,ContractState.storage]

theorem _claimDefaultedInstantWithdrawRequest_epochClaims {ctx : Contracts.ExecutableCallContext}
    {user : Address} {basis : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user s = ContractResult.success basis t) :
    t.readMapUint IdleCreditVault.instantWithdrawClaimsByEpoch.slot
      (s.readSlot IdleCreditVault.defaultRecoveryEpoch.slot) =
      if defaultInstantBasis s user = 0 then s.readMapUint IdleCreditVault.instantWithdrawClaimsByEpoch.slot
        (s.readSlot IdleCreditVault.defaultRecoveryEpoch.slot)
      else s.readMapUint IdleCreditVault.instantWithdrawClaimsByEpoch.slot
        (s.readSlot IdleCreditVault.defaultRecoveryEpoch.slot) - defaultInstantBasis s user := by
  unfold ContractState.readMapUint ContractState.storageMapUint
  rw [_claimDefaultedInstantWithdrawRequest_local hSU h _ (Or.inr rfl)]
  simp [defaultInstantBurnWords,IdleCreditVault.instantWithdrawClaimsByEpoch,
    IdleCreditVault.defaultRecoveryEpoch,ContractState.readMapUint,ContractState.storageMapUint]

theorem _claimDefaultedInstantWithdrawRequest_balances {ctx : Contracts.ExecutableCallContext}
    {user : Address} {basis : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user s = ContractResult.success basis t)
    (a : Address) :
    ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user (defaultInstantPayout s user) a := by
  obtain ⟨_, m, hm, ha, hs, hp⟩ := _claimDefaultedInstantWithdrawRequest_success hSU h
  have hU : m.readAddrSlot 204 = s.readAddrSlot 204 := by
    simp [ContractState.readAddrSlot, ContractState.storageAddr, hm, defaultInstantBurnWords]
  have hbal : ∀ U a, ubal m U a = ubal s U a := by
    intro U a
    simp [ubal, hm, defaultInstantBurnWords]
  rcases hp.1 with ⟨hz, rfl⟩ | ⟨_, ht⟩
  · rw [hbal]
    have hsub : ∀ x : Uint256, EVM.Uint256.sub x 0 = x := fun x => Core.Uint256.sub_zero x
    have hadd : ∀ x : Uint256, EVM.Uint256.add x 0 = x := fun x => Core.Uint256.add_zero x
    simp only [hz, xferMap]
    split_ifs <;> simp_all [hsub, hadd]
  · simpa only [hU, ha, xferMap, ubal_writeSlot, hbal] using ht.hbal a



theorem cdoWordField_refinedCtx {ctx : Contracts.ExecutableCallContext} {C S U : Address}
    {name : String} {fld : StorageSlot Uint256} {inst : Contracts.ExternalResult Uint256}
    (hinst : ∀ w : Uint256, inst.fromWords [w] = w)
    (hl : Links.paretoLinks C S U name C = some (Links.wordFieldLink fld))
    (href : RefinesPareto ctx C S U)
    {s t : ContractState} {v : Uint256} {sid : Nat}
    (h : @Contracts.externalStaticCallContractWordsTo Uint256 inst name C [].flatten
      ctx.adversary 1 sid s = ContractResult.success v t) (hne : s.thisAddress ≠ C) :
    v = s.storageWords (.contractSlot C.toNat fld.slot) :=
  request_linkedWord_read href hinst hl hne h

theorem _defaultActiveInterestBasis_refined_success {ctx : Contracts.ExecutableCallContext}
    {C S U : Address} {s t : ContractState} {v : Uint256}
    (hl : RefinesPareto ctx C S U) (hne : s.thisAddress ≠ C)
    (h : IdleCreditVault._defaultActiveInterestBasis ctx C s =
      ContractResult.success v t) : v = activeInterestBasis s C ∧ Frame s t := by
  simp only [IdleCreditVault._defaultActiveInterestBasis,
    IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoPendingWithdrawFees,
    IdleCreditVault._cdoFee, bind_assoc_c, pure_bind_c] at h
  peel interest s1 h1
  have e1 := cdoWordField_refinedCtx (name := "IIdleCDOEpochVariant.expectedEpochInterest") (fld := Cdo.IdleCDOEpochVariant.expectedEpochInterest)
    (fun _ => rfl) (by simp [Links.paretoLinks, Links.cdoLinks]) hl h1 hne
  subst interest
  obtain ⟨c1, r1, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h1
  peel fees s2 h2
  have e2 := cdoWordField_refinedCtx (name := "IIdleCDOEpochVariant.pendingWithdrawFees") (fld := Cdo.IdleCDOEpochVariant.pendingWithdrawFees)
    (fun _ => rfl) (by simp [Links.paretoLinks, Links.cdoLinks]) hl h2 hne
  subst fees
  obtain ⟨c2, r2, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h2
  claims_run
  all_goals try (solve | (refine ⟨?_, ⟨_, _, rfl⟩⟩; simp_all [activeInterestBasis, cdoWord,
    withCallsRd, Cdo.IdleCDOEpochVariant.expectedEpochInterest, Cdo.IdleCDOEpochVariant.pendingWithdrawFees]))
  have ef := cdoWordField_refinedCtx (name := "IIdleCDOEpochVariant.fee") (fld := Cdo.IdleCDOEpochVariant.fee)
    (fun _ => rfl) (by simp [Links.paretoLinks, Links.cdoLinks]) hl hs hne
  obtain ⟨cf, rf, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs
  constructor
  · simp_all [activeInterestBasis, cdoWord, withCallsRd, Cdo.IdleCDOEpochVariant.fee,
      Cdo.IdleCDOEpochVariant.expectedEpochInterest, Cdo.IdleCDOEpochVariant.pendingWithdrawFees,
      IdleCreditVault.FULL_ALLOC]
  · exact ⟨_, _, rfl⟩

theorem _defaultActiveInterestBasis_refined_frame {ctx : Contracts.ExecutableCallContext}
    {C S U : Address} {s t : ContractState} {v : Uint256}
    (hl : RefinesPareto ctx C S U) (hne : s.thisAddress ≠ C)
    (h : IdleCreditVault._defaultActiveInterestBasis ctx C s =
      ContractResult.success v t) : Frame s t :=
  (_defaultActiveInterestBasis_refined_success hl hne h).2

theorem _defaultBBBasis_refined_success {ctx : Contracts.ExecutableCallContext}
    {C S U : Address} {balance interest : Uint256}
    {s t : ContractState} {v : Uint256}
    (hl : RefinesPareto ctx C S U) (hne : s.thisAddress ≠ C)
    (h : IdleCreditVault._defaultBBBasis ctx C balance interest s =
      ContractResult.success v t) : v = bbRecoveryBasis s C balance interest ∧ Frame s t := by
  simp only [IdleCreditVault._defaultBBBasis, IdleCreditVault._cdoLastNAVAA,
    IdleCreditVault._cdoLastNAVBB, IdleCreditVault._cdoTrancheAPRSplitRatio,
    bind_assoc_c, pure_bind_c] at h
  peel aa s1 h1
  have e1 := cdoWordField_refinedCtx (name := "IIdleCDOEpochVariant.lastNAVAA")
    (fld := Cdo.IdleCDOEpochVariant.lastNAVAA) (fun _ => rfl)
    (by simp [Links.paretoLinks, Links.cdoLinks]) hl h1 hne
  subst aa
  obtain ⟨c1, r1, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h1
  peel bb s2 h2
  have e2 := cdoWordField_refinedCtx (name := "IIdleCDOEpochVariant.lastNAVBB")
    (fld := Cdo.IdleCDOEpochVariant.lastNAVBB) (fun _ => rfl)
    (by simp [Links.paretoLinks, Links.cdoLinks]) hl h2 hne
  subst bb
  obtain ⟨c2, r2, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h2
  claims_run
  all_goals try (solve | (refine ⟨?_, ⟨_, _, rfl⟩⟩; simp_all [bbRecoveryBasis, cdoWord,
    withCallsRd, Cdo.IdleCDOEpochVariant.lastNAVAA, Cdo.IdleCDOEpochVariant.lastNAVBB]))
  have er := cdoWordField_refinedCtx (name := "IIdleCDOEpochVariant.trancheAPRSplitRatio")
    (fld := Cdo.IdleCDOEpochVariant.trancheAPRSplitRatio) (fun _ => rfl)
    (by simp [Links.paretoLinks, Links.cdoLinks]) hl hs hne
  obtain ⟨cr, rr, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs
  constructor
  · simp_all [bbRecoveryBasis, cdoWord, withCallsRd, Cdo.IdleCDOEpochVariant.lastNAVAA,
      Cdo.IdleCDOEpochVariant.lastNAVBB, Cdo.IdleCDOEpochVariant.trancheAPRSplitRatio,
      IdleCreditVault.FULL_ALLOC]
  · exact ⟨_, _, rfl⟩

theorem _defaultBBBasis_refined_frame {ctx : Contracts.ExecutableCallContext}
    {C S U : Address} {balance interest : Uint256}
    {s t : ContractState} {v : Uint256}
    (hl : RefinesPareto ctx C S U) (hne : s.thisAddress ≠ C)
    (h : IdleCreditVault._defaultBBBasis ctx C balance interest s =
      ContractResult.success v t) : Frame s t := (_defaultBBBasis_refined_success hl hne h).2



def WiringFrame (s t : ContractState) : Prop :=
  t.thisAddress = s.thisAddress ∧ t.sender = s.sender ∧ ∀ n, t.readAddrSlot n = s.readAddrSlot n

theorem WiringFrame.trans {s m t : ContractState} (a : WiringFrame s m) (b : WiringFrame m t) :
    WiringFrame s t := ⟨b.1.trans a.1,b.2.1.trans a.2.1,fun n => (b.2.2 n).trans (a.2.2 n)⟩

theorem fundedPayment_wiring {s t : ContractState} {user : Address} {amount : Uint256}
    (h : FundedPayment s t user amount) : WiringFrame s t := by
  rcases h.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
  · exact ⟨rfl,rfl,fun _ => rfl⟩
  · refine ⟨ht.hthis,ht.hsender,?_⟩
    intro n
    unfold ContractState.readAddrSlot ContractState.storageAddr
    rw [ht.hplain (.addr n) rfl]

theorem recoveryPayment_wiring {s t : ContractState} {user : Address} {amount : Uint256}
    (h : RecoveryPayment s t user amount) : WiringFrame s t := by
  rcases h.1 with ⟨_,rfl⟩ | ⟨_,ht⟩
  · exact ⟨rfl,rfl,fun _ => rfl⟩
  · refine ⟨ht.hthis,ht.hsender,?_⟩
    intro n
    unfold ContractState.readAddrSlot ContractState.storageAddr
    rw [ht.hplain (.addr n) rfl]
    simp [ContractState.writeSlot]

theorem fundedPost_wiring {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {user : Address} {amount : Uint256}
    (h : FundedPost ctx s t user amount) : WiringFrame s t := by
  obtain ⟨_,m,hm,ha,hs,hp⟩ := h.1
  apply WiringFrame.trans (m := m) ?_ (fundedPayment_wiring hp)
  refine ⟨ha,hs,?_⟩
  intro n
  simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,fundedWords,settledWords]

theorem defaultedClaimPost_wiring {s t : ContractState} {user : Address} {amount : Uint256}
    (h : DefaultedClaimPost s t user amount) : WiringFrame s t := by
  obtain ⟨_,m,hm,ha,hs,hp⟩ := h
  apply WiringFrame.trans (m := m) ?_ (recoveryPayment_wiring hp)
  refine ⟨ha,hs,?_⟩
  intro n
  simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,defaultedBurnWords,clearedWords]

theorem lossAdjustedClaimPost_wiring {s t : ContractState} {user : Address} {amount : Uint256}
    (h : LossAdjustedClaimPost s t user amount) : WiringFrame s t := by
  obtain ⟨_,m,hm,ha,hs,hp⟩ := h
  apply WiringFrame.trans (m := m) ?_ (fundedPayment_wiring hp)
  refine ⟨ha,hs,?_⟩
  intro n
  simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,lossBurnWords,clearedWords]

theorem defaultInstantClaimPost_wiring {s t : ContractState} {user : Address} {basis : Uint256}
    (h : DefaultInstantClaimPost s t user basis) : WiringFrame s t := by
  obtain ⟨_,m,hm,ha,hs,hp⟩ := h
  apply WiringFrame.trans (m := m) ?_ (recoveryPayment_wiring hp)
  refine ⟨ha,hs,?_⟩
  intro n
  simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,defaultInstantBurnWords]

theorem postDefaultClaimPost_zero {s t : ContractState} {user : Address}
    (h : PostDefaultClaimPost s t user 0) : t = s := by
  rcases h.2 with ⟨_,he⟩ | ⟨hn,_⟩
  · exact he
  · exact absurd rfl hn

theorem _onlyIdleCDO_success {s t : ContractState} {u : Unit}
    (h : IdleCreditVault._onlyIdleCDO s = ContractResult.success u t) :
    s.sender = s.readAddrSlot IdleCreditVault.idleCDO.slot ∧ t = s := by
  simp only [IdleCreditVault._onlyIdleCDO,bind_assoc_c,pure_bind_c] at h
  claims_run
  simp_all
theorem postDefaultClaimPost_zero_branch {s t : ContractState} {user : Address} {amount : Uint256}
    (h : PostDefaultClaimPost s t user amount) (hz : ¬ (amount != 0) = true) :
    t = s ∧ s.readMap 227 user = 0 := by
  have he : amount = 0 := by simpa using hz
  subst amount
  exact ⟨postDefaultClaimPost_zero h,h.1.symm⟩

def WithdrawClaimPost (ctx : Contracts.ExecutableCallContext) (s t : ContractState) (user : Address) (amount : Uint256) : Prop :=
  s.sender = s.readAddrSlot IdleCreditVault.idleCDO.slot ∧
  ((s.readSlot 225 ≠ 0 ∧ amount ≠ 0 ∧ PostDefaultClaimPost s t user amount) ∨
    ∃ d l : ContractState, ∃ aD aL aF : Uint256,
      ((s.readSlot 225 = 0 ∧ d = s ∧ aD = 0) ∨
        (s.readSlot 225 ≠ 0 ∧ s.readMap 227 user = 0 ∧ DefaultedClaimPost s d user aD)) ∧
      LossAdjustedClaimPost d l user aL ∧ FundedPost ctx l t user aF ∧
      amount = (aD + aL) + aF)

set_option maxHeartbeats 4000000 in
theorem claimWithdrawRequest_success {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = ContractResult.success amount t) :
    WithdrawClaimPost ctx s t user amount := by
  unfold WithdrawClaimPost
  simp only [IdleCreditVault.claimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  claims_run
  all_goals
    have ho := _onlyIdleCDO_success (h := by assumption)
    obtain ⟨hauth,rfl⟩ := ho
    refine ⟨hauth,?_⟩
  · have hp := _claimPostDefaultWithdrawRequest_success hSU (h := by assumption)
    exact Or.inl ⟨by simp_all [IdleCreditVault.defaultRecoveryFinalized],by simp_all,hp⟩
  · have hp := _claimPostDefaultWithdrawRequest_success hSU (h := by assumption)
    have hp0 := postDefaultClaimPost_zero_branch hp (by assumption)
    obtain ⟨rfl,hreq⟩ := hp0
    have hd := _claimDefaultedWithdrawRequest_success hSU (h := by assumption)
    have wd := defaultedClaimPost_wiring hd
    have hl0 := _claimLossAdjustedWithdrawRequest_success (h := by assumption)
    have hl := hl0 (by simpa [wd.1,wd.2.2 204] using hSU)
    have wl := lossAdjustedClaimPost_wiring hl
    have hf0 := _claimFundedWithdrawRequest_success (h := by assumption)
    have hf := hf0 (by simpa [wl.1,wl.2.2 204,wd.1,wd.2.2 204] using hSU)
    refine Or.inr ⟨_,_,_,_,_,Or.inr ⟨?_,hreq,hd⟩,hl,hf,rfl⟩
    simp_all [IdleCreditVault.defaultRecoveryFinalized]
  · have hl := _claimLossAdjustedWithdrawRequest_success hSU (h := by assumption)
    have wl := lossAdjustedClaimPost_wiring hl
    have hf0 := _claimFundedWithdrawRequest_success (h := by assumption)
    have hf := hf0 (by simpa [wl.1,wl.2.2 204] using hSU)
    refine Or.inr ⟨_,_,0,_,_,Or.inl ⟨?_,rfl,rfl⟩,hl,hf,?_⟩
    · simp_all [IdleCreditVault.defaultRecoveryFinalized]
    · simp [Core.Uint256.zero_add]

theorem fundedPost_frame {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : FundedPost ctx s t user amount) (k : StorageKey) (hplain : IsPlain k)
    (hkeep : ¬ FundedKey user k) : t.storageWords k = s.storageWords k := by
  obtain ⟨_, m, hm, _, _, hp⟩ := hf.1
  have he : t.storageWords k = m.storageWords k := by
    rcases hp.1 with ⟨_, rfl⟩ | ⟨_, _, _, ht⟩
    · rfl
    · rcases hplain with hs | hn
      · rw [hs]; exact ht.hslot _
      · exact ht.hplain k hn
  rw [he, hm k, fundedWords_frame s user k hkeep]


theorem postDefaultClaimPost_frame {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : PostDefaultClaimPost s t user amount) (k : StorageKey) (hplain : IsPlain k)
    (hkeep : ¬ PostDefaultKey user k) : t.storageWords k = s.storageWords k := by
  obtain ⟨_, hp⟩ := hf
  rcases hp with ⟨_, rfl⟩ | ⟨_, m, hm, ha, hs, hp⟩
  · rfl
  · have he : t.storageWords k = m.storageWords k := by
      rcases hp.1 with ⟨_, rfl⟩ | ⟨_, ht⟩
      · rfl
      · have hn : k ≠ .slot 222 := by simpa [PostDefaultKey] using fun he => hkeep (Or.inr (Or.inr (Or.inr he)))
        rcases hplain with hslot | hp
        · rw [hslot, ht.hslot]
          simp [ContractState.writeSlot, hn, ← hslot]
        · rw [ht.hplain k hp]
          simp [ContractState.writeSlot, hn]
    rw [he, hm]
    simp only [PostDefaultKey, not_or] at hkeep
    obtain ⟨h103, h101, h227, h222⟩ := hkeep
    simp [postDefaultBurnWords, h103, h101, h227]


theorem defaultedClaimPost_local {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : DefaultedClaimPost s t user amount) (k : StorageKey) (hplain : IsPlain k) :
    t.storageWords k = if k = .slot 222 then s.readSlot 222 - amount
      else defaultedBurnWords s user k := by
  obtain ⟨_, m, hm, ha, hs, hp⟩ := hf
  have hr : m.readSlot 222 = s.readSlot 222 := by
    simp [ContractState.readSlot, ContractState.storage, hm, defaultedBurnWords, clearedWords]
  rcases hp.1 with ⟨hz, rfl⟩ | ⟨_, ht⟩
  · by_cases hk : k = .slot 222
    · subst k
      simpa [hz, Core.Uint256.sub_zero, ContractState.readSlot, ContractState.storage] using hr
    · simp [hk, hm]
  · have he : t.storageWords k =
        if k = .slot 222 then m.readSlot 222 - amount else m.storageWords k := by
      rcases hplain with hk | hk
      · rw [hk, ht.hslot]
        simp [ContractState.writeSlot, ← hk]
      · rw [ht.hplain k hk]
        simp [ContractState.writeSlot]
    rw [he, hr]
    simp only [hm]


theorem defaultedClaimPost_frame {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : DefaultedClaimPost s t user amount) (k : StorageKey) (hplain : IsPlain k)
    (hkeep : ¬ DefaultedKey user (s.readSlot 224) k) : t.storageWords k = s.storageWords k := by
  rw [defaultedClaimPost_local hf k hplain]
  simp only [DefaultedKey, not_or] at hkeep
  obtain ⟨h103,h101,h211,h222,h226,h209,h218,h0,h1,h215⟩ := hkeep
  simp [defaultedBurnWords, clearedWords,h103,h101,h211,h222,h226,h209,h218,h0,h1,h215]


theorem lossAdjustedClaimPost_frame {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : LossAdjustedClaimPost s t user amount) (k : StorageKey) (hplain : IsPlain k)
    (hkeep : ¬ LossAdjustedKey user (lossEpoch s user) k) : t.storageWords k = s.storageWords k := by
  obtain ⟨_,m,hm,_,_,hp⟩ := hf
  have he : t.storageWords k = m.storageWords k := by
    rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
    · rfl
    · rcases hplain with hk | hk
      · rw [hk]; exact ht.hslot _
      · exact ht.hplain k hk
  rw [he,hm]
  simp only [LossAdjustedKey,not_or] at hkeep
  obtain ⟨h103,h101,h226,h209,h0,h1,h215⟩ := hkeep
  simp [lossBurnWords,clearedWords,h103,h101,h226,h209,h0,h1,h215]

theorem claimWithdrawRequest_frame {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = ContractResult.success amount t)
    (k : StorageKey) (hplain : IsPlain k)
    (hfunded : ¬ FundedKey user k) (hpost : ¬ PostDefaultKey user k)
    (hdefault : ∀ epoch, ¬ DefaultedKey user epoch k)
    (hloss : ∀ epoch, ¬ LossAdjustedKey user epoch k) :
    t.storageWords k = s.storageWords k := by
  obtain ⟨_,hp⟩ := claimWithdrawRequest_success hSU h
  rcases hp with ⟨_,_,hp⟩ | ⟨d,l,aD,aL,aF,hd,hl,hf,_⟩
  · exact postDefaultClaimPost_frame hp k hplain hpost
  · have heD : d.storageWords k = s.storageWords k := by
      rcases hd with ⟨_,rfl,_⟩ | ⟨_,_,hd⟩
      · rfl
      · exact defaultedClaimPost_frame hd k hplain (hdefault _)
    exact (fundedPost_frame hf k hplain hfunded).trans
      ((lossAdjustedClaimPost_frame hl k hplain (hloss _)).trans heD)

theorem postDefaultClaimPost_balances {user : Address} {amount : Uint256} {s t : ContractState}
    (hf : PostDefaultClaimPost s t user amount)
    (a : Address) :
    ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user amount a := by
  obtain ⟨_, hp⟩ := hf
  rcases hp with ⟨hz, rfl⟩ | ⟨hn, m, hm, ha, hs, hp⟩
  · have hsub : ∀ x : Uint256, EVM.Uint256.sub x 0 = x := fun x => Core.Uint256.sub_zero x
    have hadd : ∀ x : Uint256, EVM.Uint256.add x 0 = x := fun x => Core.Uint256.add_zero x
    simp only [hz, xferMap]
    split_ifs <;> simp_all [hsub, hadd]
  · have hU : m.readAddrSlot 204 = s.readAddrSlot 204 := by
      simp [ContractState.readAddrSlot, ContractState.storageAddr, hm, postDefaultBurnWords]
    have hbal : ∀ U a, ubal m U a = ubal s U a := by
      intro U a
      simp [ubal, hm, postDefaultBurnWords]
    rcases hp.1 with ⟨hz, _⟩ | ⟨_, ht⟩
    · exact absurd hz hn
    · simpa only [hU, ha, xferMap, ubal_writeSlot, hbal] using ht.hbal a

theorem defaultedClaimPost_balances {user : Address} {amount : Uint256} {s t : ContractState}
    (hf : DefaultedClaimPost s t user amount)
    (a : Address) :
    ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user amount a := by
  obtain ⟨_, m, hm, ha, hs, hp⟩ := hf
  have hU : m.readAddrSlot 204 = s.readAddrSlot 204 := by
    simp [ContractState.readAddrSlot, ContractState.storageAddr, hm, defaultedBurnWords, clearedWords]
  have hbal : ∀ U a, ubal m U a = ubal s U a := by
    intro U a
    simp [ubal, hm, defaultedBurnWords, clearedWords]
  rcases hp.1 with ⟨hz, rfl⟩ | ⟨_, ht⟩
  · rw [hbal]
    have hsub : ∀ x : Uint256, EVM.Uint256.sub x 0 = x := fun x => Core.Uint256.sub_zero x
    have hadd : ∀ x : Uint256, EVM.Uint256.add x 0 = x := fun x => Core.Uint256.add_zero x
    simp only [hz, xferMap]
    split_ifs <;> simp_all [hsub, hadd]
  · simpa only [hU, ha, xferMap, ubal_writeSlot, hbal] using ht.hbal a

theorem xferMap_zero (m : Address → Uint256) (f d a : Address) :
    xferMap m f d 0 a = m a := by
  have hsub : ∀ x : Uint256, EVM.Uint256.sub x 0 = x := fun x => Core.Uint256.sub_zero x
  have hadd : ∀ x : Uint256, EVM.Uint256.add x 0 = x := fun x => Core.Uint256.add_zero x
  unfold xferMap
  split_ifs <;> simp_all only [hsub,hadd]

theorem claimWithdrawRequest_balances {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = ContractResult.success amount t) :
    ∃ recovery loss funded : Uint256, amount = (recovery + loss) + funded ∧ ∀ a,
      ubal t (s.readAddrSlot 204) a =
        xferMap (xferMap (xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user recovery)
          s.thisAddress user loss) s.thisAddress user funded a := by
  obtain ⟨_,hp⟩ := claimWithdrawRequest_success hSU h
  rcases hp with ⟨_,_,hp⟩ | ⟨d,l,aD,aL,aF,hd,hl,hf,hamt⟩
  · refine ⟨amount,0,0,by simp [Core.Uint256.add_zero],?_⟩
    intro a
    simpa only [xferMap_zero] using postDefaultClaimPost_balances hp a
  · have wd : WiringFrame s d := by
      rcases hd with ⟨_,rfl,_⟩ | ⟨_,_,hd⟩
      · exact ⟨rfl,rfl,fun _ => rfl⟩
      · exact defaultedClaimPost_wiring hd
    have bD : ∀ a, ubal d (s.readAddrSlot 204) a =
        xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user aD a := by
      rcases hd with ⟨_,rfl,rfl⟩ | ⟨_,_,hd⟩
      · intro a; simp only [xferMap_zero]
      · exact defaultedClaimPost_balances hd
    have wl := lossAdjustedClaimPost_wiring hl
    have bL : ubal l (s.readAddrSlot 204) =
        xferMap (xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user aD)
          s.thisAddress user aL := by
      funext a
      simpa only [wd.1,wd.2.2 204,funext bD] using lossAdjustedPost_balances hl a
    refine ⟨aD,aL,aF,hamt,?_⟩
    intro a
    simpa only [wl.1,wl.2.2 204,wd.1,wd.2.2 204,bL] using fundedPost_balances hf a


def instantFundedWords (s : ContractState) (user : Address) (k : StorageKey) : Uint256 :=
  if k = .slot 103 then s.readSlot 103 - s.readMap 210 user
  else if k = .map 101 user then s.readMap 101 user - s.readMap 210 user
  else if k = .map 210 user then 0 else s.storageWords k

def InstantFundedPost (s t : ContractState) (user : Address) : Prop :=
  ∃ m : ContractState, (∀ k, m.storageWords k = instantFundedWords s user k) ∧
    m.thisAddress = s.thisAddress ∧ m.sender = s.sender ∧
    FundedPayment m t user (s.readMap 210 user)

def InstantClaimPost (s t : ContractState) (user : Address) : Prop :=
  s.sender = s.readAddrSlot IdleCreditVault.idleCDO.slot ∧
  ∃ d : ContractState,
    ((s.readSlot 225 ≠ 0 ∧ s.readSlot 1225001 ≠ 0 ∧
      ∃ basis, DefaultInstantClaimPost s d user basis) ∨
      ((s.readSlot 225 = 0 ∨ s.readSlot 1225001 = 0) ∧ d = s)) ∧
    InstantFundedPost d t user

theorem mapState_wiring (s : ContractState) (n : Nat) (user : Address) (v : Uint256) :
    WiringFrame s (mapState s n user v) := by
  refine ⟨rfl,rfl,?_⟩
  intro k
  simp [mapState,ContractState.writeMap,ContractState.readAddrSlot,ContractState.storageAddr]

theorem strategyBurn_wiring {user : Address} {amount : Uint256}
    {s t : ContractState} {u : Unit}
    (h : IdleCreditVault._burn user amount s = ContractResult.success u t) : WiringFrame s t := by
  obtain ⟨_,_,ha,hs,hw⟩ := strategyBurn_success h
  refine ⟨ha,hs,?_⟩
  intro n
  simp [ContractState.readAddrSlot,ContractState.storageAddr,hw]

set_option maxHeartbeats 4000000 in
theorem claimInstantWithdrawRequest_success {ctx : Contracts.ExecutableCallContext}
    {user : Address} {u : Unit} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = ContractResult.success u t) :
    InstantClaimPost s t user := by
  unfold InstantClaimPost
  simp only [IdleCreditVault.claimInstantWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  claims_run
  all_goals
    have ho := _onlyIdleCDO_success (h := by assumption)
    obtain ⟨hauth,rfl⟩ := ho
    have hb := strategyBurn_success (h := by assumption)
    have wb := strategyBurn_wiring (h := by assumption)
    have hp0 := _transferFundedClaim_post (h := by assumption)
    refine ⟨hauth,?_⟩
  · have hd := _claimDefaultedInstantWithdrawRequest_success hSU (h := by assumption)
    have wd := defaultInstantClaimPost_wiring hd
    have wm := WiringFrame.trans wb (mapState_wiring _ IdleCreditVault.instantWithdrawsRequests.slot user 0)
    have wa := WiringFrame.trans wd wm
    have hp := hp0 (by simpa only [wa.1,wa.2.2 204] using hSU)
    refine ⟨_,Or.inl ⟨?_,?_,_,hd⟩,?_⟩
    · simp_all [IdleCreditVault.defaultRecoveryFinalized]
    · simp_all [IdleCreditVault.defaultInstantWithdrawsFinalized]
    · obtain ⟨hn,hbal,ha,hs,hw⟩ := hb
      have he : ∃ m : ContractState, m = _ ∧ FundedPayment m _ user _ := ⟨_,rfl,hp⟩
      obtain ⟨m,hm,hpay⟩ := he
      refine ⟨m,?_,?_,?_,?_⟩
      all_goals simp [hm,ContractState.writeMap,hw,instantFundedWords,ha,hs,
        ContractState.readMap,ContractState.storageMap,mapState,IdleCreditVault.instantWithdrawsRequests] at *
      all_goals try assumption
      all_goals try (intro k; split_ifs <;> simp_all <;> try rfl)
  · have wa := WiringFrame.trans wb (mapState_wiring _ IdleCreditVault.instantWithdrawsRequests.slot user 0)
    have hp := hp0 (by simpa only [wa.1,wa.2.2 204] using hSU)
    refine ⟨_,Or.inr ⟨?_,rfl⟩,?_⟩
    · simp_all [IdleCreditVault.defaultRecoveryFinalized,
        IdleCreditVault.defaultInstantWithdrawsFinalized]
      tauto
    · obtain ⟨hn,hbal,ha,hs,hw⟩ := hb
      have he : ∃ m : ContractState, m = _ ∧ FundedPayment m _ user _ := ⟨_,rfl,hp⟩
      obtain ⟨m,hm,hpay⟩ := he
      refine ⟨m,?_,?_,?_,?_⟩
      all_goals simp [hm,ContractState.writeMap,hw,instantFundedWords,ha,hs,
        ContractState.readMap,ContractState.storageMap,mapState,IdleCreditVault.instantWithdrawsRequests] at *
      all_goals try assumption
      all_goals try (intro k; split_ifs <;> simp_all <;> try rfl)
theorem defaultInstantClaimPost_local {user : Address} {basis : Uint256} {s t : ContractState}
    (hf : DefaultInstantClaimPost s t user basis)
    (k : StorageKey) (hplain : IsPlain k) :
    t.storageWords k = if k = .slot 222 then s.readSlot 222 - defaultInstantPayout s user
      else defaultInstantBurnWords s user k := by
  obtain ⟨_, m, hm, ha, hs, hp⟩ := hf
  have hr : m.readSlot 222 = s.readSlot 222 := by
    simp [ContractState.readSlot, ContractState.storage, hm, defaultInstantBurnWords, clearedWords]
  rcases hp.1 with ⟨hz, rfl⟩ | ⟨_, ht⟩
  · by_cases hk : k = .slot 222
    · subst k
      simpa [hz, Core.Uint256.sub_zero, ContractState.readSlot, ContractState.storage] using hr
    · simp [hk, hm]
  · have he : t.storageWords k =
        if k = .slot 222 then m.readSlot 222 - defaultInstantPayout s user else m.storageWords k := by
      rcases hplain with hk | hk
      · rw [hk, ht.hslot]
        simp [ContractState.writeSlot, ← hk]
      · rw [ht.hplain k hk]
        simp [ContractState.writeSlot]
    rw [he, hr]
    simp only [hm]

theorem defaultInstantClaimPost_frame {user : Address} {basis : Uint256} {s t : ContractState}
    (hf : DefaultInstantClaimPost s t user basis)
    (k : StorageKey) (hplain : IsPlain k) (hkeep : ¬ DefaultInstantKey user (s.readSlot 224) k) :
    t.storageWords k = s.storageWords k := by
  rw [defaultInstantClaimPost_local hf k hplain]
  simp only [DefaultInstantKey,not_or] at hkeep
  obtain ⟨h103,h101,h222,h228,h210,h212,h229⟩ := hkeep
  simp [defaultInstantBurnWords,h103,h101,h222,h228,h210,h212,h229]

theorem defaultInstantClaimPost_balances {user : Address} {basis : Uint256} {s t : ContractState}
    (hf : DefaultInstantClaimPost s t user basis)
    (a : Address) :
    ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user (defaultInstantPayout s user) a := by
  obtain ⟨_, m, hm, ha, hs, hp⟩ := hf
  have hU : m.readAddrSlot 204 = s.readAddrSlot 204 := by
    simp [ContractState.readAddrSlot, ContractState.storageAddr, hm, defaultInstantBurnWords]
  have hbal : ∀ U a, ubal m U a = ubal s U a := by
    intro U a
    simp [ubal, hm, defaultInstantBurnWords]
  rcases hp.1 with ⟨hz, rfl⟩ | ⟨_, ht⟩
  · rw [hbal]
    have hsub : ∀ x : Uint256, EVM.Uint256.sub x 0 = x := fun x => Core.Uint256.sub_zero x
    have hadd : ∀ x : Uint256, EVM.Uint256.add x 0 = x := fun x => Core.Uint256.add_zero x
    simp only [hz, xferMap]
    split_ifs <;> simp_all [hsub, hadd]
  · simpa only [hU, ha, xferMap, ubal_writeSlot, hbal] using ht.hbal a

theorem instantFundedPost_local {s t : ContractState} {user : Address}
    (hf : InstantFundedPost s t user) (k : StorageKey) (hplain : IsPlain k) :
    t.storageWords k = instantFundedWords s user k := by
  obtain ⟨m,hm,_,_,hp⟩ := hf
  have he : t.storageWords k = m.storageWords k := by
    rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
    · rfl
    · rcases hplain with hk | hk
      · rw [hk]; exact ht.hslot _
      · exact ht.hplain k hk
  exact he.trans (hm k)

theorem instantFundedPost_wiring {s t : ContractState} {user : Address}
    (hf : InstantFundedPost s t user) : WiringFrame s t := by
  obtain ⟨m,hm,ha,hs,hp⟩ := hf
  apply WiringFrame.trans (m := m) ?_ (fundedPayment_wiring hp)
  refine ⟨ha,hs,?_⟩
  intro n
  simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,instantFundedWords]

theorem claimInstantWithdrawRequest_frame {ctx : Contracts.ExecutableCallContext}
    {user : Address} {u : Unit} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = ContractResult.success u t)
    (k : StorageKey) (hplain : IsPlain k)
    (hkeep : ∀ epoch, ¬ DefaultInstantKey user epoch k) :
    t.storageWords k = s.storageWords k := by
  obtain ⟨_,d,hd,hf⟩ := claimInstantWithdrawRequest_success hSU h
  have he : t.storageWords k = d.storageWords k := by
    rw [instantFundedPost_local hf k hplain]
    have hk := hkeep 0
    simp only [DefaultInstantKey,not_or] at hk
    simp [instantFundedWords,hk.1,hk.2.1,hk.2.2.2.2.1]
  apply he.trans
  rcases hd with ⟨_,_,basis,hd⟩ | ⟨_,rfl⟩
  · exact defaultInstantClaimPost_frame hd k hplain (hkeep _)
  · rfl

theorem claimInstantWithdrawRequest_receipt {ctx : Contracts.ExecutableCallContext}
    {user : Address} {u : Unit} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = ContractResult.success u t) :
    t.readMap IdleCreditVault.instantWithdrawsRequests.slot user = 0 := by
  obtain ⟨_,d,_,hf⟩ := claimInstantWithdrawRequest_success hSU h
  unfold ContractState.readMap ContractState.storageMap
  rw [instantFundedPost_local hf _ (Or.inr rfl)]
  simp [instantFundedWords,IdleCreditVault.instantWithdrawsRequests]

theorem instantFundedPost_balances {s t : ContractState} {user : Address}
    (hf : InstantFundedPost s t user) (a : Address) :
    ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user (s.readMap 210 user) a := by
  obtain ⟨m, hm, ha, _, hp⟩ := hf
  have hU : m.readAddrSlot 204 = s.readAddrSlot 204 := by
    show wordToAddress (m.storageWords (.addr 204)) = wordToAddress (s.storageWords (.addr 204))
    rw [hm]
    simp [instantFundedWords]
  have hbal : ∀ U a, ubal m U a = ubal s U a := by
    intro U a
    change m.storageWords (.scoped U.toNat (.map 0 a)) = s.storageWords (.scoped U.toNat (.map 0 a))
    rw [hm]
    simp [instantFundedWords]
  rcases hp.1 with ⟨hz, rfl⟩ | ⟨_, _, _, ht⟩
  · rw [hbal]
    simp only [hz, xferMap]
    have hsub : ∀ x : Uint256, EVM.Uint256.sub x 0 = x := fun x => Core.Uint256.sub_zero x
    have hadd : ∀ x : Uint256, EVM.Uint256.add x 0 = x := fun x => Core.Uint256.add_zero x
    split_ifs <;> simp_all only [hz, hsub, hadd]
  · have he := ht.hbal a
    simpa only [hU, ha, xferMap, hbal] using he

def instantRecoveryPayout (s : ContractState) (user : Address) : Uint256 :=
  if s.readSlot 225 ≠ 0 ∧ s.readSlot 1225001 ≠ 0 then defaultInstantPayout s user else 0

theorem claimInstantWithdrawRequest_reserve {ctx : Contracts.ExecutableCallContext}
    {user : Address} {u : Unit} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = ContractResult.success u t) :
    t.readSlot IdleCreditVault.defaultRecoveryReserve.slot =
      s.readSlot IdleCreditVault.defaultRecoveryReserve.slot - instantRecoveryPayout s user := by
  obtain ⟨_,d,hd,hf⟩ := claimInstantWithdrawRequest_success hSU h
  have he : t.readSlot 222 = d.readSlot 222 := by
    unfold ContractState.readSlot ContractState.storage
    rw [instantFundedPost_local hf _ (Or.inl rfl)]
    simp [instantFundedWords]
  change t.readSlot 222 = s.readSlot 222 - instantRecoveryPayout s user
  rw [he]
  rcases hd with ⟨h225,hflag,basis,hd⟩ | ⟨hflag,rfl⟩
  · have hr := defaultInstantClaimPost_local hd (.slot 222) (Or.inl rfl)
    simp only [instantRecoveryPayout]
    rw [if_pos (And.intro h225 hflag)]
    simpa [ContractState.readSlot,ContractState.storage] using hr
  · rcases hflag with hz | hz <;> simp [instantRecoveryPayout,hz,Core.Uint256.sub_zero]

theorem claimInstantWithdrawRequest_balances {ctx : Contracts.ExecutableCallContext}
    {user : Address} {u : Unit} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = ContractResult.success u t) :
    ∃ funded : Uint256, ∀ a,
      ubal t (s.readAddrSlot 204) a =
        xferMap (xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user
          (instantRecoveryPayout s user)) s.thisAddress user funded a := by
  obtain ⟨_,d,hd,hf⟩ := claimInstantWithdrawRequest_success hSU h
  have wd : WiringFrame s d := by
    rcases hd with ⟨_,_,basis,hd⟩ | ⟨_,rfl⟩
    · exact defaultInstantClaimPost_wiring hd
    · exact ⟨rfl,rfl,fun _ => rfl⟩
  have bd : ubal d (s.readAddrSlot 204) =
      xferMap (ubal s (s.readAddrSlot 204)) s.thisAddress user (instantRecoveryPayout s user) := by
    funext a
    rcases hd with ⟨h225,hflag,basis,hd⟩ | ⟨hflag,rfl⟩
    · simpa [instantRecoveryPayout,h225,hflag] using defaultInstantClaimPost_balances hd a
    · rcases hflag with hz | hz <;> simp [instantRecoveryPayout,hz,xferMap_zero]
  refine ⟨d.readMap 210 user,?_⟩
  intro a
  simpa only [wd.1,wd.2.2 204,bd] using instantFundedPost_balances hf a


theorem cdo_claimWithdrawRequest_success {ctx : Contracts.ExecutableCallContext}
    {strat tok : Address} {s t : ContractState} {u : Unit}
    (hI : (StepsCdo.cdoFrm strat tok (fun _ => True)).I s)
    (hSU : strat.toNat ≠ (StepsCdo.stratTok s strat 204).toNat)
    (h : Cdo.IdleCDOEpochVariant.claimWithdrawRequest ctx s = ContractResult.success u t) :
    ∃ amount q, WithdrawClaimPost ctx (s.enterHop s.thisAddress strat) q s.sender amount ∧
      t = s.exitHop q s.thisAddress strat := by
  simp only [Cdo.IdleCDOEpochVariant.claimWithdrawRequest,
    Cdo.IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  peel target s1 h1
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv h1
  peel sender s2 h2
  obtain ⟨rfl,rfl⟩ := msgSender_inv h2
  peel amount s3 h3
  obtain ⟨_,rfl⟩ := pure_success.mp h
  have h := h3
  rw [hI.strat_eq] at h
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hI.this_ne_strat).mp h
  refine ⟨_,q,claimWithdrawRequest_success ?_ hq,rfl⟩
  simpa [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
    ContractState.readAddrSlot,ContractState.storageAddr,StepsCdo.stratTok] using hSU

theorem cdo_claimInstantWithdrawRequest_success {ctx : Contracts.ExecutableCallContext}
    {strat tok : Address} {s t : ContractState} {u : Unit}
    (hI : (StepsCdo.cdoFrm strat tok (fun _ => True)).I s)
    (hSU : strat.toNat ≠ (StepsCdo.stratTok s strat 204).toNat)
    (h : Cdo.IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = ContractResult.success u t) :
    s.readSlot Cdo.IdleCDOEpochVariant.allowInstantWithdraw.slot ≠ 0 ∧
    ∃ q, InstantClaimPost (s.enterHop s.thisAddress strat) q s.sender ∧
      t = s.exitHop q s.thisAddress strat := by
  simp only [Cdo.IdleCDOEpochVariant.claimInstantWithdrawRequest,
    Cdo.IdleCDOEpochVariant._strategyClaimInstantWithdrawRequest,
    Cdo.IdleCDOEpochVariant._checkNotAllowed,bind_assoc_c,pure_bind_c] at h
  claims_run
  obtain ⟨_,rfl⟩ := pure_success.mp hs
  refine ⟨by simp_all,?_⟩
  rw [hI.strat_eq] at h
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hI.this_ne_strat).mp h
  refine ⟨q,claimInstantWithdrawRequest_success ?_ hq,rfl⟩
  simpa [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
    ContractState.readAddrSlot,ContractState.storageAddr,StepsCdo.stratTok] using hSU
theorem claimViewRet_wiring (x : Address) (s t : ContractState)
    (hI : (StepsStrategy.stratFrm x).I s) :
    (StepsStrategy.stratFrm x).R s (viewRet s t) ∧ (StepsStrategy.stratFrm x).I (viewRet s t) :=
  StepsStrategy.stratFrm_of (fun _ _ => rfl) rfl (fun _ => rfl) hI

set_option maxHeartbeats 4000000 in
theorem claimWithdrawRequest_wiring_frame (x : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (StepsStrategy.stratFrm x) (IdleCreditVault.claimWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault.claimWithdrawRequest, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._claimFundedWithdrawRequest,IdleCreditVault._claimPostDefaultWithdrawRequest,
    IdleCreditVault._claimDefaultedWithdrawRequest,IdleCreditVault._claimLossAdjustedWithdrawRequest,
    IdleCreditVault._claimDefaultedInstantWithdrawRequest,IdleCreditVault._clearWithdrawClaimForEpoch,
    IdleCreditVault._withdrawClaimAmountsForEpoch,IdleCreditVault._transferDefaultRecovery,
    IdleCreditVault._transferFundedClaim,IdleCreditVault._settleApr0, IdleCreditVault.structMember,
    IdleCreditVault.setStructMember, IdleCreditVault._cdoEpochEndDate,IdleCreditVault._burn,IdleCreditVault._safeTransfer,
    IdleCreditVault._erc20BalanceOf,IdleCreditVault._beforeTokenTransfer,
    IdleCreditVault._afterTokenTransfer]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | (apply StepsStrategy.hop_mapOnly (StepsStrategy.erc20_transfer_mapOnly _ _); apply StepsStrategy.utok_ne; assumption)
    | strat_hop
    | exact StepsStrategy.stratFrm_writeSlot _ _ _
    | exact StepsStrategy.stratFrm_writeMapUint _ _ _ _
    | exact StepsStrategy.stratFrm_writeMap2 _ _ _ _ _
    | exact StepsStrategy.stratFrm_mapState _ _ _ _
    | exact StepsStrategy.stratFrm_withEvent _
    | exact StepsStrategy.stratFrm_withCallsRd _
    | exact StepsStrategy.stratFrm_writeMapChain _
    | exact claimViewRet_wiring _

set_option maxHeartbeats 4000000 in
theorem claimInstantWithdrawRequest_wiring_frame (x : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (StepsStrategy.stratFrm x) (IdleCreditVault.claimInstantWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault.claimInstantWithdrawRequest, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._claimFundedWithdrawRequest,IdleCreditVault._claimPostDefaultWithdrawRequest,
    IdleCreditVault._claimDefaultedWithdrawRequest,IdleCreditVault._claimLossAdjustedWithdrawRequest,
    IdleCreditVault._claimDefaultedInstantWithdrawRequest,IdleCreditVault._clearWithdrawClaimForEpoch,
    IdleCreditVault._withdrawClaimAmountsForEpoch,IdleCreditVault._transferDefaultRecovery,
    IdleCreditVault._transferFundedClaim,IdleCreditVault._settleApr0, IdleCreditVault.structMember,
    IdleCreditVault.setStructMember, IdleCreditVault._cdoEpochEndDate,IdleCreditVault._burn,IdleCreditVault._safeTransfer,
    IdleCreditVault._erc20BalanceOf,IdleCreditVault._beforeTokenTransfer,
    IdleCreditVault._afterTokenTransfer]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | (apply StepsStrategy.hop_mapOnly (StepsStrategy.erc20_transfer_mapOnly _ _); apply StepsStrategy.utok_ne; assumption)
    | strat_hop
    | exact StepsStrategy.stratFrm_writeSlot _ _ _
    | exact StepsStrategy.stratFrm_writeMapUint _ _ _ _
    | exact StepsStrategy.stratFrm_writeMap2 _ _ _ _ _
    | exact StepsStrategy.stratFrm_mapState _ _ _ _
    | exact StepsStrategy.stratFrm_withEvent _
    | exact StepsStrategy.stratFrm_withCallsRd _
    | exact StepsStrategy.stratFrm_writeMapChain _
    | exact claimViewRet_wiring _

theorem cdo_claimWithdrawRequest_frame (strat tok : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (StepsCdo.cdoFrm strat tok (fun _ => True))
      (Cdo.IdleCDOEpochVariant.claimWithdrawRequest ctx) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant.claimWithdrawRequest,
    Cdo.IdleCDOEpochVariant._strategyClaimWithdrawRequest,Cdo.IdleCDOEpochVariant._checkNotAllowed]
  repeat' hoare_step
  obtain ⟨s,hI,he⟩ := (by assumption : ∃ s,
    (StepsCdo.cdoFrm strat tok (fun _ => True)).I s ∧ _ = s.readAddrSlot StepsCdo.strategySlot)
  rw [he,hI.strat_eq]
  exact StepsCdo.cdo_hop_strategy (fun x => claimWithdrawRequest_wiring_frame x ctx _)

theorem cdo_claimInstantWithdrawRequest_frame (strat tok : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (StepsCdo.cdoFrm strat tok (fun _ => True))
      (Cdo.IdleCDOEpochVariant.claimInstantWithdrawRequest ctx) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant.claimInstantWithdrawRequest,
    Cdo.IdleCDOEpochVariant._strategyClaimInstantWithdrawRequest,Cdo.IdleCDOEpochVariant._checkNotAllowed]
  repeat' hoare_step
  obtain ⟨s,hI,he⟩ := (by assumption : ∃ s,
    (StepsCdo.cdoFrm strat tok (fun _ => True)).I s ∧ _ = s.readAddrSlot StepsCdo.strategySlot)
  rw [he,hI.strat_eq]
  exact StepsCdo.cdo_hop_strategy (fun x => claimInstantWithdrawRequest_wiring_frame x ctx _)

theorem cdo_claimInstantWithdrawRequest_receipt {ctx : Contracts.ExecutableCallContext}
    {strat tok : Address} {s t : ContractState} {u : Unit}
    (hI : (StepsCdo.cdoFrm strat tok (fun _ => True)).I s)
    (hSU : strat.toNat ≠ (StepsCdo.stratTok s strat 204).toNat)
    (h : Cdo.IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = ContractResult.success u t) :
    t.storageWords (.scoped strat.toNat
      (.map IdleCreditVault.instantWithdrawsRequests.slot s.sender)) = 0 := by
  obtain ⟨_,q,hq,rfl⟩ := cdo_claimInstantWithdrawRequest_success hI hSU h
  rw [exitHop_scoped_callee s q s.thisAddress strat
    (fun he => hI.this_ne_strat (Core.Address.toNat_injective _ _ he)) _ rfl]
  obtain ⟨_,d,_,hf⟩ := hq
  rw [instantFundedPost_local hf _ (Or.inr rfl)]
  simp [instantFundedWords,IdleCreditVault.instantWithdrawsRequests]


theorem postDefaultClaimPost_local {user : Address} {amount : Uint256} {s t : ContractState}
    (hf : PostDefaultClaimPost s t user amount)
    (k : StorageKey) (hplain : IsPlain k) :
    t.storageWords k = if amount = 0 then s.storageWords k
      else if k = .slot 222 then s.readSlot 222 - amount else postDefaultBurnWords s user k := by
  obtain ⟨_, hp⟩ := hf
  rcases hp with ⟨hz, rfl⟩ | ⟨hn, m, hm, ha, hs, hp⟩
  · simp [hz]
  · rcases hp.1 with ⟨hz, _⟩ | ⟨_, ht⟩
    · exact absurd hz hn
    · have he : t.storageWords k =
          if k = .slot 222 then m.readSlot 222 - amount else m.storageWords k := by
        rcases hplain with hk | hk
        · rw [hk, ht.hslot]
          simp [ContractState.writeSlot, ← hk]
        · rw [ht.hplain k hk]
          simp [ContractState.writeSlot]
      rw [he]
      simp [hn, ContractState.readSlot, ContractState.storage, hm, postDefaultBurnWords]

def withdrawRecoveryPayout (s : ContractState) (user : Address) : Uint256 :=
  if s.readSlot 225 = 0 then 0
  else if s.readMap 227 user = 0 then defaultedAmount s user else s.readMap 227 user

/-- Successful nonzero post-default payments retain their pre-state guards. -/
theorem postDefaultClaimPost_bounds {s t : ContractState} {user : Address} {amount : Uint256}
    (hp : PostDefaultClaimPost s t user amount) (hn : amount ≠ 0) :
    amount ≤ s.readSlot IdleCreditVault.defaultRecoveryReserve.slot ∧
    user ≠ zeroAddress ∧ amount ≤ ubal s (s.readAddrSlot 204) s.thisAddress := by
  obtain ⟨_,hc⟩ := hp
  rcases hc with ⟨hz,_⟩ | ⟨_,m,hm,ha,hs,hpay⟩
  · exact False.elim (hn hz)
  · simpa [ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,
      ContractState.storageAddr,ubal,hm,postDefaultBurnWords,ha,IdleCreditVault.defaultRecoveryReserve] using hpay.2 hn

theorem defaultedClaimPost_bounds {s t : ContractState} {user : Address} {amount : Uint256}
    (hp : DefaultedClaimPost s t user amount) (hn : amount ≠ 0) :
    amount ≤ s.readSlot IdleCreditVault.defaultRecoveryReserve.slot ∧
    user ≠ zeroAddress ∧ amount ≤ ubal s (s.readAddrSlot 204) s.thisAddress := by
  obtain ⟨_,m,hm,ha,hs,hpay⟩ := hp
  simpa [ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,
    ContractState.storageAddr,ubal,hm,defaultedBurnWords,clearedWords,ha,IdleCreditVault.defaultRecoveryReserve] using hpay.2 hn

theorem claimWithdrawRequest_recoveryBounds {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t)
    (hn : withdrawRecoveryPayout s user ≠ 0) :
    withdrawRecoveryPayout s user ≤ s.readSlot IdleCreditVault.defaultRecoveryReserve.slot ∧
    user ≠ zeroAddress ∧ withdrawRecoveryPayout s user ≤ ubal s (s.readAddrSlot 204) s.thisAddress := by
  obtain ⟨_,hp⟩ := claimWithdrawRequest_success hSU h
  rcases hp with ⟨hfinalized,hAmount,hp⟩ | ⟨d,l,aD,aL,aF,hd,hl,hf,_⟩
  · have hreq : s.readMap 227 user ≠ 0 := by rw [← hp.1]; exact hAmount
    have ep : withdrawRecoveryPayout s user = amount := by
      simp [withdrawRecoveryPayout,hfinalized,hreq,← hp.1,hAmount]
    simpa only [ep] using postDefaultClaimPost_bounds hp hAmount
  · rcases hd with ⟨hz,rfl,_⟩ | ⟨hfinalized,hreq,hd⟩
    · simp [withdrawRecoveryPayout,hz] at hn
    · have ep : withdrawRecoveryPayout s user = aD := by
        simp [withdrawRecoveryPayout,hfinalized,hreq,hd.1]
      have hAmount : aD ≠ 0 := by rw [← ep]; exact hn
      simpa only [ep] using defaultedClaimPost_bounds hd hAmount

theorem claimWithdrawRequest_reserve_value {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = ContractResult.success amount t) :
    t.readSlot IdleCreditVault.defaultRecoveryReserve.slot =
      s.readSlot IdleCreditVault.defaultRecoveryReserve.slot - withdrawRecoveryPayout s user := by
  obtain ⟨_,hp⟩ := claimWithdrawRequest_success hSU h
  change t.readSlot 222 = s.readSlot 222 - withdrawRecoveryPayout s user
  rcases hp with ⟨hfinalized,hn,hp⟩ | ⟨d,l,aD,aL,aF,hd,hl,hf,_⟩
  · have hreq : s.readMap 227 user ≠ 0 := by rw [← hp.1]; exact hn
    have he := postDefaultClaimPost_local hp (.slot 222) (Or.inl rfl)
    have ep : withdrawRecoveryPayout s user = amount := by
      simp [withdrawRecoveryPayout,hfinalized,hreq,← hp.1,hn]
    rw [ep]
    simpa [hn,ContractState.readSlot,ContractState.storage] using he
  · have htail : t.readSlot 222 = d.readSlot 222 := by
      change t.storageWords (.slot 222) = d.storageWords (.slot 222)
      exact (fundedPost_frame hf _ (Or.inl rfl) (by simp [FundedKey])).trans
        (lossAdjustedClaimPost_frame hl _ (Or.inl rfl) (by simp [LossAdjustedKey]))
    rw [htail]
    rcases hd with ⟨hz,rfl,_⟩ | ⟨hn,hreq,hd⟩
    · simp [withdrawRecoveryPayout,hz,Core.Uint256.sub_zero]
    · have he := defaultedClaimPost_local hd (.slot 222) (Or.inl rfl)
      have ep : withdrawRecoveryPayout s user = aD := by
        simp [withdrawRecoveryPayout,hn,hreq,hd.1]
      rw [ep]
      simpa [ContractState.readSlot,ContractState.storage] using he

/-- Recovery payout is bounded by both the isolated reserve and actual token
balance; only nonzero payments require a nonzero recipient. -/
theorem claimWithdrawRequest_reserve {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
    t.readSlot IdleCreditVault.defaultRecoveryReserve.slot =
      s.readSlot IdleCreditVault.defaultRecoveryReserve.slot - withdrawRecoveryPayout s user ∧
    withdrawRecoveryPayout s user ≤ s.readSlot IdleCreditVault.defaultRecoveryReserve.slot ∧
    withdrawRecoveryPayout s user ≤ ubal s (s.readAddrSlot 204) s.thisAddress ∧
    (withdrawRecoveryPayout s user ≠ 0 → user ≠ zeroAddress) := by
  refine ⟨claimWithdrawRequest_reserve_value hSU h,?_⟩
  by_cases hz : withdrawRecoveryPayout s user = 0
  · simp [hz,Core.Uint256.le_def]
  · have hb := claimWithdrawRequest_recoveryBounds hSU h hz
    exact ⟨hb.1,hb.2.2,fun _ => hb.2.1⟩

theorem claimWithdrawRequest_finalized {ctx : Contracts.ExecutableCallContext}
    {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = ContractResult.success amount t) :
    t.readSlot IdleCreditVault.defaultRecoveryFinalized.slot =
      s.readSlot IdleCreditVault.defaultRecoveryFinalized.slot ∧
    t.readSlot IdleCreditVault.defaultInstantWithdrawsFinalized.slot =
      s.readSlot IdleCreditVault.defaultInstantWithdrawsFinalized.slot := by
  constructor
  all_goals apply claimWithdrawRequest_frame hSU h _ (Or.inl rfl)
  all_goals simp [FundedKey,PostDefaultKey,DefaultedKey,LossAdjustedKey,
    IdleCreditVault.defaultRecoveryFinalized,IdleCreditVault.defaultInstantWithdrawsFinalized]


def cdoContractValueAt (s : ContractState) (C : Address) : Uint256 :=
  match Cdo.IdleCDOEpochVariant.getContractValue
      (Links.paretoTokenCtx s.thisAddress (s.readAddrSlot 204))
      (s.enterHop s.thisAddress C) with
  | .success v _ => v
  | .revert _ _ => 0

private def resultVal {α : Type} : ContractResult α → Option α
  | .success v _ => some v
  | .revert _ _ => none

private theorem bind_resultVal_congr {α β : Type} {m1 m2 : Contract α} {f1 f2 : α → Contract β}
    {s1 s2 : ContractState}
    (hm : resultVal (m1 s1) = resultVal (m2 s2))
    (hf : ∀ a p1 p2, m1 s1 = .success a p1 → m2 s2 = .success a p2 →
      resultVal (f1 a p1) = resultVal (f2 a p2)) :
    resultVal ((m1 >>= f1) s1) = resultVal ((m2 >>= f2) s2) := by
  change resultVal (Verity.bind m1 f1 s1) = resultVal (Verity.bind m2 f2 s2)
  unfold Verity.bind
  cases h1 : m1 s1 <;> cases h2 : m2 s2 <;> simp_all [resultVal]

private theorem contractAddress_bind {α : Type} (f : Address → Contract α) (s : ContractState) :
    (contractAddress >>= f) s = f s.thisAddress s := by
  simp [Bind.bind, Verity.bind, contractAddress]

private theorem getStorageAddr_bind {α : Type} (sl : StorageSlot Address)
    (f : Address → Contract α) (s : ContractState) :
    (getStorageAddr sl >>= f) s = f (s.readAddrSlot sl.slot) s := by
  simp [Bind.bind, Verity.bind, getStorageAddr, ContractState.readAddrSlot]

private theorem getStorage_bind {α : Type} (sl : StorageSlot Uint256)
    (f : Uint256 → Contract α) (s : ContractState) :
    (getStorage sl >>= f) s = f (s.readSlot sl.slot) s := by
  simp [Bind.bind, Verity.bind, getStorage, ContractState.readSlot]

private theorem staticBalanceOf_paretoTokenCtx_congr
    {inst : Contracts.ExternalResult Uint256}
    (strat tok target account : Address) {s1 s2 : ContractState} {sid : Nat}
    (hw : s1.storageWords = s2.storageWords) (hthis : s1.thisAddress = s2.thisAddress) :
    resultVal (@Contracts.externalStaticCallContractWordsTo Uint256 inst
        "IERC20Upgradeable.balanceOf" target
        [Contracts.ExternalArg.toWords account].flatten
        (Links.paretoTokenCtx strat tok).adversary 1 sid s1) =
    resultVal (@Contracts.externalStaticCallContractWordsTo Uint256 inst
        "IERC20Upgradeable.balanceOf" target
        [Contracts.ExternalArg.toWords account].flatten
        (Links.paretoTokenCtx strat tok).adversary 1 sid s2) := by
  let site := Contracts.linkedCallSite "IERC20Upgradeable.balanceOf"
    [Contracts.ExternalArg.toWords account].flatten 1 .staticcall target.toNat 0 [] sid
  have he : [Contracts.ExternalArg.toWords account].flatten = [Core.Uint256.ofNat account.toNat] := rfl
  have hres : (Links.paretoTokenCtx strat tok).adversary.result site s1 =
      (Links.paretoTokenCtx strat tok).adversary.result site s2 := by
    simp only [site, Links.paretoTokenCtx, Contracts.ExecutableCallContext.withLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
      Contracts.linkedCallSite, StepsLinks.addr_ofNat_toNat]
    by_cases htok : target = tok
    · subst htok
      simp only [Links.tokenLinks, ↓reduceIte, he]
      unfold Contract.hopCallView
      simp only [hthis]
      split_ifs <;>
        simp [Links.addrArgLink, Contracts.viewLinkWord, Tokens.ERC20.balanceOf,
          getMapping, ContractState.readMap, ContractState.storageMap, hw, hthis,
          ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
          StorageKey.isPlainNonSlot, Verity.bind, Verity.pure, Bind.bind, Pure.pure]
    · by_cases hstrat : target = strat
      · subst hstrat
        simp only [Links.tokenLinks, htok, ↓reduceIte, he]
        unfold Contract.hopCallView
        simp only [hthis]
        split_ifs <;>
          simp [Links.addrArgLink, Contracts.viewLinkWord, Strategy.IdleCreditVault.balanceOf,
            getMapping, ContractState.readMap, ContractState.storageMap, hw, hthis,
            ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
            StorageKey.isPlainNonSlot, Verity.bind, Verity.pure, Bind.bind, Pure.pure]
      · simp only [Links.tokenLinks, htok, hstrat, ↓reduceIte]
        rfl
  change (Links.paretoTokenCtx strat tok).adversary.result
      (Contracts.linkedCallSite "IERC20Upgradeable.balanceOf"
        [Contracts.ExternalArg.toWords account].flatten 1 .staticcall target.toNat 0 [] sid) s1 =
      (Links.paretoTokenCtx strat tok).adversary.result
      (Contracts.linkedCallSite "IERC20Upgradeable.balanceOf"
        [Contracts.ExternalArg.toWords account].flatten 1 .staticcall target.toNat 0 [] sid) s2 at hres
  simp only [Contracts.externalStaticCallContractWordsTo, Contract.run,
    Contracts.commonExternalCall_apply, hres]
  cases (Links.paretoTokenCtx strat tok).adversary.result
      (Contracts.linkedCallSite "IERC20Upgradeable.balanceOf"
        [Contracts.ExternalArg.toWords account].flatten 1 .staticcall target.toNat 0 [] sid) s2 <;>
    dsimp only
  all_goals first | rfl | (split_ifs <;> rfl) | (split <;> split <;> simp_all [resultVal])

set_option maxHeartbeats 2000000 in
private theorem getContractValue_paretoTokenCtx_congr (strat tok : Address)
    {e1 e2 : ContractState} (hw : e1.storageWords = e2.storageWords)
    (hthis : e1.thisAddress = e2.thisAddress) :
    resultVal (Cdo.IdleCDOEpochVariant.getContractValue (Links.paretoTokenCtx strat tok) e1) =
    resultVal (Cdo.IdleCDOEpochVariant.getContractValue (Links.paretoTokenCtx strat tok) e2) := by
  simp only [Cdo.IdleCDOEpochVariant.getContractValue,
    Cdo.IdleCDOEpochVariant._erc20BalanceOf, Cdo.IdleCDOCreditVault._erc20BalanceOf,
    Cdo.GuardedLaunchUpgradable._erc20BalanceOf, bind_assoc_c, pure_bind_c]
  simp only [contractAddress_bind, getStorageAddr_bind,
    ContractState.readAddrSlot, ContractState.storageAddr, hw, hthis]
  refine bind_resultVal_congr (staticBalanceOf_paretoTokenCtx_congr strat tok _ _ hw hthis) ?_
  intro sb p1 p2 hp1 hp2
  have hf1 := staticCall_frame _ _ _ _ _ _ _ _ _ hp1
  have hf2 := staticCall_frame _ _ _ _ _ _ _ _ _ hp2
  have hw12 : p1.storageWords = p2.storageWords :=
    (frame_storageWords hf1).trans (hw.trans (frame_storageWords hf2).symm)
  have hthis12 : p1.thisAddress = p2.thisAddress := by
    obtain ⟨c1, r1, rfl⟩ := hf1
    obtain ⟨c2, r2, rfl⟩ := hf2
    exact hthis
  simp only [getStorageAddr_bind, ContractState.readAddrSlot,
    ContractState.storageAddr, hw12, hthis12]
  refine bind_resultVal_congr (staticBalanceOf_paretoTokenCtx_congr strat tok _ _ hw12 hthis12) ?_
  intro tb q1 q2 hq1 hq2
  have hf3 := staticCall_frame _ _ _ _ _ _ _ _ _ hq1
  have hf4 := staticCall_frame _ _ _ _ _ _ _ _ _ hq2
  have hw34 : q1.storageWords = q2.storageWords :=
    (frame_storageWords hf3).trans (hw12.trans (frame_storageWords hf4).symm)
  simp only [getStorage_bind, ContractState.readSlot, ContractState.storage, hw34,
    Cdo.IdleCDOEpochVariant.unclaimedFees, Cdo.IdleCDOCreditVault.unclaimedFees]
  simp only [Bind.bind, Verity.bind, Stdlib.Math.addPanic, Stdlib.Math.subPanic,
    Stdlib.Math.requireSomeUint, Verity.require]
  cases Stdlib.Math.safeAdd sb tb <;>
    simp [resultVal, Verity.pure, Pure.pure, Verity.require, Verity.bind, Bind.bind]
  rename_i gross
  cases Stdlib.Math.safeSub gross (q2.storageWords (.slot 225)) <;>
    simp [resultVal, Verity.pure, Pure.pure, Verity.require, Verity.bind, Bind.bind]

theorem cdoContractValueAt_congr {s1 s2 : ContractState}
    (hw : s1.storageWords = s2.storageWords) (hthis : s1.thisAddress = s2.thisAddress)
    (C : Address) :
    cdoContractValueAt s1 C = cdoContractValueAt s2 C := by
  have htok : s1.readAddrSlot 204 = s2.readAddrSlot 204 := by
    simp [ContractState.readAddrSlot, ContractState.storageAddr, hw]
  have hew : (s1.enterHop s1.thisAddress C).storageWords =
      (s2.enterHop s2.thisAddress C).storageWords := by
    simp [ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, hw, hthis]
  have hcongr := getContractValue_paretoTokenCtx_congr s2.thisAddress (s2.readAddrSlot 204)
    hew (by rfl)
  unfold cdoContractValueAt
  rw [hthis, htok]
  cases ha : Cdo.IdleCDOEpochVariant.getContractValue
      (Links.paretoTokenCtx s2.thisAddress (s2.readAddrSlot 204))
      (s1.enterHop s2.thisAddress C) <;>
  cases hb : Cdo.IdleCDOEpochVariant.getContractValue
      (Links.paretoTokenCtx s2.thisAddress (s2.readAddrSlot 204))
      (s2.enterHop s2.thisAddress C) <;>
  simp_all [resultVal]

@[simp] theorem cdoContractValueAt_journal (s : ContractState) (C : Address) c r :
    cdoContractValueAt (withCallsRd s c r) C = cdoContractValueAt s C :=
  cdoContractValueAt_congr (withCallsRd_storageWords s c r) (withCallsRd_thisAddress s c r) C

theorem _cdoGetContractValue_refined_success {ctx : Contracts.ExecutableCallContext}
    {C S U : Address} {s t : ContractState} {v : Uint256}
    (hl : RefinesPareto ctx C S U) (hne : s.thisAddress ≠ C)
    (hS : s.thisAddress = S) (hU : s.readAddrSlot 204 = U)
    (h : IdleCreditVault._cdoGetContractValue ctx C s = ContractResult.success v t) :
    v = cdoContractValueAt s C ∧ Frame s t := by
  unfold IdleCreditVault._cdoGetContractValue at h
  peel w u hw
  obtain ⟨hr, ht⟩ := pure_success.mp h
  have hlink := Links.paretoLinks_getContractValue C S U
  let site := Contracts.linkedCallSite "IIdleCDOEpochVariant.getContractValue" [].flatten 1 .staticcall C.toNat 0 [] 7
  have hs := (hl site s (by simp [site, Contracts.linkedCallSite, StepsLinks.addr_ofNat_toNat, hlink])).1
  have hsimp : ctx.adversary.result site s =
      (match Cdo.IdleCDOEpochVariant.getContractValue (Links.paretoTokenCtx S U)
        (s.enterHop s.thisAddress C) with
       | .success v _ => .success [v.val]
       | .revert _ _ => .revert []) := by
    rw [hs]
    simp only [site, Links.paretoCtx, Contracts.ExecutableCallContext.withLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
      Contracts.linkedCallSite, StepsLinks.addr_ofNat_toNat, hlink]
    rw [Contract.hopCallView_of_ne _ _ _ hne]
    simp only [Contracts.viewLinkWord, Verity.bind]
    cases hb : Cdo.IdleCDOEpochVariant.getContractValue (Links.paretoTokenCtx S U)
      (s.enterHop s.thisAddress C) <;> simp [Verity.pure]
  cases hb : Cdo.IdleCDOEpochVariant.getContractValue (Links.paretoTokenCtx S U)
      (s.enterHop s.thisAddress C) with
  | success val post =>
    simp only [hb] at hsimp
    have hval := staticCall_value _ _ _ _ _ _ _ _ _ _ hsimp hw
    have hval' : w = val := by
      change w = Core.Uint256.ofNat val.val at hval
      rw [hval]
      apply Core.Uint256.ext
      exact Nat.mod_eq_of_lt val.isLt
    refine ⟨?_, ?_⟩
    · unfold cdoContractValueAt
      rw [hS] at hb
      rw [hS, hU, hb, ← hr, hval']
    · rw [← ht]
      exact staticCall_frame _ _ _ _ _ _ _ _ _ hw
  | «revert» msg post =>
    simp only [hb] at hsimp
    unfold Contracts.externalStaticCallContractWordsTo at hw
    simp only [Contract.run, Contracts.commonExternalCall_apply] at hw
    rw [hsimp] at hw
    cases hw

theorem apr0Tvl_congr {s1 s2 : ContractState}
    (hw : s1.storageWords = s2.storageWords) (hthis : s1.thisAddress = s2.thisAddress)
    (cdo strat tok : Address) :
    apr0Tvl s1 cdo strat tok = apr0Tvl s2 cdo strat tok := by
  simp only [apr0Tvl, contractValue, ContractState.enterHop, ContractState.switchSlotWorld,
    ContractState.withStorageWords, ContractState.readSlot, ContractState.storage, hw, hthis]

def finalRecoveryReserve (s : ContractState) (recovered : Uint256) : Uint256 :=
  (recovered + prefundedInstantReserve s) + s.readSlot 222

def finalRecoveryPrice (s : ContractState) (C : Address) (recovered : Uint256) : Uint256 :=
  finalRecoveryReserve s recovered * IdleCreditVault.RECOVERY_FULL /
    ((cdoContractValueAt s C + activeInterestBasis s C) + pendingClaimBasis s)

def finalActiveNAV (s : ContractState) (C : Address) (recovered : Uint256) : Uint256 :=
  (cdoContractValueAt s C + activeInterestBasis s C) * finalRecoveryPrice s C recovered /
    IdleCreditVault.RECOVERY_FULL

def finalBBNAV (s : ContractState) (C : Address) (recovered : Uint256) : Uint256 :=
  bbRecoveryBasis s C (cdoContractValueAt s C) (activeInterestBasis s C) *
    finalRecoveryPrice s C recovered / IdleCreditVault.RECOVERY_FULL

theorem finalRecoveryReserve_eq (s : ContractState) (recovered : Uint256) :
    finalRecoveryReserve s recovered = (recovered + prefundedInstantReserve s) + s.readSlot 222 := rfl

theorem finalRecoveryPrice_eq (s : ContractState) (C : Address) (recovered : Uint256) :
    finalRecoveryPrice s C recovered = finalRecoveryReserve s recovered * IdleCreditVault.RECOVERY_FULL /
      ((cdoContractValueAt s C + activeInterestBasis s C) + pendingClaimBasis s) := rfl

theorem finalActiveNAV_eq (s : ContractState) (C : Address) (recovered : Uint256) :
    finalActiveNAV s C recovered = (cdoContractValueAt s C + activeInterestBasis s C) *
      finalRecoveryPrice s C recovered / IdleCreditVault.RECOVERY_FULL := rfl

theorem finalBBNAV_eq (s : ContractState) (C : Address) (recovered : Uint256) :
    finalBBNAV s C recovered = bbRecoveryBasis s C (cdoContractValueAt s C) (activeInterestBasis s C) *
      finalRecoveryPrice s C recovered / IdleCreditVault.RECOVERY_FULL := rfl

def finalRecoveryWords (s : ContractState) (C : Address) (recovered : Uint256)
    (k : StorageKey) : Uint256 :=
  if k = .slot 225 then 1
  else if k = .slot 222 then finalRecoveryReserve s recovered
  else if k = .slot 223 then finalRecoveryPrice s C recovered
  else if k = .slot 224 then s.readSlot 216
  else if k = .slot 1225001 then if s.readSlot 212 ≠ 0 then 1 else 0
  else if k = .slot 103 then
    if s.readMap 101 C > finalActiveNAV s C recovered then
      s.readSlot 103 - (s.readMap 101 C - finalActiveNAV s C recovered)
    else if finalActiveNAV s C recovered > s.readMap 101 C then
      s.readSlot 103 + (finalActiveNAV s C recovered - s.readMap 101 C)
    else s.readSlot 103
  else if k = .map 101 C then
    if s.readMap 101 C > finalActiveNAV s C recovered then
      s.readMap 101 C - (s.readMap 101 C - finalActiveNAV s C recovered)
    else if finalActiveNAV s C recovered > s.readMap 101 C then
      s.readMap 101 C + (finalActiveNAV s C recovered - s.readMap 101 C)
    else s.readMap 101 C
  else s.storageWords k

def RecoveryCollection (s t : ContractState) (source : Address) (amount : Uint256) : Prop :=
  (amount = 0 ∧ t = s) ∨
  (amount ≠ 0 ∧ TokenHop s t (s.readAddrSlot 204)
    (xferMap (ubal s (s.readAddrSlot 204)) source s.thisAddress amount)
    (fun a b => if a = source ∧ b = s.thisAddress ∧
      uallow s (s.readAddrSlot 204) source s.thisAddress ≠ Tokens.ERC20.MAX_UINT256
      then EVM.Uint256.sub (uallow s (s.readAddrSlot 204) source s.thisAddress) amount
      else uallow s (s.readAddrSlot 204) a b))

def recoverySnapshot (s : ContractState) : ContractState :=
  { s with storageWords := recoveryInitializedWords s }

theorem apr0Tvl_recoverySnapshot (s : ContractState) (cdo strat tok : Address)
    (hne : s.thisAddress ≠ cdo) (hSU : s.thisAddress ≠ tok) (hct : cdo ≠ tok)
    (hS : s.thisAddress = strat) :
    apr0Tvl (recoverySnapshot s) cdo strat tok = apr0Tvl s cdo strat tok := by
  subst hS
  simp [apr0Tvl, contractValue, ContractState.readSlot, ContractState.storage,
    ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
    StorageKey.isPlainNonSlot, natne hne, natne hSU.symm, natne hct.symm,
    recoverySnapshot, recoveryInitializedWords]

def RecoveryFinalPostWorld (s t : ContractState) (source : Address) (recovered nav : Uint256) : Prop :=
  s.sender = s.readAddrSlot 205 ∧
  ∃ i m : ContractState, (∀ k, i.storageWords k = recoveryInitializedWords s k) ∧
    i.thisAddress = s.thisAddress ∧ i.sender = s.sender ∧
    nav = finalBBNAV i (s.readAddrSlot 205) recovered ∧
    (∀ k, m.storageWords k = finalRecoveryWords i (s.readAddrSlot 205) recovered k) ∧
    m.thisAddress = s.thisAddress ∧ m.sender = s.sender ∧ RecoveryCollection m t source recovered

/-- Solidity L666/L667/L681 guards, expressed using the original world and
its deterministic lazy-initialization snapshot. -/
def RecoveryFinalGuards (s : ContractState) (source : Address) (recovered : Uint256) : Prop :=
  s.readSlot IdleCreditVault.defaultRecoveryFinalized.slot = 0 ∧
  cdoWord s (s.readAddrSlot 205) Cdo.IdleCDOEpochVariant.defaulted.slot ≠ 0 ∧
  (recovered ≠ 0 → source ≠ zeroAddress) ∧
  ((cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205) +
    activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) +
    pendingClaimBasis (recoverySnapshot s)) ≠ 0

def RecoveryFinalPost (s t : ContractState) (source : Address) (recovered nav : Uint256) : Prop :=
  RecoveryFinalPostWorld s t source recovered nav ∧ RecoveryFinalGuards s source recovered

theorem recoveryInitialized_wiring {s t : ContractState}
    (h : (∀ k, t.storageWords k = recoveryInitializedWords s k) ∧
      t.thisAddress = s.thisAddress ∧ t.sender = s.sender) : WiringFrame s t := by
  refine ⟨h.2.1,h.2.2,?_⟩
  intro n
  simp [ContractState.readAddrSlot,ContractState.storageAddr,h.1,recoveryInitializedWords]

@[simp] theorem activeInterestBasis_journal (s : ContractState) (C : Address) c r :
    activeInterestBasis (withCallsRd s c r) C = activeInterestBasis s C := rfl
@[simp] theorem bbRecoveryBasis_journal (s : ContractState) (C : Address) balance interest c r :
    bbRecoveryBasis (withCallsRd s c r) C balance interest = bbRecoveryBasis s C balance interest := rfl
@[simp] theorem pendingClaimBasis_journal (s : ContractState) c r :
    pendingClaimBasis (withCallsRd s c r) = pendingClaimBasis s := rfl
@[simp] theorem prefundedInstantReserve_journal (s : ContractState) c r :
    prefundedInstantReserve (withCallsRd s c r) = prefundedInstantReserve s := rfl
@[simp] theorem claimJournal_readMap (s : ContractState) c r n user :
    (withCallsRd s c r).readMap n user = s.readMap n user := rfl

theorem strategyMint_wiring {user : Address} {amount : Uint256}
    {s t : ContractState} {u : Unit}
    (h : IdleCreditVault._mint user amount s = ContractResult.success u t) : WiringFrame s t := by
  obtain ⟨_,ha,hs,hw⟩ := strategyMint_success h
  refine ⟨ha,hs,?_⟩
  intro n
  simp [ContractState.readAddrSlot,ContractState.storageAddr,hw]

set_option hygiene false in
macro "recovery_run" : tactic => `(tactic| repeat' (first
  | with_reducible (exact absurd h revertCustomError_not_success)
  | with_reducible (exact absurd hs revertCustomError_not_success)
  | claims_prim hs
  | (rw [bindM_success] at h; obtain ⟨_,_,hs,h⟩ := h; try claims_prim hs)
  | (have hx := contractIte_success h; clear h; obtain ⟨hc,h⟩ | ⟨hc,h⟩ := hx)
  | (obtain ⟨rfl,rfl⟩ := pure_success.mp h)))

theorem recoveryWriteSlot_this (s : ContractState) (n : Nat) (v : Uint256) :
    (s.writeSlot n v).thisAddress = s.thisAddress := rfl

theorem recoveryFinalPostWorld_zero {s t i : ContractState} {source : Address} {recovered nav : Uint256}
    (hcaller : s.sender = s.readAddrSlot 205)
    (hi : (∀ k, i.storageWords k = recoveryInitializedWords s k) ∧
      i.thisAddress = s.thisAddress ∧ i.sender = s.sender)
    (hzero : recovered = 0)
    (hnav : nav = finalBBNAV i (s.readAddrSlot 205) recovered)
    (hw : ∀ k, t.storageWords k = finalRecoveryWords i (s.readAddrSlot 205) recovered k)
    (ha : t.thisAddress = s.thisAddress) (hs : t.sender = s.sender) :
    RecoveryFinalPostWorld s t source recovered nav :=
  ⟨hcaller,i,t,hi.1,hi.2.1,hi.2.2,hnav,hw,ha,hs,Or.inl ⟨hzero,rfl⟩⟩

macro "recovery_clear_context" : tactic => `(tactic| run_tac
  Lean.Elab.Tactic.withMainContext do
    Lean.Elab.Tactic.liftMetaTactic1 fun goal => do
      let mut current := goal
      for decl in ← Lean.getLCtx do
        let mut ty := decl.type
        if ty.isAppOfArity ``Not 1 then ty := ty.appArg!
        let scalarEq := ty.isAppOfArity ``Eq 3 &&
          !((ty.getAppArgs[0]!).isAppOfArity ``Option 1) &&
          !((ty.getAppArgs[0]!).isAppOfArity ``ContractResult 1) &&
          !((ty.getAppArgs[0]!).isConstOf ``ContractState)
        let keepNamed := decl.userName == `hm || decl.userName == `hw || decl.userName == `wi
        let keep := keepNamed || scalarEq || ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``LE.le 4 ||
          ty.isAppOfArity ``GT.gt 4 || ty.isAppOfArity ``GE.ge 4 ||
          ty.isAppOfArity ``Nat.lt 2 || ty.isAppOfArity ``Nat.le 2
        if (← Lean.Meta.isProp decl.type) && !keep then
          try current ← current.clear decl.fvarId catch _ => pure ()
      return current)

set_option hygiene false in
macro "recovery_finish_shares" : tactic => `(tactic| first
  | (have ht0 := safeTransferFrom_spec (h := by assumption)
     have hunder := wb.2.2 204
     simp only [readAddrSlot_writeSlot,withCallsRd_readAddrSlot] at hunder
     have hthis := wb.1
     change _ = j.thisAddress at hthis
     have ht := ht0 (by simpa only [IdleCreditVault.underlyingToken, hunder, hthis, wi.1, wi.2.2 204] using hSU)
     have he : ∃ m : ContractState, m = _ ∧ TokenHop m _ _ _ _ := ⟨_,rfl,ht.2.2.2.2⟩
     obtain ⟨m,hm,hpaid⟩ := he
     refine ⟨hcaller,j,m,hinit.1,hinit.2.1,hinit.2.2,?_,?_,?_,?_,?_⟩
     on_goal 5 =>
       refine Or.inr ⟨by first
         | (have hrec : (recovered != 0) = true := (by assumption); exact bne_iff_ne.mp hrec)
         | (have hrec : ¬ recovered = 0 := (by assumption); exact hrec)
         | (have hrec : recovered ≠ 0 := (by assumption); exact hrec), ?_⟩
       simpa only [hm,IdleCreditVault.underlyingToken] using hpaid
     all_goals recovery_clear_context
     all_goals simp [hm,ha,hs,hw,wi.2.2 205,wi.1,wi.2.1,finalRecoveryWords,
       ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,
       ContractState.writeSlot,ContractState.withStorageWords] at *
     all_goals try intro k
     all_goals try recovery_clear_context
     all_goals try split_ifs
     all_goals try simp_all
     all_goals try rfl
     all_goals try omega
     all_goals try simp [EVM.Uint256.add,Core.Uint256.add,Nat.add_comm]
     all_goals try (
       have ho : ∀ x : Uint256, Core.Uint256.ofNat x.val = x := fun x =>
         Core.Uint256.ext (Nat.mod_eq_of_lt x.isLt)
       simp only [ho]))
  | (refine recoveryFinalPostWorld_zero hcaller hinit
       (by first
         | (have hrec : ¬ (recovered != 0) = true := (by assumption); by_contra hne0; exact hrec (bne_iff_ne.mpr hne0))
         | (have hrec : recovered = 0 := (by assumption); exact hrec))
       ?_ ?_ ?_ ?_
     all_goals recovery_clear_context
     all_goals simp [ha,hs,hw,wi.2.2 205,wi.1,wi.2.1,finalRecoveryWords,
       ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,
       ContractState.writeSlot,ContractState.withStorageWords] at *
     all_goals try intro k
     all_goals try recovery_clear_context
     all_goals try split_ifs
     all_goals try simp_all
     all_goals try rfl
     all_goals try omega
     all_goals try simp [EVM.Uint256.add,Core.Uint256.add,Nat.add_comm]
     all_goals try (
       have ho : ∀ x : Uint256, Core.Uint256.ofNat x.val = x := fun x =>
         Core.Uint256.ext (Nat.mod_eq_of_lt x.isLt)
       simp only [ho])))
set_option hygiene false in
macro "recovery_finish_plain_paid" : tactic => `(tactic| first
  | (have ht0 := safeTransferFrom_spec (h := by assumption)
     have hSUj : j.thisAddress.toNat ≠ (j.readAddrSlot 204).toNat := by
       simpa only [wi.1,wi.2.2 204] using hSU
     have ht := ht0 (by simpa only [IdleCreditVault.underlyingToken,readAddrSlot_writeSlot,
       withCallsRd_readAddrSlot,recoveryWriteSlot_this,withCallsRd_thisAddress] using hSUj)
     have he : ∃ m : ContractState, m = _ ∧ TokenHop m _ _ _ _ := ⟨_,rfl,ht.2.2.2.2⟩
     obtain ⟨m,hm,hpaid⟩ := he
     refine ⟨hcaller,j,m,hinit.1,hinit.2.1,hinit.2.2,?_,?_,?_,?_,?_⟩
     on_goal 5 =>
       refine Or.inr ⟨by first
         | (have hrec : (recovered != 0) = true := (by assumption); exact bne_iff_ne.mp hrec)
         | (have hrec : ¬ recovered = 0 := (by assumption); exact hrec)
         | (have hrec : recovered ≠ 0 := (by assumption); exact hrec), ?_⟩
       simpa only [hm,IdleCreditVault.underlyingToken] using hpaid
     all_goals recovery_clear_context
     all_goals simp [hm,wi.2.2 205,wi.1,wi.2.1,finalRecoveryWords,
       ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,
       ContractState.writeSlot,ContractState.withStorageWords] at *
     all_goals try intro k
     all_goals try recovery_clear_context
     all_goals try split_ifs
     all_goals try simp_all
     all_goals try rfl
     all_goals try omega
     all_goals try simp [EVM.Uint256.add,Core.Uint256.add,Nat.add_comm]
     all_goals try (
       have ho : ∀ x : Uint256, Core.Uint256.ofNat x.val = x := fun x =>
         Core.Uint256.ext (Nat.mod_eq_of_lt x.isLt)
       simp only [ho])))

set_option hygiene false in
macro "recovery_finish_plain" : tactic => `(tactic| first
  | (have ht0 := safeTransferFrom_spec (h := by assumption)
     have hSUj : j.thisAddress.toNat ≠ (j.readAddrSlot 204).toNat := by
       simpa only [wi.1,wi.2.2 204] using hSU
     have ht := ht0 (by simpa only [IdleCreditVault.underlyingToken,readAddrSlot_writeSlot,
       withCallsRd_readAddrSlot,recoveryWriteSlot_this,withCallsRd_thisAddress] using hSUj)
     have he : ∃ m : ContractState, m = _ ∧ TokenHop m _ _ _ _ := ⟨_,rfl,ht.2.2.2.2⟩
     obtain ⟨m,hm,hpaid⟩ := he
     refine ⟨hcaller,j,m,hinit.1,hinit.2.1,hinit.2.2,?_,?_,?_,?_,?_⟩
     on_goal 5 =>
       refine Or.inr ⟨by first
         | (have hrec : (recovered != 0) = true := (by assumption); exact bne_iff_ne.mp hrec)
         | (have hrec : ¬ recovered = 0 := (by assumption); exact hrec)
         | (have hrec : recovered ≠ 0 := (by assumption); exact hrec), ?_⟩
       simpa only [hm,IdleCreditVault.underlyingToken] using hpaid
     all_goals recovery_clear_context
     all_goals simp [hm,wi.2.2 205,wi.1,wi.2.1,finalRecoveryWords,
       ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,
       ContractState.writeSlot,ContractState.withStorageWords] at *
     all_goals try intro k
     all_goals try recovery_clear_context
     all_goals try split_ifs
     all_goals try simp_all
     all_goals try rfl
     all_goals try omega
     all_goals try simp [EVM.Uint256.add,Core.Uint256.add,Nat.add_comm]
     all_goals try (
       have ho : ∀ x : Uint256, Core.Uint256.ofNat x.val = x := fun x =>
         Core.Uint256.ext (Nat.mod_eq_of_lt x.isLt)
       simp only [ho]))
  | (refine recoveryFinalPostWorld_zero hcaller hinit
       (by first
         | (have hrec : ¬ (recovered != 0) = true := (by assumption); by_contra hne0; exact hrec (bne_iff_ne.mpr hne0))
         | (have hrec : recovered = 0 := (by assumption); exact hrec))
       ?_ ?_ ?_ ?_
     all_goals recovery_clear_context
     all_goals simp [wi.2.2 205,wi.1,wi.2.1,finalRecoveryWords,
       ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,
       ContractState.writeSlot,ContractState.withStorageWords] at *
     all_goals try intro k
     all_goals try recovery_clear_context
     all_goals try split_ifs
     all_goals try simp_all
     all_goals try rfl
     all_goals try omega
     all_goals try simp [EVM.Uint256.add,Core.Uint256.add,Nat.add_comm]
     all_goals try (
       have ho : ∀ x : Uint256, Core.Uint256.ofNat x.val = x := fun x =>
         Core.Uint256.ext (Nat.mod_eq_of_lt x.isLt)
       simp only [ho])))

set_option maxHeartbeats 4000000 in
theorem finalizeDefaultRecovery_world {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    RecoveryFinalPostWorld s t source recovered nav := by
  simp only [IdleCreditVault.finalizeDefaultRecovery,bind_assoc_c,pure_bind_c] at h
  peel auth a ha
  obtain ⟨hcaller,rfl⟩ := _onlyIdleCDO_success ha
  peel initialized i hi
  have hinit := _ensureDefaultRecoveryInitialized_success hi
  peel cdo j hcdo
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hcdo
  peel finalized j hfinalized
  obtain ⟨rfl,rfl⟩ := getStorage_inv hfinalized
  have hh := contractIte_success h
  clear h
  obtain ⟨hg,h⟩ | ⟨hg,h⟩ := hh
  · peel bad j hbad
    exact absurd hbad revertCustomError_not_success
  · peel defaulted j2 hd
    simp only [IdleCreditVault._cdoDefaulted,bind_assoc_c,pure_bind_c] at hd
    rw [bindM_success] at hd
    obtain ⟨b,j3,hread,hpure⟩ := hd
    obtain ⟨rfl,rfl⟩ := pure_success.mp hpure
    obtain ⟨cs,rs,rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hread
    have hh := contractIte_success h
    clear h
    obtain ⟨hb,h⟩ | ⟨hb,h⟩ := hh
    · peel bad j3 hbad
      exact absurd hbad revertCustomError_not_success
    · have hh := contractIte_success h
      clear h
      obtain ⟨hsource,h⟩ | ⟨hsource,h⟩ := hh
      · peel bad j3 hbad
        exact absurd hbad revertCustomError_not_success
      · peel activeBalance0 j3 hbal0
        have wi := recoveryInitialized_wiring hinit
        have hr : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
          simpa only [wi.1,wi.2.2 205,wi.2.2 204] using href
        have hneJ : j.thisAddress ≠ j.readAddrSlot 205 := by
          simpa only [wi.1,wi.2.2 205] using hne
        have heB0 := _cdoGetContractValue_refined_success (s := withCallsRd j cs rs) hr hneJ rfl rfl hbal0
        obtain ⟨rfl,cB0,rB0,rfl⟩ := heB0
        peel activeInterest j3 hinterest
        have heI := _defaultActiveInterestBasis_refined_success (s := withCallsRd (withCallsRd j cs rs) cB0 rB0) hr hneJ hinterest
        obtain ⟨rfl,cI,rI,rfl⟩ := heI
        peel activeBasis j3 hactive
        claims_prim hactive
        peel bbBasis j3 hbb
        have heBB := _defaultBBBasis_refined_success
          (s := withCallsRd (withCallsRd (withCallsRd j cs rs) cB0 rB0) cI rI) hr hneJ hbb
        obtain ⟨rfl,cB,rB,rfl⟩ := heBB
        peel pending j3 hpending
        obtain ⟨rfl,rfl⟩ := defaultPendingClaimBasis_success hpending
        peel total j3 htotal
        claims_prim htotal
        have hh := contractIte_success h
        clear h
        obtain ⟨hzero,h⟩ | ⟨hzero,h⟩ := hh
        · peel bad j3 hbad
          exact absurd hbad revertCustomError_not_success
        · peel prefunded j3 hprefunded
          obtain ⟨rfl,rfl⟩ := _defaultPrefundedInstantReserve_success hprefunded
          recovery_run
          all_goals simp only [cdoContractValueAt_journal,activeInterestBasis_journal,bbRecoveryBasis_journal,
            pendingClaimBasis_journal,prefundedInstantReserve_journal,claimJournal_readMap,
            withCallsRd_readSlot,withCallsRd_thisAddress,withCallsRd_sender,
            IdleCreditVault._balances,IdleCreditVault.idleCDO,IdleCreditVault.defaultRecoveryReserve,
            IdleCreditVault.defaultRecoveryPrice,IdleCreditVault.defaultRecoveryFinalized,
            IdleCreditVault.defaultRecoveryEpoch,IdleCreditVault.epochNumber,
            IdleCreditVault.defaultInstantWithdrawsFinalized,IdleCreditVault.pendingInstantWithdraws] at *
          all_goals simp only [← finalRecoveryReserve_eq,← finalRecoveryPrice_eq,← finalActiveNAV_eq,← finalBBNAV_eq] at *
          case inl.inr.inr.inl => recovery_finish_plain_paid
          all_goals first
            | (have hb := strategyBurn_success (h := by assumption)
               have wb := strategyBurn_wiring (h := by assumption)
               obtain ⟨_,_,ha,hs,hw⟩ := hb
               recovery_finish_shares)
            | (have hb := strategyMint_success (h := by assumption)
               have wb := strategyMint_wiring (h := by assumption)
               obtain ⟨_,ha,hs,hw⟩ := hb
               recovery_finish_shares)
            | recovery_finish_plain


theorem _cdoDefaulted_value {ctx : Contracts.ExecutableCallContext} {C S U : Address}
    (href : RefinesPareto ctx C S U) {s t : ContractState} {v : Bool} (hne : s.thisAddress ≠ C)
    (h : IdleCreditVault._cdoDefaulted ctx C s = .success v t) :
    v = (cdoWord s C Cdo.IdleCDOEpochVariant.defaulted.slot != 0) := by
  simp only [IdleCreditVault._cdoDefaulted] at h
  rw [bindM_success] at h
  obtain ⟨b,q,hcall,h⟩ := h
  obtain ⟨rfl,rfl⟩ := pure_success.mp h
  have hl : Links.paretoLinks C S U "IIdleCDOEpochVariant.defaulted" C =
      some (Links.boolFieldLink Cdo.IdleCDOEpochVariant.defaulted) := by
    simp [Links.paretoLinks,Links.cdoLinks]
  have hres : ctx.adversary.result
      (Contracts.linkedCallSite "IIdleCDOEpochVariant.defaulted" [].flatten 1 .staticcall C.toNat 0 [] 11) s =
      .success [if (cdoWord s C Cdo.IdleCDOEpochVariant.defaulted.slot != 0) then 1 else 0] := by
    rw [(href _ s (by simpa [Contracts.linkedCallSite,StepsLinks.addr_ofNat_toNat,hl])).1]
    simp only [Links.paretoCtx,Contracts.ExecutableCallContext.withLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
      Contracts.linkedCallSite,StepsLinks.addr_ofNat_toNat,hl]
    change (match Contract.hopCallView C (Links.boolFieldLink Cdo.IdleCDOEpochVariant.defaulted []) s with
      | .success words _ => Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.success (words.map Core.Uint256.val)
      | .revert _ _ => Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.revert []) = _
    rw [boolField_hop _ _ _ hne]
    dsimp only
    split_ifs <;> rfl
  have hv := staticCall_value _ _ _ _ _ _ _ _ _ _ hres hcall
  rw [hv]
  simp only [List.take,List.map]
  by_cases hw : cdoWord s C Cdo.IdleCDOEpochVariant.defaulted.slot = 0
  · simp [hw,Contracts.ExternalResult.fromWords,Contracts.ExternalResult.fromWord]
  · have h1 : ((1 : Uint256) != 0) = true := by decide
    simp [hw,Contracts.ExternalResult.fromWords,Contracts.ExternalResult.fromWord,h1]

set_option maxHeartbeats 2000000 in
theorem finalizeDefaultRecovery_guards {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    s.readSlot IdleCreditVault.defaultRecoveryFinalized.slot = 0 ∧
    cdoWord s (s.readAddrSlot 205) Cdo.IdleCDOEpochVariant.defaulted.slot ≠ 0 ∧
    (recovered ≠ 0 → source ≠ zeroAddress) ∧
    (((cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205)) +
      activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) + pendingClaimBasis (recoverySnapshot s)) ≠ 0 := by
  simp only [IdleCreditVault.finalizeDefaultRecovery,bind_assoc_c,pure_bind_c] at h
  peel auth a ha
  obtain ⟨hcaller,hAuth⟩ := _onlyIdleCDO_success ha
  subst a
  peel initialized i hi
  have hinit := _ensureDefaultRecoveryInitialized_success hi
  peel cdo j hcdo
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hcdo
  peel finalized j hfinalized
  obtain ⟨rfl,rfl⟩ := getStorage_inv hfinalized
  have hh := contractIte_success h
  clear h
  obtain ⟨hg,h⟩ | ⟨hg,h⟩ := hh
  · peel bad j hbad
    exact absurd hbad revertCustomError_not_success
  · peel defaulted j2 hd
    simp only [IdleCreditVault._cdoDefaulted,bind_assoc_c,pure_bind_c] at hd
    rw [bindM_success] at hd
    obtain ⟨b,j3,hread,hpure⟩ := hd
    obtain ⟨rfl,rfl⟩ := pure_success.mp hpure
    have wi := recoveryInitialized_wiring hinit
    have hrD : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
      simpa only [wi.1,wi.2.2 205,wi.2.2 204] using href
    have hneD : j.thisAddress ≠ j.readAddrSlot 205 := by
      simpa only [wi.1,wi.2.2 205] using hne
    have hDefaulted := _cdoDefaulted_value hrD hneD (by
      simp only [IdleCreditVault._cdoDefaulted,bindM_success]
      exact ⟨b,j3,hread,by rfl⟩)
    obtain ⟨cs,rs,rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hread
    have hh := contractIte_success h
    clear h
    obtain ⟨hb,h⟩ | ⟨hb,h⟩ := hh
    · peel bad j3 hbad
      exact absurd hbad revertCustomError_not_success
    · have hh := contractIte_success h
      clear h
      obtain ⟨hsource,h⟩ | ⟨hsource,h⟩ := hh
      · peel bad j3 hbad
        exact absurd hbad revertCustomError_not_success
      · peel activeBalance0 j3 hbal0
        have wi := recoveryInitialized_wiring hinit
        have hr : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
          simpa only [wi.1,wi.2.2 205,wi.2.2 204] using href
        have hneJ : j.thisAddress ≠ j.readAddrSlot 205 := by
          simpa only [wi.1,wi.2.2 205] using hne
        have heB0 := _cdoGetContractValue_refined_success (s := withCallsRd j cs rs) hr hneJ rfl rfl hbal0
        obtain ⟨rfl,cB0,rB0,rfl⟩ := heB0
        peel activeInterest j3 hinterest
        have heI := _defaultActiveInterestBasis_refined_success (s := withCallsRd (withCallsRd j cs rs) cB0 rB0) hr hneJ hinterest
        obtain ⟨rfl,cI,rI,rfl⟩ := heI
        peel activeBasis j3 hactive
        claims_prim hactive
        peel bbBasis j3 hbb
        have heBB := _defaultBBBasis_refined_success
          (s := withCallsRd (withCallsRd (withCallsRd j cs rs) cB0 rB0) cI rI) hr hneJ hbb
        obtain ⟨rfl,cB,rB,rfl⟩ := heBB
        peel pending j3 hpending
        obtain ⟨rfl,rfl⟩ := defaultPendingClaimBasis_success hpending
        peel total j3 htotal
        claims_prim htotal
        have hh := contractIte_success h
        clear h
        obtain ⟨hzero,h⟩ | ⟨hzero,h⟩ := hh
        · peel bad j3 hbad
          exact absurd hbad revertCustomError_not_success
        · peel prefunded j3 hprefunded
          obtain ⟨rfl,rfl⟩ := _defaultPrefundedInstantReserve_success hprefunded
          refine ⟨?_,?_,?_,?_⟩
          · simpa [IdleCreditVault.defaultRecoveryFinalized,ContractState.readSlot,
              ContractState.storage,hinit.1,recoveryInitializedWords] using hg
          · have hv : b = true := by simpa using hb
            have hwDef : cdoWord j (j.readAddrSlot 205) Cdo.IdleCDOEpochVariant.defaulted.slot ≠ 0 := by
              simpa [hv] using hDefaulted.symm
            simpa [cdoWord,wi.2.2 205,hinit.1,recoveryInitializedWords] using hwDef
          · intro hn hz
            simp [hn,hz] at hsource
          · have hTotal : ((cdoContractValueAt j (j.readAddrSlot 205) + activeInterestBasis j (j.readAddrSlot 205)) +
                pendingClaimBasis j) ≠ 0 := by
              simpa [cdoContractValueAt_journal,activeInterestBasis_journal,pendingClaimBasis_journal,
                claimJournal_readMap,IdleCreditVault.idleCDO] using hzero
            have hWords : j.storageWords = (recoverySnapshot s).storageWords := funext hinit.1
            have hCv := cdoContractValueAt_congr hWords wi.1 (j.readAddrSlot 205)
            rw [hCv, wi.2.2 205] at hTotal
            simpa [recoverySnapshot,activeInterestBasis,pendingClaimBasis,cdoWord,wi.2.2 205,
              ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,
              ContractState.readMapUint,ContractState.storageMapUint,hinit.1] using hTotal
theorem cdoContractValueAt_eq_apr0Tvl_of_call {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hS : s.thisAddress = strat) (hU : s.readAddrSlot 204 = tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot Cdo.IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot Cdo.IdleCDOEpochVariant.token.slot = tok)
    (h : IdleCreditVault._cdoGetContractValue ctx cdo s = .success v t) :
    cdoContractValueAt s cdo = apr0Tvl s cdo strat tok :=
  ((_cdoGetContractValue_refined_success href hne hS hU h).1).symm.trans
    (apr0CdoTvl_value href hne hcs hct hst hST hTok h).1

set_option maxHeartbeats 2000000 in
theorem cdoContractValueAt_eq_apr0Tvl_of_finalize {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hct : s.readAddrSlot 205 ≠ s.readAddrSlot 204)
    (hST : (s.enterHop s.thisAddress (s.readAddrSlot 205)).readAddrSlot Cdo.IdleCDOEpochVariant.strategyToken.slot = s.thisAddress)
    (hTok : (s.enterHop s.thisAddress (s.readAddrSlot 205)).readAddrSlot Cdo.IdleCDOEpochVariant.token.slot = s.readAddrSlot 204)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = .success nav t) :
    cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205) =
      apr0Tvl (recoverySnapshot s) (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204) := by
  simp only [IdleCreditVault.finalizeDefaultRecovery,bind_assoc_c,pure_bind_c] at h
  peel auth a ha
  obtain ⟨_,hAuth⟩ := _onlyIdleCDO_success ha
  subst a
  peel initialized i hi
  have hinit := _ensureDefaultRecoveryInitialized_success hi
  peel cdo j hcdo
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hcdo
  peel finalized j hfinalized
  obtain ⟨rfl,rfl⟩ := getStorage_inv hfinalized
  obtain ⟨hg,h⟩ | ⟨hg,h⟩ := contractIte_success h
  · peel bad j hbad
    exact absurd hbad revertCustomError_not_success
  · peel defaulted j2 hd
    simp only [IdleCreditVault._cdoDefaulted,bind_assoc_c,pure_bind_c] at hd
    rw [bindM_success] at hd
    obtain ⟨b,j3,hread,hpure⟩ := hd
    obtain ⟨rfl,rfl⟩ := pure_success.mp hpure
    obtain ⟨cs,rs,rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hread
    obtain ⟨hb,h⟩ | ⟨hb,h⟩ := contractIte_success h
    · peel bad j3 hbad
      exact absurd hbad revertCustomError_not_success
    · obtain ⟨hsource,h⟩ | ⟨hsource,h⟩ := contractIte_success h
      · peel bad j3 hbad
        exact absurd hbad revertCustomError_not_success
      · peel activeBalance0 j3 hbal0
        have wi := recoveryInitialized_wiring hinit
        have hr : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
          simpa only [wi.1,wi.2.2 205,wi.2.2 204] using href
        have hneJ : j.thisAddress ≠ j.readAddrSlot 205 := by
          simpa only [wi.1,wi.2.2 205] using hne
        have hst : j.thisAddress ≠ j.readAddrSlot 204 := fun e =>
          hSU (by simpa only [wi.1,wi.2.2 204] using congrArg Core.Address.toNat e)
        have hctJ : j.readAddrSlot 205 ≠ j.readAddrSlot 204 := by
          simpa only [wi.2.2 205,wi.2.2 204] using hct
        have hWords : j.storageWords = (recoverySnapshot s).storageWords := funext hinit.1
        have hWords' : (withCallsRd j cs rs).storageWords = (recoverySnapshot s).storageWords :=
          (withCallsRd_storageWords j cs rs).trans hWords
        have hThis' : (withCallsRd j cs rs).thisAddress = (recoverySnapshot s).thisAddress :=
          (withCallsRd_thisAddress j cs rs).trans wi.1
        have hSTJ : ((withCallsRd j cs rs).enterHop j.thisAddress (j.readAddrSlot 205)).readAddrSlot
            Cdo.IdleCDOEpochVariant.strategyToken.slot = j.thisAddress := by
          simp only [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.enterHop,
            ContractState.switchSlotWorld, ContractState.withStorageWords, StorageKey.isPlainNonSlot,
            withCallsRd_storageWords, wi.1, wi.2.2 205] at hST ⊢
          simpa [recoveryInitializedWords, hinit.1] using hST
        have hTokJ : ((withCallsRd j cs rs).enterHop j.thisAddress (j.readAddrSlot 205)).readAddrSlot
            Cdo.IdleCDOEpochVariant.token.slot = j.readAddrSlot 204 := by
          simp only [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.enterHop,
            ContractState.switchSlotWorld, ContractState.withStorageWords, StorageKey.isPlainNonSlot,
            withCallsRd_storageWords, wi.1, wi.2.2 205, wi.2.2 204] at hTok ⊢
          simpa [recoveryInitializedWords, hinit.1] using hTok
        have heq := cdoContractValueAt_eq_apr0Tvl_of_call (s := withCallsRd j cs rs)
          hr (by simpa only [withCallsRd_thisAddress] using hneJ) hneJ.symm hctJ hst
          (withCallsRd_thisAddress j cs rs) (withCallsRd_readAddrSlot j cs rs 204)
          hSTJ hTokJ hbal0
        rw [cdoContractValueAt_congr hWords' hThis' (j.readAddrSlot 205),
          apr0Tvl_congr hWords' hThis' (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204)] at heq
        simpa only [wi.1, wi.2.2 205, wi.2.2 204] using heq
theorem finalizeDefaultRecovery_success {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = .success nav t) :
    RecoveryFinalPost s t source recovered nav :=
  ⟨finalizeDefaultRecovery_world href hne hSU h,
    finalizeDefaultRecovery_guards href hne hSU h⟩

theorem recoveryCalculators_congr {s t : ContractState} (hw : s.storageWords = t.storageWords)
    (hthis : s.thisAddress = t.thisAddress) (C : Address) (recovered : Uint256) :
    finalBBNAV s C recovered = finalBBNAV t C recovered ∧
    ∀ k, finalRecoveryWords s C recovered k = finalRecoveryWords t C recovered k := by
  have hcv : cdoContractValueAt s C = cdoContractValueAt t C :=
    cdoContractValueAt_congr hw hthis C
  constructor
  · simp only [finalBBNAV,finalActiveNAV,finalRecoveryPrice,finalRecoveryReserve,finalRecoveryWords,
    activeInterestBasis,bbRecoveryBasis,pendingClaimBasis,prefundedInstantReserve,cdoWord,
    ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,
    ContractState.readMapUint,ContractState.storageMapUint,hw,hcv]
  · intro k
    simp only [finalBBNAV,finalActiveNAV,finalRecoveryPrice,finalRecoveryReserve,finalRecoveryWords,
    activeInterestBasis,bbRecoveryBasis,pendingClaimBasis,prefundedInstantReserve,cdoWord,
    ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,
    ContractState.readMapUint,ContractState.storageMapUint,hw,hcv]
    all_goals rfl

theorem recoveryFinalPost_accounting {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (hf : RecoveryFinalPost s t source recovered nav) :
    nav = finalBBNAV (recoverySnapshot s) (s.readAddrSlot 205) recovered ∧
    ∀ k, IsPlain k → t.storageWords k =
      finalRecoveryWords (recoverySnapshot s) (s.readAddrSlot 205) recovered k := by
  obtain ⟨_,i,m,hi,hthis,_,hv,hm,_,_,hp⟩ := hf.1
  have he : i.storageWords = (recoverySnapshot s).storageWords := funext hi
  have hc := recoveryCalculators_congr he hthis (s.readAddrSlot 205) recovered
  refine ⟨hv.trans hc.1,?_⟩
  intro k hk
  have ht : t.storageWords k = m.storageWords k := by
    rcases hp with ⟨_,rfl⟩ | ⟨_,ht⟩
    · rfl
    · rcases hk with hk | hk
      · rw [hk]; exact ht.hslot _
      · exact ht.hplain k hk
  exact ht.trans ((hm k).trans (hc.2 k))

def RecoveryFinalKey (C : Address) (k : StorageKey) : Prop :=
  k = .slot 225 ∨ k = .slot 222 ∨ k = .slot 223 ∨ k = .slot 224 ∨
  k = .slot 1225001 ∨ k = .slot 103 ∨ k = .map 101 C ∨
  k = .slot 231 ∨ k = .slot 214 ∨ k = .slot 211 ∨ k = .slot 218

theorem recoveryFinalPost_frame {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (hf : RecoveryFinalPost s t source recovered nav) (k : StorageKey) (hk : IsPlain k)
    (hkeep : ¬ RecoveryFinalKey (s.readAddrSlot 205) k) : t.storageWords k = s.storageWords k := by
  rw [(recoveryFinalPost_accounting hf).2 k hk]
  simp only [RecoveryFinalKey,not_or] at hkeep
  obtain ⟨h225,h222,h223,h224,hflag,h103,h101,h231,h214,h211,h218⟩ := hkeep
  simp [finalRecoveryWords,recoverySnapshot,recoveryInitializedWords,
    h225,h222,h223,h224,hflag,h103,h101,h231,h214,h211,h218]

theorem finalizeDefaultRecovery_frame {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t)
    (k : StorageKey) (hk : IsPlain k) (hkeep : ¬ RecoveryFinalKey (s.readAddrSlot 205) k) :
    t.storageWords k = s.storageWords k :=
  recoveryFinalPost_frame (finalizeDefaultRecovery_success href hne hSU h) k hk hkeep

theorem finalizeDefaultRecovery_channels {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    nav = finalBBNAV (recoverySnapshot s) (s.readAddrSlot 205) recovered ∧
    t.readSlot IdleCreditVault.defaultRecoveryReserve.slot = finalRecoveryReserve (recoverySnapshot s) recovered ∧
    t.readSlot IdleCreditVault.defaultRecoveryPrice.slot =
      finalRecoveryPrice (recoverySnapshot s) (s.readAddrSlot 205) recovered ∧
    t.readSlot IdleCreditVault.defaultRecoveryFinalized.slot = 1 ∧
    t.readSlot IdleCreditVault.defaultRecoveryEpoch.slot = s.readSlot IdleCreditVault.epochNumber.slot ∧
    t.readSlot IdleCreditVault.defaultInstantWithdrawsFinalized.slot =
      if s.readSlot IdleCreditVault.pendingInstantWithdraws.slot ≠ 0 then 1 else 0 := by
  have hp := recoveryFinalPost_accounting (finalizeDefaultRecovery_success href hne hSU h)
  refine ⟨hp.1,?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    change t.storageWords (.slot _) = _
    rw [hp.2 _ (Or.inl rfl)]
  all_goals simp [finalRecoveryWords,IdleCreditVault.defaultRecoveryReserve,IdleCreditVault.defaultRecoveryPrice,
    IdleCreditVault.defaultRecoveryFinalized,IdleCreditVault.defaultRecoveryEpoch,IdleCreditVault.epochNumber,
    IdleCreditVault.defaultInstantWithdrawsFinalized,IdleCreditVault.pendingInstantWithdraws,
    recoverySnapshot,recoveryInitializedWords,ContractState.readSlot,ContractState.storage]

theorem recoveryFinalPost_balances {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (hf : RecoveryFinalPost s t source recovered nav) (a : Address) :
    ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) source s.thisAddress recovered a := by
  obtain ⟨_,i,m,hi,_,_,_,hm,ha,_,hp⟩ := hf.1
  have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by
    simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,finalRecoveryWords,hi,recoveryInitializedWords]
  have hb : ubal m (s.readAddrSlot 204) = ubal s (s.readAddrSlot 204) := by
    funext b
    simp [ubal,hm,finalRecoveryWords,hi,recoveryInitializedWords]
  rcases hp with ⟨hz,rfl⟩ | ⟨_,ht⟩
  · rw [hz,xferMap_zero,hb]
  · simpa only [hu,ha,hb] using ht.hbal a

theorem recoveryFinalPost_allowances {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (hf : RecoveryFinalPost s t source recovered nav) (a b : Address) :
    uallow t (s.readAddrSlot 204) a b =
      if recovered ≠ 0 ∧ a = source ∧ b = s.thisAddress ∧
        uallow s (s.readAddrSlot 204) source s.thisAddress ≠ Tokens.ERC20.MAX_UINT256
      then EVM.Uint256.sub (uallow s (s.readAddrSlot 204) source s.thisAddress) recovered
      else uallow s (s.readAddrSlot 204) a b := by
  obtain ⟨_,i,m,hi,_,_,_,hm,ha,_,hp⟩ := hf.1
  have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by
    simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,finalRecoveryWords,hi,recoveryInitializedWords]
  have hb : ∀ x y, uallow m (s.readAddrSlot 204) x y = uallow s (s.readAddrSlot 204) x y := by
    intro x y
    simp [uallow,hm,finalRecoveryWords,hi,recoveryInitializedWords]
  rcases hp with ⟨hz,rfl⟩ | ⟨hn,ht⟩
  · simp [hz,hb]
  · simpa only [hu,ha,hb,ne_eq,hn,not_false_eq_true,true_and] using ht.hallow a b

theorem finalizeDefaultRecovery_balances {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t)
    (a : Address) : ubal t (s.readAddrSlot 204) a =
      xferMap (ubal s (s.readAddrSlot 204)) source s.thisAddress recovered a :=
  recoveryFinalPost_balances (finalizeDefaultRecovery_success href hne hSU h) a


set_option maxHeartbeats 4000000 in
/-- The inherited accounting update changes only the declared CDO footprint. -/
theorem _forceUpdateAccounting_fee_frame (strat tok : Address)
    (ctx : Contracts.ExecutableCallContext) :
    Hoare (StepsCdo.cdoFrm strat tok (fun n => n = 227 ∨ n = 241))
      (Cdo.IdleCDOEpochVariant._forceUpdateAccounting ctx) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant._forceUpdateAccounting,
    Cdo.IdleCDOEpochVariant._updateAccounting, Cdo.IdleCDOEpochVariant._accrueManagementFee,
    Cdo.IdleCDOEpochVariant._managedContractValue, Cdo.IdleCDOEpochVariant._calculateManagementFee,
    Cdo.IdleCDOEpochVariant._strategyEpochNumber,
    Cdo.IdleCDOEpochVariant.getContractValue, Cdo.IdleCDOEpochVariant._contractTokenBalance,
    Cdo.IdleCDOEpochVariant._erc20BalanceOf, Cdo.IdleCDOEpochVariant._virtualPriceAux,
    Cdo.IdleCDOEpochVariant._trancheSupply, Cdo.IdleCDOEpochVariant._tranchePrice,
    Cdo.IdleCDOEpochVariant._emergencyShutdown, Cdo.IdleCDOEpochVariant.paused,
    Cdo.IdleCDOEpochVariant._pause, Cdo.IdleCDOEpochVariant._msgSender]
  repeat' (first | apply_assumption | exact _updateSplitRatio_cdo_frame _ _ _ (by decide) _ | exact hoare_mulI _ _ _ | exact hoare_divI _ _ _ | hoare_jp | hoare_step)
  all_goals first
    | exact StepsCdo.cdo_withCallsRd
    | exact StepsCdo.cdo_viewRet
    | exact StepsCdo.cdo_withEvent
    | exact StepsCdo.cdo_writeSlot _ _ (by decide) (by decide)

set_option maxHeartbeats 4000000 in
theorem finalizeDefault_fees {strat tok : Address} {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {source : Address} {s t : ContractState} {u : Unit}
    (hI : StepsCdo.CdoInv strat tok s)
    (h : Cdo.IdleCDOEpochVariant.finalizeDefault ctx amount source s = ContractResult.success u t) :
    t.readSlot Cdo.IdleCDOEpochVariant.fee.slot = 0 ∧
    t.readSlot Cdo.IdleCDOEpochVariant.managementFee.slot = 0 := by
  simp only [Cdo.IdleCDOEpochVariant.finalizeDefault,
    Cdo.IdleCDOEpochVariant._strategyFinalizeDefaultRecovery,
    Cdo.IdleCDOEpochVariant._contractTokenBalance, bind_assoc_c, pure_bind_c] at h
  claims_run
  obtain ⟨c, r, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ (by assumption)
  have hc := hoare_result (_checkOnlyOwnerOrManager_frame strat tok FinalizeCdoKeep)
    (by assumption) hI
  have hk := hoare_result (_skimDonatedAssets_frame strat tok FinalizeCdoKeep ctx)
    (by assumption) hc.2
  simp only [hk.2.strat_eq] at *
  have hr := hoare_result (StepsCdo.cdo_hop_strategy (strat := strat) (tok := tok)
    (keep := FinalizeCdoKeep) (fun x => finalizeDefaultRecovery_wiring_frame x ctx amount source))
    (by assumption) hk.2
  have ha := hoare_result (_forceUpdateAccounting_fee_frame strat tok ctx) (by assumption) (by
    repeat' (first | exact hr.2 | apply cdoInv_withCallsRd | (apply cdoInv_writeSlot; on_goal 1 => decide)))
  have hf := hoare_result (_setScaledApr_frame strat tok (fun _ => True) ctx 0) (by assumption) (by
    repeat' (first | exact ha.2 | apply cdoInv_withCallsRd | (apply cdoInv_writeSlot; on_goal 1 => decide)))
  have hw := fun n => hf.1.keep_eq n (Or.inl trivial)
  have hfee := ha.1.keep_eq 227 (Or.inl (Or.inl rfl))
  have hmanagement := ha.1.keep_eq 241 (Or.inl (Or.inr rfl))
  simp only [Cdo.IdleCDOEpochVariant.fee,Cdo.IdleCDOEpochVariant.managementFee,hw]
  simp only [ContractState.readSlot,ContractState.storage] at *
  simp only [ContractState.writeSlot,ContractState.withStorageWords,
    Cdo.IdleCDOEpochVariant.expectedEpochInterest,Cdo.IdleCDOEpochVariant.pendingWithdrawFees,
    Cdo.IdleCDOEpochVariant.allowAAWithdrawRequest,Cdo.IdleCDOEpochVariant.allowBBWithdrawRequest,
    Cdo.IdleCDOEpochVariant.allowInstantWithdraw,Cdo.IdleCDOEpochVariant.disableInstantWithdraw,
    Cdo.IdleCDOEpochVariant.epochDuration,Cdo.IdleCDOEpochVariant.epochEndDate] at *
  simp_all [Cdo.IdleCDOEpochVariant.fee,Cdo.IdleCDOEpochVariant.managementFee,
    Cdo.IdleCDOEpochVariant.pendingManagementFees,Cdo.IdleCDOEpochVariant.unclaimedFees,
    Cdo.IdleCDOEpochVariant.latestHarvestBlock,Cdo.IdleCDOEpochVariant.lastNAVAA,
    Cdo.IdleCDOEpochVariant.lastNAVBB,withCallsRd]


theorem finalRecoveryWords_balance (s : ContractState) (C : Address) (recovered : Uint256) :
    finalRecoveryWords s C recovered (.map 101 C) = finalActiveNAV s C recovered := by
  simp [finalRecoveryWords]
  change (if s.readMap 101 C > finalActiveNAV s C recovered then
    s.readMap 101 C - (s.readMap 101 C - finalActiveNAV s C recovered)
    else if finalActiveNAV s C recovered > s.readMap 101 C then
      s.readMap 101 C + (finalActiveNAV s C recovered - s.readMap 101 C)
    else s.readMap 101 C) = _
  split_ifs with hburn hmint
  · have he := Core.Uint256.sub_add_cancel_left (s.readMap 101 C) (finalActiveNAV s C recovered)
    calc
      _ = ((s.readMap 101 C - finalActiveNAV s C recovered) + finalActiveNAV s C recovered) -
        (s.readMap 101 C - finalActiveNAV s C recovered) := congrArg (fun x => x - (s.readMap 101 C - finalActiveNAV s C recovered)) he.symm
      _ = _ := by rw [Core.Uint256.add_comm]; exact Core.Uint256.sub_add_cancel _ _
  · rw [Core.Uint256.add_comm]
    exact Core.Uint256.sub_add_cancel_left _ _
  · apply Core.Uint256.ext
    change ¬ (finalActiveNAV s C recovered).val < (s.readMap 101 C).val at hburn
    change ¬ (s.readMap 101 C).val < (finalActiveNAV s C recovered).val at hmint
    omega

theorem finalizeDefaultRecovery_shares {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    t.readMap IdleCreditVault._balances.slot (s.readAddrSlot 205) =
      finalActiveNAV (recoverySnapshot s) (s.readAddrSlot 205) recovered ∧
    t.readSlot IdleCreditVault._totalSupply.slot =
      finalRecoveryWords (recoverySnapshot s) (s.readAddrSlot 205) recovered (.slot 103) := by
  have hp := recoveryFinalPost_accounting (finalizeDefaultRecovery_success href hne hSU h)
  constructor
  · change t.storageWords (.map 101 (s.readAddrSlot 205)) = _
    rw [hp.2 _ (Or.inr rfl),finalRecoveryWords_balance]
  · exact hp.2 _ (Or.inl rfl)

theorem linkedBalance_read {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok target account : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ target)
    (n : Nat)
    (hl : Links.paretoLinks cdo strat tok "IERC20Upgradeable.balanceOf" target =
      some (Links.addrArgLink (fun a => do let w ← getMapping ({«slot» := n} : StorageSlot (Address → Uint256)) a; Pure.pure w)))
    (h : Cdo.IdleCDOEpochVariant._erc20BalanceOf ctx target account s = .success v t) :
    v = s.storageWords (.scoped target.toNat (.map n account)) := by
  simp only [Cdo.IdleCDOEpochVariant._erc20BalanceOf,bind_assoc_c,pure_bind_c] at h
  rw [bindM_success] at h
  obtain ⟨b,q,hread,h⟩ := h
  obtain ⟨rfl,rfl⟩ := pure_success.mp h
  have hres : ctx.adversary.result
      (Contracts.linkedCallSite "IERC20Upgradeable.balanceOf" [Contracts.ExternalArg.toWords account].flatten 1 .staticcall target.toNat 0 [] 1) s =
      .success [(s.storageWords (.scoped target.toNat (.map n account))).val] := by
    rw [(href _ s (by simpa [Contracts.linkedCallSite,StepsLinks.addr_ofNat_toNat,hl])).1]
    simp only [Links.paretoCtx,Contracts.ExecutableCallContext.withLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
      Contracts.linkedCallSite,StepsLinks.addr_ofNat_toNat,hl]
    rw [Contract.hopCallView_of_ne _ _ _ hne]
    have he : Contracts.ExternalArg.toWords account = [Core.Uint256.ofNat account.toNat] := rfl
    have haddr : (Core.Uint256.ofNat account.toNat).val = account.toNat :=
      Nat.mod_eq_of_lt (Nat.lt_trans account.isLt (by norm_num [Core.ADDRESS_MODULUS,Core.Uint256.modulus,Core.UINT256_MODULUS]))
    have hx : account.toNat % Core.Uint256.modulus = account.toNat := haddr
    simp [he,haddr,hx,Links.addrArgLink,Contracts.viewLinkWord,getMapping,
      Verity.bind,Verity.pure,Bind.bind,Pure.pure,ContractState.enterHop_readMap,StepsLinks.addr_ofNat_toNat]
  have hv := staticCall_value _ _ _ _ _ _ _ _ _ _ hres hread
  rw [hv]
  change Core.Uint256.ofNat (s.storageWords (.scoped target.toNat (.map n account))).val = _
  apply Core.Uint256.ext
  exact Nat.mod_eq_of_lt (s.storageWords _).isLt

theorem _erc20BalanceOf_token_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok account : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ tok)
    (h : Cdo.IdleCDOEpochVariant._erc20BalanceOf ctx tok account s = .success v t) :
    v = ubal s tok account :=
  linkedBalance_read href hne 0 (by
    rw [Links.paretoLinks_balanceOf_token]; rfl) h

theorem _erc20BalanceOf_strategy_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok account : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ strat)
    (hst : strat ≠ tok)
    (h : Cdo.IdleCDOEpochVariant._erc20BalanceOf ctx strat account s = .success v t) :
    v = s.storageWords (.scoped strat.toNat (.map 101 account)) :=
  linkedBalance_read href hne 101 (by
    rw [Links.paretoLinks_balanceOf_strategy cdo strat tok hst]; rfl) h


theorem _managedContractValue_frame {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {v : Uint256}
    (h : Cdo.IdleCDOEpochVariant._managedContractValue ctx s = .success v t) : Frame s t := by
  simp only [Cdo.IdleCDOEpochVariant._managedContractValue,
    Cdo.IdleCDOEpochVariant._contractTokenBalance,bind_assoc_c,pure_bind_c] at h
  peel target i htarget
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv htarget
  peel self i hself
  obtain ⟨rfl,rfl⟩ := contractAddress_inv hself
  peel balance q hbalance
  obtain ⟨c,r,rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hbalance
  claims_run
  all_goals exact ⟨c,r,rfl⟩

set_option maxHeartbeats 4000000 in
theorem _accrueManagementFee_zero {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {u : Unit}
    (hmanagement : s.readSlot 241 = 0) (hpending : s.readSlot 243 = 0) (hfees : s.readSlot 225 = 0)
    (h : Cdo.IdleCDOEpochVariant._accrueManagementFee ctx s = .success u t) :
    t.readSlot 225 = 0 ∧ t.readSlot 204 = s.blockTimestamp ∧
    t.readSlot 227 = s.readSlot 227 ∧ t.readSlot 241 = 0 ∧ t.readSlot 243 = 0 := by
  simp only [Cdo.IdleCDOEpochVariant._accrueManagementFee,
    Cdo.IdleCDOEpochVariant._calculateManagementFee,bind_assoc_c,pure_bind_c] at h
  peel managed q hmanaged
  obtain ⟨c,r,rfl⟩ := _managedContractValue_frame hmanaged
  peel now q hnow
  obtain ⟨rfl,rfl⟩ := blockTimestamp_inv hnow
  peel lhb q hlhb
  obtain ⟨rfl,rfl⟩ := getStorage_inv hlhb
  peel elapsed q helapsed
  claims_prim helapsed
  peel strat q hstrat
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hstrat
  peel ep q hep
  obtain ⟨_,c1,r1,rfl⟩ := strategyEpochNumber_inv hep
  try simp only [bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals try (repeat' (first
    | (rw [bindM_success] at hs; obtain ⟨_, _, hs1, hs⟩ := hs; claims_prim hs1)
    | claims_prim hs))
  all_goals simp_all [Cdo.IdleCDOEpochVariant.managementFee,Cdo.IdleCDOEpochVariant.pendingManagementFees,
    Cdo.IdleCDOEpochVariant.unclaimedFees,Cdo.IdleCDOEpochVariant.latestHarvestBlock,
    withCallsRd,ContractState.writeSlot,ContractState.withStorageWords,
    ContractState.readSlot,ContractState.storage,
    Core.Uint256.mul_zero,Core.Uint256.zero_mul,Core.Uint256.zero_div,Core.Uint256.add_zero]

def readonlyFrm : Frm where
  R s t := t.storageWords = s.storageWords ∧ t.thisAddress = s.thisAddress ∧
    t.sender = s.sender ∧ t.blockTimestamp = s.blockTimestamp
  I _ := True
  refl _ := ⟨rfl,rfl,rfl,rfl⟩
  trans h1 h2 := ⟨h2.1.trans h1.1,h2.2.1.trans h1.2.1,
    h2.2.2.1.trans h1.2.2.1,h2.2.2.2.trans h1.2.2.2⟩

set_option maxHeartbeats 4000000 in
theorem _virtualPriceAux_readonly (tranche : Address) (nav last trancheNav mgmtFees : Uint256) :
    Hoare readonlyFrm (Cdo.IdleCDOEpochVariant._virtualPriceAux tranche nav last trancheNav mgmtFees) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant._virtualPriceAux,
    Cdo.IdleCDOEpochVariant._trancheSupply,Cdo.IdleCDOEpochVariant._tranchePrice]
  repeat' (first | apply_assumption | exact hoare_mulI _ _ _ | exact hoare_divI _ _ _ | hoare_jp | hoare_step)
  all_goals exact fun s t _ => ⟨⟨rfl,rfl,rfl,rfl⟩,trivial⟩


-- Exact CDO balance reads and zero-rate accrual composition.
theorem _erc20BalanceOf_frame {ctx : Contracts.ExecutableCallContext} {target account : Address}
    {s t : ContractState} {v : Uint256}
    (h : Cdo.IdleCDOEpochVariant._erc20BalanceOf ctx target account s = .success v t) : Frame s t := by
  simp only [Cdo.IdleCDOEpochVariant._erc20BalanceOf,bind_assoc_c,pure_bind_c] at h
  rw [bindM_success] at h
  obtain ⟨b,q,hread,h⟩ := h
  obtain ⟨rfl,rfl⟩ := pure_success.mp h
  exact staticCall_frame _ _ _ _ _ _ _ _ _ hread

theorem _getContractValue_value {ctx : Contracts.ExecutableCallContext} {cdo strat tok : Address}
    {s t : ContractState} {v : Uint256} (href : RefinesPareto ctx cdo strat tok)
    (hstrategy : s.readAddrSlot 213 = strat) (htoken : s.readAddrSlot 207 = tok)
    (hneS : s.thisAddress ≠ strat) (hneU : s.thisAddress ≠ tok) (hSU : strat ≠ tok)
    (h : Cdo.IdleCDOEpochVariant.getContractValue ctx s = .success v t) :
    v = (s.storageWords (.scoped strat.toNat (.map 101 s.thisAddress)) +
      ubal s tok s.thisAddress) - s.readSlot 225 := by
  simp only [Cdo.IdleCDOEpochVariant.getContractValue,bind_assoc_c,pure_bind_c] at h
  peel self e hself
  obtain ⟨rfl,rfl⟩ := contractAddress_inv hself
  peel strategyToken e hstrategyToken
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hstrategyToken
  simp only [Cdo.IdleCDOEpochVariant.strategyToken,hstrategy] at h
  peel strategyBalance p hstrategyBalance
  have hv := _erc20BalanceOf_strategy_value href hneS hSU hstrategyBalance
  obtain ⟨c1,r1,rfl⟩ := _erc20BalanceOf_frame hstrategyBalance
  obtain rfl := hv
  peel token e htokenRead
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv htokenRead
  simp only [Cdo.IdleCDOEpochVariant.token,withCallsRd_readAddrSlot,htoken] at h
  peel underlyingBalance p hunderlyingBalance
  have hv := _erc20BalanceOf_token_value (h := hunderlyingBalance) href (by simpa using hneU)
  obtain ⟨c2,r2,rfl⟩ := _erc20BalanceOf_frame hunderlyingBalance
  obtain rfl := hv
  claims_run
  simp [ubal,Cdo.IdleCDOEpochVariant.unclaimedFees,withCallsRd,
    ContractState.readSlot,ContractState.storage]
theorem _getContractValue_frame {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {v : Uint256}
    (h : Cdo.IdleCDOEpochVariant.getContractValue ctx s = .success v t) : Frame s t := by
  simp only [Cdo.IdleCDOEpochVariant.getContractValue,
    Cdo.IdleCDOEpochVariant._erc20BalanceOf,Cdo.IdleCDOCreditVault._erc20BalanceOf,
    Cdo.GuardedLaunchUpgradable._erc20BalanceOf,bind_assoc_c,pure_bind_c] at h
  claims_run
  obtain ⟨c2,r2,rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs
  clear hs
  obtain ⟨c1,r1,rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ (by assumption)
  exact ⟨c2,r2,rfl⟩

def protectedFeesFrm : Frm where
  R s t := t.readSlot 225 = s.readSlot 225 ∧ t.readSlot 204 = s.readSlot 204 ∧
    t.readSlot 227 = s.readSlot 227 ∧ t.readSlot 241 = s.readSlot 241
  I _ := True
  refl _ := ⟨rfl,rfl,rfl,rfl⟩
  trans h1 h2 := ⟨h2.1.trans h1.1,h2.2.1.trans h1.2.1,
    h2.2.2.1.trans h1.2.2.1,h2.2.2.2.trans h1.2.2.2⟩

theorem _pause_fee_frame : Hoare protectedFeesFrm Cdo.IdleCDOEpochVariant._pause := by
  simp -zeta only [Cdo.IdleCDOEpochVariant._pause,Cdo.IdleCDOEpochVariant._msgSender,Contracts.emit]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals simp [protectedFeesFrm,ContractState.readSlot,ContractState.storage,
    ContractState.writeSlot,ContractState.withStorageWords,Cdo.IdleCDOEpochVariant._paused,withEvent]

theorem _emergencyShutdown_fee_frame (allowed : Bool) :
    Hoare protectedFeesFrm (Cdo.IdleCDOEpochVariant._emergencyShutdown allowed) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant._emergencyShutdown,Cdo.IdleCDOEpochVariant.paused]
  repeat' (first | apply_assumption | exact _pause_fee_frame | hoare_jp | hoare_step)
  all_goals simp [protectedFeesFrm,ContractState.readSlot,ContractState.storage,
    ContractState.writeSlot,ContractState.withStorageWords,Cdo.IdleCDOEpochVariant._paused,
    Cdo.IdleCDOEpochVariant.skipDefaultCheck,Cdo.IdleCDOEpochVariant.allowAAWithdrawRequest,
    Cdo.IdleCDOEpochVariant.allowBBWithdrawRequest]

theorem _updateSplitRatio_fee_frame (ratio : Uint256) :
    Hoare protectedFeesFrm (Cdo.IdleCDOEpochVariant._updateSplitRatio ratio) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant._updateSplitRatio]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals simp [protectedFeesFrm, ContractState.readSlot, ContractState.storage,
    ContractState.writeSlot, ContractState.withStorageWords,
    Cdo.IdleCDOEpochVariant.trancheAPRSplitRatio, Cdo.IdleCDOCreditVault.trancheAPRSplitRatio]

set_option hygiene false in
macro "fees_run" : tactic => `(tactic| repeat' (first
  | (have hh := hoare_result (_emergencyShutdown_fee_frame true) hs trivial
     obtain ⟨hp225,hp204,hp227,hp241⟩ := hh.1
     clear hs)
  | (have hh := hoare_result _pause_fee_frame hs trivial
     obtain ⟨hp225,hp204,hp227,hp241⟩ := hh.1
     clear hs)
  | (have hh := hoare_result (_updateSplitRatio_fee_frame _) hs trivial
     obtain ⟨hs225,hs204,hs227,hs241⟩ := hh.1
     clear hs)
  | (have hh := hoare_result (_virtualPriceAux_readonly _ _ _ _ _) hs trivial
     obtain ⟨hw,ht,hsender,htime⟩ := hh.1
     clear hs)
  | with_reducible (exact absurd h revertCustomError_not_success)
  | with_reducible (exact absurd hs revertCustomError_not_success)
  | claims_prim hs
  | (rw [bindM_success] at h; obtain ⟨_,_,hs,h⟩ := h; try claims_prim hs)
  | (obtain ⟨rfl,rfl⟩ := pure_success.mp h; clear h)
  | (have hh := contractIte_success h; clear h; obtain ⟨hc,h⟩ | ⟨hc,h⟩ := hh)))

set_option maxHeartbeats 4000000 in
theorem _updateAccounting_zeroFees {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {shutdown : Bool}
    (hmanagement : s.readSlot 241 = 0) (hpending : s.readSlot 243 = 0)
    (hfees : s.readSlot 225 = 0) (hfee : s.readSlot 227 = 0)
    (h : Cdo.IdleCDOEpochVariant._updateAccounting ctx s = .success shutdown t) :
    t.readSlot 225 = 0 ∧ t.readSlot 204 = s.blockTimestamp ∧
    t.readSlot 227 = 0 ∧ t.readSlot 241 = 0 := by
  simp -zeta only [Cdo.IdleCDOEpochVariant._updateAccounting,
    Cdo.IdleCDOEpochVariant._emergencyShutdown,Cdo.IdleCDOEpochVariant.paused,
    Cdo.IdleCDOEpochVariant._msgSender,
    Contracts.emit,bind_assoc_c,pure_bind_c] at h
  peel accrued q haccrued
  have hz := _accrueManagementFee_zero hmanagement hpending hfees haccrued
  peel aa q haa
  obtain ⟨rfl,rfl⟩ := getStorage_inv haa
  peel bb q hbb
  obtain ⟨rfl,rfl⟩ := getStorage_inv hbb
  peel last q hlast
  claims_prim hlast
  peel nav p hnav
  obtain ⟨c,r,rfl⟩ := _getContractValue_frame hnav
  fees_run
  all_goals
    obtain ⟨h225,h204,h227,h241,h243⟩ := hz
  all_goals simp_all [Cdo.IdleCDOEpochVariant.fee,Cdo.IdleCDOEpochVariant.managementFee,
    Cdo.IdleCDOEpochVariant.pendingManagementFees,
    Cdo.IdleCDOEpochVariant.unclaimedFees,Cdo.IdleCDOEpochVariant.latestHarvestBlock,
    Cdo.IdleCDOEpochVariant.lastNAVAA,Cdo.IdleCDOEpochVariant.lastNAVBB,
    Cdo.IdleCDOEpochVariant.priceAA,Cdo.IdleCDOEpochVariant.priceBB,
    Cdo.IdleCDOEpochVariant.skipDefaultCheck,Cdo.IdleCDOEpochVariant.allowAAWithdrawRequest,
    Cdo.IdleCDOEpochVariant.allowBBWithdrawRequest,withCallsRd,withEvent,
    ContractState.readSlot,ContractState.storage,ContractState.writeSlot,ContractState.withStorageWords]


set_option maxHeartbeats 4000000 in
theorem _forceUpdateAccounting_zeroFees {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {u : Unit}
    (hmanagement : s.readSlot 241 = 0) (hpending : s.readSlot 243 = 0)
    (hfees : s.readSlot 225 = 0) (hfee : s.readSlot 227 = 0)
    (h : Cdo.IdleCDOEpochVariant._forceUpdateAccounting ctx s = .success u t) :
    t.readSlot 225 = 0 ∧ t.readSlot 204 = s.blockTimestamp ∧
    t.readSlot 227 = 0 ∧ t.readSlot 241 = 0 := by
  simp -zeta only [Cdo.IdleCDOEpochVariant._forceUpdateAccounting,bind_assoc_c,pure_bind_c] at h
  peel skip q hskip
  obtain ⟨rfl,rfl⟩ := getStorage_inv hskip
  peel written q hwritten
  obtain ⟨rfl,rfl⟩ := setStorage_inv hwritten
  peel shutdown q hupdate
  have hz := _updateAccounting_zeroFees (h := hupdate)
    (by simpa [Cdo.IdleCDOEpochVariant.skipDefaultCheck,ContractState.readSlot,
      ContractState.storage,ContractState.writeSlot,ContractState.withStorageWords] using hmanagement)
    (by simpa [Cdo.IdleCDOEpochVariant.skipDefaultCheck,ContractState.readSlot,
      ContractState.storage,ContractState.writeSlot,ContractState.withStorageWords] using hpending)
    (by simpa [Cdo.IdleCDOEpochVariant.skipDefaultCheck,ContractState.readSlot,
      ContractState.storage,ContractState.writeSlot,ContractState.withStorageWords] using hfees)
    (by simpa [Cdo.IdleCDOEpochVariant.skipDefaultCheck,ContractState.readSlot,
      ContractState.storage,ContractState.writeSlot,ContractState.withStorageWords] using hfee)
  claims_run
  all_goals simp_all [Cdo.IdleCDOEpochVariant.skipDefaultCheck,ContractState.readSlot,
    ContractState.storage,ContractState.writeSlot,ContractState.withStorageWords]
set_option maxHeartbeats 4000000 in
theorem finalizeDefault_unclaimedFees {strat tok : Address} {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {source : Address} {s t : ContractState} {u : Unit}
    (hI : StepsCdo.CdoInv strat tok s)
    (h : Cdo.IdleCDOEpochVariant.finalizeDefault ctx amount source s = ContractResult.success u t) :
    t.readSlot Cdo.IdleCDOEpochVariant.unclaimedFees.slot = 0 := by
  simp only [Cdo.IdleCDOEpochVariant.finalizeDefault,
    Cdo.IdleCDOEpochVariant._strategyFinalizeDefaultRecovery,
    Cdo.IdleCDOEpochVariant._contractTokenBalance, bind_assoc_c, pure_bind_c] at h
  claims_run
  obtain ⟨c, r, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ (by assumption)
  have hc := hoare_result (_checkOnlyOwnerOrManager_frame strat tok FinalizeCdoKeep)
    (by assumption) hI
  have hk := hoare_result (_skimDonatedAssets_frame strat tok FinalizeCdoKeep ctx)
    (by assumption) hc.2
  simp only [hk.2.strat_eq] at *
  have hr := hoare_result (StepsCdo.cdo_hop_strategy (strat := strat) (tok := tok)
    (keep := FinalizeCdoKeep) (fun x => finalizeDefaultRecovery_wiring_frame x ctx amount source))
    (by assumption) hk.2
  have ha := hoare_result (_forceUpdateAccounting_fee_frame strat tok ctx) (by assumption) (by
    repeat' (first | exact hr.2 | apply cdoInv_withCallsRd | (apply cdoInv_writeSlot; on_goal 1 => decide)))
  have hf := hoare_result (_setScaledApr_frame strat tok (fun _ => True) ctx 0) (by assumption) (by
    repeat' (first | exact ha.2 | apply cdoInv_withCallsRd | (apply cdoInv_writeSlot; on_goal 1 => decide)))
  have hw := fun n => hf.1.keep_eq n (Or.inl trivial)
  have hz0 := _forceUpdateAccounting_zeroFees (h := by assumption)
  have hz := hz0
    (by simp [Cdo.IdleCDOEpochVariant.managementFee,Cdo.IdleCDOEpochVariant.pendingManagementFees,
      Cdo.IdleCDOEpochVariant.fee,
      Cdo.IdleCDOEpochVariant.unclaimedFees,Cdo.IdleCDOEpochVariant.latestHarvestBlock,
      Cdo.IdleCDOEpochVariant.lastNAVAA,Cdo.IdleCDOEpochVariant.lastNAVBB,
      ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
      ContractState.withStorageWords,withCallsRd])
    (by simp [Cdo.IdleCDOEpochVariant.managementFee,Cdo.IdleCDOEpochVariant.pendingManagementFees,
      Cdo.IdleCDOEpochVariant.fee,
      Cdo.IdleCDOEpochVariant.unclaimedFees,Cdo.IdleCDOEpochVariant.latestHarvestBlock,
      Cdo.IdleCDOEpochVariant.lastNAVAA,Cdo.IdleCDOEpochVariant.lastNAVBB,
      ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
      ContractState.withStorageWords,withCallsRd])
    (by simp [Cdo.IdleCDOEpochVariant.managementFee,Cdo.IdleCDOEpochVariant.pendingManagementFees,
      Cdo.IdleCDOEpochVariant.fee,
      Cdo.IdleCDOEpochVariant.unclaimedFees,Cdo.IdleCDOEpochVariant.latestHarvestBlock,
      Cdo.IdleCDOEpochVariant.lastNAVAA,Cdo.IdleCDOEpochVariant.lastNAVBB,
      ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
      ContractState.withStorageWords,withCallsRd])
    (by simp [Cdo.IdleCDOEpochVariant.managementFee,Cdo.IdleCDOEpochVariant.pendingManagementFees,
      Cdo.IdleCDOEpochVariant.fee,
      Cdo.IdleCDOEpochVariant.unclaimedFees,Cdo.IdleCDOEpochVariant.latestHarvestBlock,
      Cdo.IdleCDOEpochVariant.lastNAVAA,Cdo.IdleCDOEpochVariant.lastNAVBB,
      ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
      ContractState.withStorageWords,withCallsRd])
  have hzero := hz.1
  simp only [Cdo.IdleCDOEpochVariant.unclaimedFees,hw]
  simp only [ContractState.readSlot,ContractState.storage] at *
  simp only [ContractState.writeSlot,ContractState.withStorageWords,
    Cdo.IdleCDOEpochVariant.expectedEpochInterest,Cdo.IdleCDOEpochVariant.pendingWithdrawFees,
    Cdo.IdleCDOEpochVariant.allowAAWithdrawRequest,Cdo.IdleCDOEpochVariant.allowBBWithdrawRequest,
    Cdo.IdleCDOEpochVariant.allowInstantWithdraw,Cdo.IdleCDOEpochVariant.disableInstantWithdraw,
    Cdo.IdleCDOEpochVariant.epochDuration,Cdo.IdleCDOEpochVariant.epochEndDate] at *
  simp_all [Cdo.IdleCDOEpochVariant.fee,Cdo.IdleCDOEpochVariant.managementFee,
    Cdo.IdleCDOEpochVariant.pendingManagementFees,Cdo.IdleCDOEpochVariant.unclaimedFees,
    Cdo.IdleCDOEpochVariant.latestHarvestBlock,Cdo.IdleCDOEpochVariant.lastNAVAA,
    Cdo.IdleCDOEpochVariant.lastNAVBB,withCallsRd]



set_option maxHeartbeats 4000000 in
theorem _accrueManagementFee_zero_state {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {u : Unit}
    (hmanagement : s.readSlot 241 = 0) (hpending : s.readSlot 243 = 0) (hfees : s.readSlot 225 = 0)
    (h : Cdo.IdleCDOEpochVariant._accrueManagementFee ctx s = .success u t) :
    ∃ c r, t = (((withCallsRd s c r).writeSlot 243 0).writeSlot 225 0).writeSlot 204 s.blockTimestamp := by
  simp only [Cdo.IdleCDOEpochVariant._accrueManagementFee,
    Cdo.IdleCDOEpochVariant._calculateManagementFee,bind_assoc_c,pure_bind_c] at h
  peel managed q hmanaged
  obtain ⟨c,r,rfl⟩ := _managedContractValue_frame hmanaged
  peel now q hnow
  obtain ⟨rfl,rfl⟩ := blockTimestamp_inv hnow
  peel lhb q hlhb
  obtain ⟨rfl,rfl⟩ := getStorage_inv hlhb
  peel elapsed q helapsed
  claims_prim helapsed
  peel strat q hstrat
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hstrat
  peel ep q hep
  obtain ⟨_,c1,r1,rfl⟩ := strategyEpochNumber_inv hep
  try simp only [bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals try (repeat' (first
    | (rw [bindM_success] at hs; obtain ⟨_, _, hs1, hs⟩ := hs; claims_prim hs1)
    | claims_prim hs))
  all_goals refine ⟨c1,r1,?_⟩
  all_goals simp_all [Cdo.IdleCDOEpochVariant.managementFee,Cdo.IdleCDOEpochVariant.pendingManagementFees,
    Cdo.IdleCDOEpochVariant.unclaimedFees,Cdo.IdleCDOEpochVariant.latestHarvestBlock,
    withCallsRd,ContractState.writeSlot,ContractState.withStorageWords,
    ContractState.readSlot,ContractState.storage,
    Core.Uint256.mul_zero,Core.Uint256.zero_mul,Core.Uint256.zero_div,Core.Uint256.add_zero]


-- Caller clock is preserved by accounting and native strategy APR writes.
def clockFrm : Frm where
  R s t := t.blockTimestamp = s.blockTimestamp
  I _ := True
  refl _ := rfl
  trans h1 h2 := h2.trans h1

theorem setAprsWithBuffer_clock (ctx : Contracts.ExecutableCallContext) (apr duration buffer : Uint256) :
    Hoare clockFrm (IdleCreditVault.setAprsWithBuffer ctx apr duration buffer) := by
  simp only [IdleCreditVault.setAprsWithBuffer,IdleCreditVault._setApr,IdleCreditVault._cdoIsEpochRunning]
  repeat' hoare_step
  all_goals intros; exact ⟨rfl,trivial⟩

theorem _setScaledApr_clock {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {u : Unit} {apr : Uint256}
    (hne : s.thisAddress ≠ s.readAddrSlot 212)
    (h : Cdo.IdleCDOEpochVariant._setScaledApr ctx apr s = .success u t) :
    t.blockTimestamp = s.blockTimestamp := by
  simp only [Cdo.IdleCDOEpochVariant._setScaledApr,Cdo.IdleCDOEpochVariant._strategySetAprsWithBuffer,
    bind_assoc_c,pure_bind_c] at h
  claims_run
  obtain ⟨q,hq,rfl⟩ := (hopCall_success (by simpa [Cdo.IdleCDOEpochVariant.strategy] using hne)).mp h
  have hh := hoare_result (setAprsWithBuffer_clock _ _ _ _) hq trivial
  exact hh.1

theorem _updateSplitRatio_clock (ratio : Uint256) :
    Hoare clockFrm (Cdo.IdleCDOEpochVariant._updateSplitRatio ratio) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant._updateSplitRatio]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals intros; exact ⟨rfl, trivial⟩

set_option maxHeartbeats 4000000 in
theorem _forceUpdateAccounting_clock (ctx : Contracts.ExecutableCallContext) :
    Hoare clockFrm (Cdo.IdleCDOEpochVariant._forceUpdateAccounting ctx) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant._forceUpdateAccounting,
    Cdo.IdleCDOEpochVariant._updateAccounting,Cdo.IdleCDOEpochVariant._accrueManagementFee,
    Cdo.IdleCDOEpochVariant._managedContractValue,Cdo.IdleCDOEpochVariant._calculateManagementFee,
    Cdo.IdleCDOEpochVariant._strategyEpochNumber,
    Cdo.IdleCDOEpochVariant.getContractValue,Cdo.IdleCDOEpochVariant._contractTokenBalance,
    Cdo.IdleCDOEpochVariant._erc20BalanceOf,Cdo.IdleCDOEpochVariant._virtualPriceAux,
    Cdo.IdleCDOEpochVariant._trancheSupply,Cdo.IdleCDOEpochVariant._tranchePrice,
    Cdo.IdleCDOEpochVariant._emergencyShutdown,Cdo.IdleCDOEpochVariant.paused,
    Cdo.IdleCDOEpochVariant._pause,Cdo.IdleCDOEpochVariant._msgSender]
  repeat' (first | apply_assumption | exact _updateSplitRatio_clock _ | exact hoare_mulI _ _ _ | exact hoare_divI _ _ _ | hoare_jp | hoare_step)
  all_goals intros; exact ⟨rfl,trivial⟩


set_option maxHeartbeats 4000000 in
/-- The completed finalizer records the accounting clock in its named harvest channel. -/
theorem finalizeDefault_harvest {strat tok : Address} {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {source : Address} {s t : ContractState} {u : Unit}
    (hI : StepsCdo.CdoInv strat tok s)
    (h : Cdo.IdleCDOEpochVariant.finalizeDefault ctx amount source s = ContractResult.success u t) :
    t.readSlot Cdo.IdleCDOEpochVariant.latestHarvestBlock.slot = t.blockTimestamp := by
  simp only [Cdo.IdleCDOEpochVariant.finalizeDefault,
    Cdo.IdleCDOEpochVariant._strategyFinalizeDefaultRecovery,
    Cdo.IdleCDOEpochVariant._contractTokenBalance, bind_assoc_c, pure_bind_c] at h
  claims_run
  obtain ⟨c, r, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ (by assumption)
  have hc := hoare_result (_checkOnlyOwnerOrManager_frame strat tok FinalizeCdoKeep)
    (by assumption) hI
  have hk := hoare_result (_skimDonatedAssets_frame strat tok FinalizeCdoKeep ctx)
    (by assumption) hc.2
  simp only [hk.2.strat_eq] at *
  have hr := hoare_result (StepsCdo.cdo_hop_strategy (strat := strat) (tok := tok)
    (keep := FinalizeCdoKeep) (fun x => finalizeDefaultRecovery_wiring_frame x ctx amount source))
    (by assumption) hk.2
  have ha := hoare_result (_forceUpdateAccounting_fee_frame strat tok ctx) (by assumption) (by
    repeat' (first | exact hr.2 | apply cdoInv_withCallsRd | (apply cdoInv_writeSlot; on_goal 1 => decide)))
  have hf := hoare_result (_setScaledApr_frame strat tok (fun _ => True) ctx 0) (by assumption) (by
    repeat' (first | exact ha.2 | apply cdoInv_withCallsRd | (apply cdoInv_writeSlot; on_goal 1 => decide)))
  have hw := fun n => hf.1.keep_eq n (Or.inl trivial)
  have hz0 := _forceUpdateAccounting_zeroFees (h := by assumption)
  have hz := hz0
    (by simp [Cdo.IdleCDOEpochVariant.managementFee,Cdo.IdleCDOEpochVariant.pendingManagementFees,
      Cdo.IdleCDOEpochVariant.fee,
      Cdo.IdleCDOEpochVariant.unclaimedFees,Cdo.IdleCDOEpochVariant.latestHarvestBlock,
      Cdo.IdleCDOEpochVariant.lastNAVAA,Cdo.IdleCDOEpochVariant.lastNAVBB,
      ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
      ContractState.withStorageWords,withCallsRd])
    (by simp [Cdo.IdleCDOEpochVariant.managementFee,Cdo.IdleCDOEpochVariant.pendingManagementFees,
      Cdo.IdleCDOEpochVariant.fee,
      Cdo.IdleCDOEpochVariant.unclaimedFees,Cdo.IdleCDOEpochVariant.latestHarvestBlock,
      Cdo.IdleCDOEpochVariant.lastNAVAA,Cdo.IdleCDOEpochVariant.lastNAVBB,
      ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
      ContractState.withStorageWords,withCallsRd])
    (by simp [Cdo.IdleCDOEpochVariant.managementFee,Cdo.IdleCDOEpochVariant.pendingManagementFees,
      Cdo.IdleCDOEpochVariant.fee,
      Cdo.IdleCDOEpochVariant.unclaimedFees,Cdo.IdleCDOEpochVariant.latestHarvestBlock,
      Cdo.IdleCDOEpochVariant.lastNAVAA,Cdo.IdleCDOEpochVariant.lastNAVBB,
      ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
      ContractState.withStorageWords,withCallsRd])
    (by simp [Cdo.IdleCDOEpochVariant.managementFee,Cdo.IdleCDOEpochVariant.pendingManagementFees,
      Cdo.IdleCDOEpochVariant.fee,
      Cdo.IdleCDOEpochVariant.unclaimedFees,Cdo.IdleCDOEpochVariant.latestHarvestBlock,
      Cdo.IdleCDOEpochVariant.lastNAVAA,Cdo.IdleCDOEpochVariant.lastNAVBB,
      ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
      ContractState.withStorageWords,withCallsRd])
  have hzero := hz.2.1
  have hcclock := hoare_result (_forceUpdateAccounting_clock ctx) (by assumption) trivial
  dsimp only [clockFrm] at hcclock
  have htclock0 := _setScaledApr_clock (h := h)
  have htclock := htclock0 (by
    simp only [readAddrSlot_writeSlot]
    have hstrat := ha.2.strat_eq
    simp only [StepsCdo.strategySlot,Cdo.IdleCDOEpochVariant.strategy] at hstrat
    rw [hstrat]
    simpa only [ContractState.writeSlot,ContractState.withStorageWords] using ha.2.this_ne_strat)
  simp only [Cdo.IdleCDOEpochVariant.latestHarvestBlock,hw]
  simp only [ContractState.readSlot,ContractState.storage] at *
  simp only [ContractState.writeSlot,ContractState.withStorageWords,
    Cdo.IdleCDOEpochVariant.expectedEpochInterest,Cdo.IdleCDOEpochVariant.pendingWithdrawFees,
    Cdo.IdleCDOEpochVariant.allowAAWithdrawRequest,Cdo.IdleCDOEpochVariant.allowBBWithdrawRequest,
    Cdo.IdleCDOEpochVariant.allowInstantWithdraw,Cdo.IdleCDOEpochVariant.disableInstantWithdraw,
    Cdo.IdleCDOEpochVariant.epochDuration,Cdo.IdleCDOEpochVariant.epochEndDate] at *
  simp_all [Cdo.IdleCDOEpochVariant.fee,Cdo.IdleCDOEpochVariant.managementFee,
    Cdo.IdleCDOEpochVariant.pendingManagementFees,Cdo.IdleCDOEpochVariant.unclaimedFees,
    Cdo.IdleCDOEpochVariant.latestHarvestBlock,Cdo.IdleCDOEpochVariant.lastNAVAA,
    Cdo.IdleCDOEpochVariant.lastNAVBB,withCallsRd]






-- M3b accounting composition for the generated forced-update wrapper.
open ParetoCreditVault.Audit.Verity.Source.Cdo
def forcedAccountingState (s : ContractState) (strat tok : Address) : ContractState :=
  let w := s.writeSlot 1211023 1
  let u := updateAccountingState sdEpoch w strat tok
  if uaShutdown w strat tok then u else u.writeSlot 1211023 (s.readSlot 1211023)

set_option maxHeartbeats 4000000 in
theorem forceAccounting_success {ctx : Contracts.ExecutableCallContext} {cdo strat tok : Address}
    {s t : ContractState} {u : Unit} (href : RefinesPareto ctx cdo strat tok)
    (hne : s.thisAddress ≠ strat) (hnt : s.thisAddress ≠ tok) (hst : strat ≠ tok)
    (hs : s.readAddrSlot 213 = strat)
    (ht : s.readAddrSlot 207 = tok)
    (h : IdleCDOEpochVariant._forceUpdateAccounting ctx s = .success u t) :
    Jrnl (forcedAccountingState s strat tok) t := by
  simp -zeta only [IdleCDOEpochVariant._forceUpdateAccounting,bind_assoc_c,pure_bind_c] at h
  simp only [IdleCDOEpochVariant.skipDefaultCheck] at h
  peel skip q1 hskip
  obtain ⟨hv,hq1⟩ := getStorage_inv hskip
  subst skip
  subst q1
  peel written q2 hwritten
  have hq2 := setStorage_inv hwritten
  subst q2
  peel shutdown q hupdate
  have hh0 := epochUpdateAccounting_success href (h := hupdate)
  have hh := hh0
    (by simpa [ContractState.writeSlot,ContractState.withStorageWords] using hne)
    (by simpa [ContractState.writeSlot,ContractState.withStorageWords] using hnt) hst
    (by simpa [readAddrSlot_writeSlot,IdleCDOCreditVault.strategyToken] using hs)
    (by simpa [readAddrSlot_writeSlot,IdleCDOCreditVault.token] using ht)
  obtain ⟨hb,hguard,hj⟩ := hh
  cases shutdown
  · simp only [Bool.false_eq_true,if_false] at h
    have he := setStorage_inv h
    rw [he]
    simpa [forcedAccountingState,← hb] using (Jrnl.write hj 1211023 (s.readSlot 1211023))
  · simp only [if_true] at h
    have he := (pure_success.mp h).2
    rw [← he]
    simpa [forcedAccountingState,← hb] using hj


-- Full generated public CDO finalization: donation, recovery, accounting, epoch modes, APR.
def defaultAprState (s : ContractState) (strat : Address) : ContractState :=
  hopEffect s strat (fun q => (q.writeSlot Strategy.IdleCreditVault.unscaledApr.slot 0).writeSlot
    Strategy.IdleCreditVault.lastApr.slot 0)

set_option maxHeartbeats 1000000 in
theorem setScaledApr_zero_success {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {strat : Address} {u : Unit}
    (hne : s.thisAddress ≠ strat) (hstrat : s.readAddrSlot 212 = strat)
    (hduration : s.readSlot 287 = 0)
    (h : IdleCDOEpochVariant._setScaledApr ctx 0 s = .success u t) :
    Jrnl (defaultAprState s strat) t := by
  simp only [IdleCDOEpochVariant._setScaledApr,IdleCDOEpochVariant._strategySetAprsWithBuffer,
    bind_assoc_c,pure_bind_c] at h
  peel target q1 htarget
  obtain ⟨hv,hq1⟩ := getStorageAddr_inv htarget
  subst q1
  have ht : target = strat := by simpa [IdleCDOEpochVariant.strategy] using hv.trans hstrat
  clear hv
  subst target
  peel duration q2 hdread
  obtain ⟨hv,hq2⟩ := getStorage_inv hdread
  subst q2
  have hd : duration = 0 := by simpa [IdleCDOEpochVariant.epochDuration] using hv.trans hduration
  clear hv
  subst duration
  peel buffer q3 hbuffer
  obtain ⟨hv,hq3⟩ := getStorage_inv hbuffer
  subst q3
  unfold defaultAprState
  apply hopCall_effect' hne ?_ h
  intro q v hq
  cases v
  obtain ⟨calls,rd,hstate⟩ := stopApr_success hq
  simpa [stopAprState, stopScaledAprValue, Core.Uint256.mul_zero,
    Core.Uint256.zero_mul, Core.Uint256.zero_div, Jrnl] using
      (show Jrnl (stopAprState (s.enterHop s.thisAddress strat) 0 0 buffer) q from
        frame_jrnl ⟨calls,rd,hstate⟩)

theorem defaultAprState_readSlot {s : ContractState} {strat : Address}
    (hne : s.thisAddress ≠ strat) (n : Nat) :
    (defaultAprState s strat).readSlot n = s.readSlot n := by
  apply hopEffect_readSlot (fun e => hne (Core.Address.toNat_injective _ _ e))
  exact ownWorld_trans (ownWorld_writeSlot _ _ _) (ownWorld_writeSlot _ _ _)

theorem enteredAddr (s : ContractState) (caller callee : Address) (n : Nat) :
    (s.enterHop caller callee).readAddrSlot n = wordToAddress (s.storageWords (.scoped callee.toNat (.addr n))) := rfl

theorem forcedAccountingState_withJ (s : ContractState) e c r strat tok :
    forcedAccountingState (withJ s e c r) strat tok = withJ (forcedAccountingState s strat tok) e c r := by
  unfold forcedAccountingState
  simp only [writeSlot_withJ,uaShutdown_withJ,updateAccountingState_withJ sdEpoch sdEpoch_withJ,withJ_readSlot]
  split <;> rfl

theorem defaultAprState_withJ (s : ContractState) e c r strat :
    defaultAprState (withJ s e c r) strat = withJ (defaultAprState s strat) e c r := by
  unfold defaultAprState
  exact hopEffect_withJ (fun X e c r => by simp only [writeSlot_withJ]) s e c r strat

set_option hygiene false in
macro "default_set" : tactic => `(tactic|
  (rw [bindM_success] at h; obtain ⟨_,q,hwrite,h⟩ := h;
   have he := setStorage_inv hwrite; subst q; clear hwrite))

def defaultAccountingSeed (s : ContractState) (strat : Address) (bb : Uint256) : ContractState :=
  (((((((s.writeSlot 227 0).writeSlot 241 0).writeSlot 243 0).writeSlot 225 0).writeSlot
    204 s.blockTimestamp).writeSlot 223 bb).writeSlot
    222 (s.storageWords (.scoped strat.toNat (.map 101 s.thisAddress)) - bb))

def defaultEpochTail (s : ContractState) : ContractState :=
  ((((((((s.writeSlot 289 0).writeSlot 294 0).writeSlot 1286001 1).writeSlot 1286002 1).writeSlot
    296 1).writeSlot 1296001 1).writeSlot 287 0).writeSlot 290 0)

def CdoFinalizePost (s t : ContractState) (strat tok : Address) (amount : Uint256) (source : Address) : Prop :=
  ∃ a d z : ContractState, ∃ bb : Uint256,
    Jrnl s a ∧ Jrnl (skimState a tok) d ∧
    RecoveryFinalPost (d.enterHop d.thisAddress strat) z source amount bb ∧
    let m := d.exitHop z d.thisAddress strat
    bb ≤ m.storageWords (.scoped strat.toNat (.map 101 m.thisAddress)) ∧
    Jrnl (defaultAprState (defaultEpochTail (forcedAccountingState (defaultAccountingSeed m strat bb) strat tok)) strat) t

set_option maxHeartbeats 4000000 in
theorem finalizeDefault_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {amount : Uint256} {source : Address} {u : Unit}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hI : StepsCdo.CdoInv strat tok s) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success u t) :
    CdoFinalizePost s t strat tok amount source := by
  simp only [IdleCDOEpochVariant.finalizeDefault,IdleCDOEpochVariant._strategyFinalizeDefaultRecovery,
    bind_assoc_c,pure_bind_c] at h
  peel auth a hauth
  have hc := hoare_result (_checkOnlyOwnerOrManager_frame strat tok FinalizeCdoKeep) hauth hI
  have hAuthState := stopEpoch_authorize_state s a (by cases auth; exact hauth)
  obtain ⟨rd,hA⟩ := hAuthState
  have jAuth : Jrnl s a := by rw [hA]; rfl
  have hwA : CdoWired strat tok aa bb a := by
    rw [hA]
    exact hw.withJ' (e := s.events) (c := s.calls) (r := rd)
  have hrefA : RefinesPareto ctx a.thisAddress strat tok := by simpa only [hA] using href
  peel skim d hskim
  have jSkim := skim_success hrefA hwA hskim
  have hk := hoare_result (_skimDonatedAssets_frame strat tok FinalizeCdoKeep ctx) hskim hc.2
  peel target q1 htarget
  obtain ⟨hv,hq1⟩ := getStorageAddr_inv htarget
  subst q1
  have heTarget : target = strat := hv.trans hk.2.strat_eq
  clear hv
  subst target
  peel bbNAV m hrecover
  have hr := hoare_result (StepsCdo.cdo_hop_strategy (strat := strat) (tok := tok)
    (keep := FinalizeCdoKeep) (fun x => finalizeDefaultRecovery_wiring_frame x ctx amount source)) hrecover hk.2
  obtain ⟨z,hz,hm⟩ := (hopCall_success hk.2.this_ne_strat).mp hrecover
  have hthisD : d.thisAddress = s.thisAddress := hk.1.this_eq.trans hc.1.this_eq
  have hdKeep : AddrKeep a d := by
    obtain ⟨e,c,r,hd⟩ := jSkim.exists'
    rw [hd]
    exact (keep_underlyingsTo a _ _ (fun e => hwA.ne_tok (Core.Address.toNat_injective _ _
      (e.trans (congrArg Core.Address.toNat hwA.tok_eq))))).trans (keep_withJ _ e c r)
  have hwD := hwA.of_keep hdKeep
  have hAddrC : (d.enterHop d.thisAddress strat).readAddrSlot 205 = d.thisAddress :=
    (enteredAddr d d.thisAddress strat 205).trans hwD.strat_cdo
  have hAddrU : (d.enterHop d.thisAddress strat).readAddrSlot 204 = tok :=
    (enteredAddr d d.thisAddress strat 204).trans hwD.strat_tok
  have hAddrS : (d.enterHop d.thisAddress strat).thisAddress = strat := rfl
  have hrefR : RefinesPareto ctx ((d.enterHop d.thisAddress strat).readAddrSlot 205)
      (d.enterHop d.thisAddress strat).thisAddress ((d.enterHop d.thisAddress strat).readAddrSlot 204) := by
    rw [hAddrC,hAddrU,hAddrS,hthisD]
    exact href
  have hp := finalizeDefaultRecovery_success hrefR
    (by simpa only [hAddrS,hAddrC] using hk.2.this_ne_strat.symm)
    (by simpa only [hAddrS,hAddrU] using
      fun e => hw.strat_ne_tok (Core.Address.toNat_injective _ _ e)) hz
  simp only [IdleCDOEpochVariant.fee,IdleCDOEpochVariant.managementFee,
    IdleCDOEpochVariant.pendingManagementFees,
    IdleCDOEpochVariant.unclaimedFees,IdleCDOEpochVariant.latestHarvestBlock,
    IdleCDOEpochVariant.lastNAVAA,IdleCDOEpochVariant.lastNAVBB,IdleCDOEpochVariant.strategyToken,
    IdleCDOEpochVariant.expectedEpochInterest,IdleCDOEpochVariant.pendingWithdrawFees,
    IdleCDOEpochVariant.allowAAWithdrawRequest,IdleCDOEpochVariant.allowBBWithdrawRequest,
    IdleCDOEpochVariant.allowInstantWithdraw,IdleCDOEpochVariant.disableInstantWithdraw,
    IdleCDOEpochVariant.epochDuration,IdleCDOEpochVariant.epochEndDate] at h
  default_set
  default_set
  default_set
  default_set
  peel now qtime htime
  obtain ⟨hv,hqt⟩ := blockTimestamp_inv htime
  subst qtime
  subst now
  default_set
  default_set
  peel strategyToken qr hsToken
  obtain ⟨hv,hqr⟩ := getStorageAddr_inv hsToken
  subst qr
  have hsTok : strategyToken = strat := by
    rw [hv]
    simp only [readAddrSlot_writeSlot]
    rw [hr.1.addr_eq,hk.1.addr_eq,hc.1.addr_eq]
    exact hw.stratTok_eq
  clear hv
  subst strategyToken
  peel balance p hbalance
  have hb0 := accounting_strategyBalance_value (strat := strat) (tok := tok) href (h := hbalance)
  have hb := hb0 (by simpa [ContractState.writeSlot,ContractState.withStorageWords] using hr.2.this_ne_strat)
    hw.strat_ne_tok
  obtain ⟨hval,c,r,hpstate⟩ := hb
  subst p
  have hv : balance = m.storageWords (.scoped strat.toNat (.map 101 m.thisAddress)) := by
    simpa [ContractState.writeSlot,ContractState.withStorageWords] using hval
  clear hval
  subst balance
  peel navAA qnav hnav
  have hSeedBound := checkedSub_bound (subU_success.mp hnav).1
  claims_prim hnav
  default_set
  peel forced f hForce
  change IdleCDOEpochVariant._forceUpdateAccounting ctx
    (withJ (defaultAccountingSeed m strat bbNAV) m.events c r) = .success forced f at hForce
  have hSeedI : StepsCdo.CdoInv strat tok (withJ (defaultAccountingSeed m strat bbNAV) m.events c r) := by
    repeat' (first | exact hr.2 | apply cdoInv_withCallsRd | (apply cdoInv_writeSlot; on_goal 1 => decide))
  have hForceFrame := hoare_result (_forceUpdateAccounting_frame strat tok ctx) hForce hSeedI
  have hj0 := forceAccounting_success href (h := hForce)
  have hj := hj0 hSeedI.this_ne_strat hSeedI.this_ne_tok hw.strat_ne_tok
    (by simp only [withJ_readAddrSlot,defaultAccountingSeed,readAddrSlot_writeSlot];
        rw [hr.1.addr_eq,hk.1.addr_eq,hc.1.addr_eq]; exact hw.stratTok_eq)
    (by simp only [withJ_readAddrSlot,defaultAccountingSeed,readAddrSlot_writeSlot];
        rw [hr.1.addr_eq,hk.1.addr_eq,hc.1.addr_eq]; exact hw.tok_eq)
  rw [forcedAccountingState_withJ] at hj
  have jForce := hj.of_withJ
  default_set
  default_set
  default_set
  default_set
  default_set
  default_set
  default_set
  default_set
  change IdleCDOEpochVariant._setScaledApr ctx 0 (defaultEpochTail f) = .success u t at h
  have jApr := setScaledApr_zero_success (h := h)
    (by simpa [defaultEpochTail,ContractState.writeSlot,ContractState.withStorageWords] using hForceFrame.2.this_ne_strat)
    (by simpa [defaultEpochTail,readAddrSlot_writeSlot,StepsCdo.strategySlot,IdleCDOEpochVariant.strategy]
      using hForceFrame.2.strat_eq)
    (by simp [defaultEpochTail,ContractState.readSlot,ContractState.storage,
      ContractState.writeSlot,ContractState.withStorageWords])
  have jTail : Jrnl (defaultEpochTail (forcedAccountingState (defaultAccountingSeed m strat bbNAV) strat tok))
      (defaultEpochTail f) := by
    exact ((((((((jForce.write 289 0).write 294 0).write 1286001 1).write 1286002 1).write
      296 1).write 1296001 1).write 287 0).write 290 0)
  obtain ⟨e1,c1,r1,heTail⟩ := jTail.exists'
  rw [heTail,defaultAprState_withJ] at jApr
  refine ⟨a,d,z,bbNAV,jAuth,jSkim,hp,?_,?_⟩
  · simpa only [← hm] using hSeedBound
  · simpa only [← hm] using jApr.of_withJ


-- Named CDO NAV and price projections of the full finalizer summary.
theorem skimState_this (s : ContractState) (tok : Address) :
    (skimState s tok).thisAddress = s.thisAddress := by
  unfold skimState underlyingsToState
  split <;> rfl

private theorem uaPostSplit_this (s : ContractState) (strat tok : Address) :
    (uaPostSplit s strat tok).thisAddress = s.thisAddress := by
  unfold uaPostSplit uaFullSplitState uaNavState uaFeeState managementAccruedState
  split_ifs <;> rfl

private theorem uaPostSplit_nav222 (s : ContractState) (strat tok : Address) :
    (uaPostSplit s strat tok).storageWords (.slot 222) = uaNewNavAA s strat tok := by
  unfold uaPostSplit uaFullSplitState uaNavState
  split_ifs <;>
    simp [trancheAPRSplitRatioSlot, IdleCDOCreditVault.trancheAPRSplitRatio,
      pendingManagementFeesSlot, IdleCDOCreditVault.pendingManagementFees,
      lastNAVAASlot, lastNAVBBSlot, IdleCDOCreditVault.lastNAVAA, IdleCDOCreditVault.lastNAVBB,
      ContractState.writeSlot, ContractState.withStorageWords]

private theorem uaPostSplit_nav223 (s : ContractState) (strat tok : Address) :
    (uaPostSplit s strat tok).storageWords (.slot 223) = uaNewNavBB s strat tok := by
  unfold uaPostSplit uaFullSplitState uaNavState
  split_ifs <;>
    simp [trancheAPRSplitRatioSlot, IdleCDOCreditVault.trancheAPRSplitRatio,
      pendingManagementFeesSlot, IdleCDOCreditVault.pendingManagementFees,
      lastNAVAASlot, lastNAVBBSlot, IdleCDOCreditVault.lastNAVAA, IdleCDOCreditVault.lastNAVBB,
      ContractState.writeSlot, ContractState.withStorageWords]

private theorem uaPostSplit_scoped (s : ContractState) (strat tok : Address) (c : Nat) (k : StorageKey) :
    (uaPostSplit s strat tok).storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
  unfold uaPostSplit uaFullSplitState uaNavState uaFeeState managementAccruedState
  split_ifs <;> simp [ContractState.writeSlot, ContractState.withStorageWords]

theorem forcedAccountingState_this (s : ContractState) (strat tok : Address) :
    (forcedAccountingState s strat tok).thisAddress = s.thisAddress := by
  unfold forcedAccountingState updateAccountingState sdEpoch
  dsimp only
  split_ifs <;> simp [ContractState.writeSlot, uaPostSplit_this, uaNavState, uaFeeState, managementAccruedState]

theorem forcedAccountingState_readNAV (s : ContractState) (strat tok : Address) :
    let q := s.writeSlot 1211023 1
    (forcedAccountingState s strat tok).readSlot 222 = uaNewNavAA q strat tok ∧
    (forcedAccountingState s strat tok).readSlot 223 = uaNewNavBB q strat tok ∧
    (forcedAccountingState s strat tok).readSlot 220 =
      (if uaShutdown q strat tok && uaNav q strat tok == 0 then 0 else (uaAA q strat tok).1) ∧
    (forcedAccountingState s strat tok).readSlot 221 = (uaBB q strat tok).1 := by
  dsimp only
  unfold forcedAccountingState updateAccountingState uaNavState sdEpoch
  dsimp only
  split_ifs <;>
    simp [uaPostSplit_nav222, uaPostSplit_nav223,
      pendingManagementFeesSlot, IdleCDOCreditVault.pendingManagementFees,
      skipDefaultCheckSlot, pausedSlot, allowBBWithdrawRequestSlot, lastNAVAASlot, lastNAVBBSlot,
      priceAASlot, priceBBSlot, IdleCDOCreditVault.skipDefaultCheck,
      IdleCDOCreditVault.lastNAVAA, IdleCDOCreditVault.lastNAVBB, IdleCDOCreditVault.priceAA,
      IdleCDOCreditVault.priceBB, IdleCDOEpochVariant.allowBBWithdrawRequest,
      ContractState.readSlot, ContractState.storage, ContractState.writeSlot, ContractState.withStorageWords]

theorem defaultEpochTail_accounting (s : ContractState) (n : Nat)
    (hkeep : n = 222 ∨ n = 223 ∨ n = 220 ∨ n = 221) :
    (defaultEpochTail s).readSlot n = s.readSlot n := by
  rcases hkeep with rfl | rfl | rfl | rfl <;>
    simp [defaultEpochTail,ContractState.readSlot,ContractState.storage,
      ContractState.writeSlot,ContractState.withStorageWords]

set_option maxHeartbeats 2000000 in
theorem cdoFinalizePost_accounting {s t : ContractState} {strat tok : Address} {amount : Uint256} {source : Address}
    (hne : s.thisAddress ≠ strat) (hp : CdoFinalizePost s t strat tok amount source) :
    ∃ a d z : ContractState, ∃ bb : Uint256,
      Jrnl s a ∧ Jrnl (skimState a tok) d ∧
      RecoveryFinalPost (d.enterHop d.thisAddress strat) z source amount bb ∧
      let m := d.exitHop z d.thisAddress strat
      let q := (defaultAccountingSeed m strat bb).writeSlot 1211023 1
      t.readSlot IdleCDOEpochVariant.lastNAVAA.slot = uaNewNavAA q strat tok ∧
      t.readSlot IdleCDOEpochVariant.lastNAVBB.slot = uaNewNavBB q strat tok ∧
      t.readSlot IdleCDOEpochVariant.priceAA.slot =
        (if uaShutdown q strat tok && uaNav q strat tok == 0 then 0 else (uaAA q strat tok).1) ∧
      t.readSlot IdleCDOEpochVariant.priceBB.slot = (uaBB q strat tok).1 := by
  obtain ⟨a,d,z,bb,ja,jd,hr,hBound,hfinal⟩ := hp
  try dsimp only at hfinal
  refine ⟨a,d,z,bb,ja,jd,hr,?_⟩
  dsimp only
  simp only [IdleCDOEpochVariant.lastNAVAA,IdleCDOEpochVariant.lastNAVBB,
    IdleCDOEpochVariant.priceAA,IdleCDOEpochVariant.priceBB]
  have ha := congrArg ContractState.thisAddress ja
  change a.thisAddress = s.thisAddress at ha
  have hd0 := congrArg ContractState.thisAddress jd
  change d.thisAddress = (skimState a tok).thisAddress at hd0
  have hd := hd0.trans ((skimState_this a tok).trans ha)
  let m := d.exitHop z d.thisAddress strat
  have hm : m.thisAddress = d.thisAddress := rfl
  generalize hSeed : defaultAccountingSeed m strat bb = seed at hfinal ⊢
  generalize hF : forcedAccountingState seed strat tok = f at hfinal
  generalize hTail : defaultEpochTail f = tail at hfinal
  generalize hApr : defaultAprState tail strat = out at hfinal
  have hSeedThis : seed.thisAddress = s.thisAddress := by
    rw [← hSeed]
    exact hm.trans hd
  have hf0 := forcedAccountingState_this seed strat tok
  rw [hF] at hf0
  have hf := hf0.trans hSeedThis
  have hnTail : tail.thisAddress ≠ strat := by
    have he : tail.thisAddress = f.thisAddress := by rw [← hTail]; rfl
    rw [he,hf]
    exact hne
  have ht := fun n => congrArg (fun st : ContractState => st.readSlot n) hfinal
  have he : ∀ n, (n = 222 ∨ n = 223 ∨ n = 220 ∨ n = 221) → t.readSlot n = f.readSlot n := by
    intro n hk
    have ht' := ht n
    change t.readSlot n = out.readSlot n at ht'
    have hAprRead := defaultAprState_readSlot (s := tail) (strat := strat) hnTail n
    rw [hApr] at hAprRead
    have hTailRead := defaultEpochTail_accounting f n hk
    rw [hTail] at hTailRead
    exact ht'.trans (hAprRead.trans hTailRead)
  have hv := forcedAccountingState_readNAV seed strat tok
  dsimp only at hv
  rw [hF] at hv
  exact ⟨(he 222 (Or.inl rfl)).trans hv.1,
    (he 223 (Or.inr (Or.inl rfl))).trans hv.2.1,
    (he 220 (Or.inr (Or.inr (Or.inl rfl)))).trans hv.2.2.1,
    (he 221 (Or.inr (Or.inr (Or.inr rfl)))).trans hv.2.2.2⟩

/-- Exact NAV and price values relative to the successful execution's
post-skim/post-recovery accounting seed `q`. The witnesses specify the
intermediate worlds through journals, `skimState`, and `RecoveryFinalPost`.
The equations use main's generated-accounting summary at that seed. -/
theorem finalizeDefault_accounting {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {amount : Uint256} {source : Address} {u : Unit}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StepsCdo.CdoInv strat tok s)
    (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success u t) :
    ∃ a d z : ContractState, ∃ bbNAV : Uint256,
      Jrnl s a ∧ Jrnl (skimState a tok) d ∧
      RecoveryFinalPost (d.enterHop d.thisAddress strat) z source amount bbNAV ∧
      let m := d.exitHop z d.thisAddress strat
      let q := (defaultAccountingSeed m strat bbNAV).writeSlot 1211023 1
      t.readSlot IdleCDOEpochVariant.lastNAVAA.slot = uaNewNavAA q strat tok ∧
      t.readSlot IdleCDOEpochVariant.lastNAVBB.slot = uaNewNavBB q strat tok ∧
      t.readSlot IdleCDOEpochVariant.priceAA.slot =
        (if uaShutdown q strat tok && uaNav q strat tok == 0 then 0 else (uaAA q strat tok).1) ∧
      t.readSlot IdleCDOEpochVariant.priceBB.slot = (uaBB q strat tok).1 :=
  cdoFinalizePost_accounting hI.this_ne_strat (finalizeDefault_success href hI hw h)

set_option maxHeartbeats 2000000 in
theorem forcedAccountingState_scoped (s : ContractState) (strat tok : Address) (c : Nat) (k : StorageKey) :
    (forcedAccountingState s strat tok).storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
  unfold forcedAccountingState updateAccountingState uaNavState uaFeeState managementAccruedState sdEpoch
  dsimp only
  split_ifs <;> simp [uaPostSplit_scoped, ContractState.writeSlot, ContractState.withStorageWords]

theorem defaultAccountingSeed_scoped (s : ContractState) (strat : Address) (bb : Uint256) (c : Nat) (k : StorageKey) :
    (defaultAccountingSeed s strat bb).storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
  simp [defaultAccountingSeed,ContractState.writeSlot,ContractState.withStorageWords]

theorem defaultEpochTail_scoped (s : ContractState) (c : Nat) (k : StorageKey) :
    (defaultEpochTail s).storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
  simp [defaultEpochTail,ContractState.writeSlot,ContractState.withStorageWords]

theorem defaultAprState_ubal {s : ContractState} {strat tok : Address} (a : Address)
    (hUS : tok.toNat ≠ strat.toNat) (hUC : tok.toNat ≠ s.thisAddress.toNat) :
    ubal (defaultAprState s strat) tok a = ubal s tok a := by
  simp [defaultAprState,hopEffect,ubal,ContractState.exitHop,ContractState.enterHop,
    ContractState.switchSlotWorld,ContractState.withStorageWords,ContractState.writeSlot,
    StorageKey.isPlainNonSlot,hUS,hUC,Ne.symm hUS,Ne.symm hUC]

theorem enterHop_foreign_ubal {s : ContractState} {strat tok : Address} (a : Address)
    (hUS : tok.toNat ≠ strat.toNat) (hUC : tok.toNat ≠ s.thisAddress.toNat) :
    ubal (s.enterHop s.thisAddress strat) tok a = ubal s tok a := by
  simp [ubal,ContractState.enterHop,ContractState.switchSlotWorld,
    ContractState.withStorageWords,StorageKey.isPlainNonSlot,hUS,hUC,Ne.symm hUS,Ne.symm hUC]

theorem exitHop_foreign_ubal {s z : ContractState} {strat tok : Address} (a : Address)
    (hUS : tok.toNat ≠ strat.toNat) (hUC : tok.toNat ≠ s.thisAddress.toNat) :
    ubal (s.exitHop z s.thisAddress strat) tok a = ubal z tok a := by
  simp [ubal,ContractState.exitHop,ContractState.switchSlotWorld,
    ContractState.withStorageWords,StorageKey.isPlainNonSlot,hUS,hUC,Ne.symm hUS,Ne.symm hUC]

set_option maxHeartbeats 2000000 in
theorem cdoFinalizePost_balances {s t : ContractState} {strat tok aa bb : Address}
    {amount : Uint256} {source : Address}
    (hw : CdoWired strat tok aa bb s) (hp : CdoFinalizePost s t strat tok amount source) :
    ∃ a d z : ContractState, ∃ bbNAV : Uint256,
      Jrnl s a ∧ Jrnl (skimState a tok) d ∧
      RecoveryFinalPost (d.enterHop d.thisAddress strat) z source amount bbNAV ∧
      ∀ user, ubal t tok user = xferMap (ubal d tok) source strat amount user := by
  obtain ⟨a,d,z,bbNAV,ja,jd,hr,hBound,hfinal⟩ := hp
  refine ⟨a,d,z,bbNAV,ja,jd,hr,?_⟩
  have hwA : CdoWired strat tok aa bb a := by
    obtain ⟨e,c,r,ha⟩ := ja.exists'
    rw [ha]; exact hw.withJ'
  have hdKeep : AddrKeep a d := by
    obtain ⟨e,c,r,hd⟩ := jd.exists'
    rw [hd]
    exact (keep_underlyingsTo a _ _ (fun e => hwA.ne_tok (Core.Address.toNat_injective _ _
      (e.trans (congrArg Core.Address.toNat hwA.tok_eq))))).trans (keep_withJ _ e c r)
  have hwD := hwA.of_keep hdKeep
  have hUS : tok.toNat ≠ strat.toNat := fun he => hw.strat_ne_tok (Core.Address.toNat_injective _ _ he.symm)
  have hUC : tok.toNat ≠ d.thisAddress.toNat := fun he => hwD.ne_tok (Core.Address.toNat_injective _ _ he.symm)
  have hu : (d.enterHop d.thisAddress strat).readAddrSlot 204 = tok := by
    rw [enteredAddr]; exact hwD.strat_tok
  have hb := fun user => recoveryFinalPost_balances hr user
  simp only [hu] at hb
  have hEntered : ∀ user, ubal (d.enterHop d.thisAddress strat) tok user = ubal d tok user :=
    fun user => enterHop_foreign_ubal user hUS hUC
  have hMaps : ubal (d.enterHop d.thisAddress strat) tok = ubal d tok := funext hEntered
  rw [hMaps] at hb
  change ∀ user, ubal z tok user = xferMap (ubal d tok) source strat amount user at hb
  try dsimp only at hfinal
  let m := d.exitHop z d.thisAddress strat
  generalize hSeed : defaultAccountingSeed m strat bbNAV = seed at hfinal
  generalize hF : forcedAccountingState seed strat tok = f at hfinal
  generalize hTail : defaultEpochTail f = tail at hfinal
  generalize hApr : defaultAprState tail strat = out at hfinal
  have hfThis : f.thisAddress = d.thisAddress := by
    rw [← hF,forcedAccountingState_this,← hSeed]; rfl
  have hTailThis : tail.thisAddress = d.thisAddress := by rw [← hTail]; exact hfThis
  intro user
  have ht := congrArg (fun st : ContractState => ubal st tok user) hfinal
  change ubal t tok user = ubal out tok user at ht
  have hAprBal := defaultAprState_ubal (s := tail) user hUS (by rw [hTailThis]; exact hUC)
  rw [hApr] at hAprBal
  have hTailBal := defaultEpochTail_scoped f tok.toNat (.map 0 user)
  rw [hTail] at hTailBal
  have hFBal := forcedAccountingState_scoped seed strat tok tok.toNat (.map 0 user)
  rw [hF] at hFBal
  have hSeedBal := defaultAccountingSeed_scoped m strat bbNAV tok.toNat (.map 0 user)
  rw [hSeed] at hSeedBal
  exact ht.trans (hAprBal.trans (hTailBal.trans (hFBal.trans (hSeedBal.trans
    ((exitHop_foreign_ubal user hUS hUC).trans (hb user))))))

theorem finalizeDefault_balances {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {amount : Uint256} {source : Address} {u : Unit}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StepsCdo.CdoInv strat tok s)
    (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success u t) :
    ∃ a d z : ContractState, ∃ bbNAV : Uint256,
      Jrnl s a ∧ Jrnl (skimState a tok) d ∧
      RecoveryFinalPost (d.enterHop d.thisAddress strat) z source amount bbNAV ∧
      ∀ user, ubal t tok user = xferMap (ubal d tok) source strat amount user :=
  cdoFinalizePost_balances hw (finalizeDefault_success href hI hw h)

/-- The BB NAV returned by recovery fits the strategy-token balance at the
actual post-skim, post-recovery seed. This is the generated checked subtraction. -/
theorem finalizeDefault_seedBound {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {amount : Uint256} {source : Address} {u : Unit}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StepsCdo.CdoInv strat tok s)
    (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success u t) :
    ∃ a d z : ContractState, ∃ bbNAV : Uint256,
      Jrnl s a ∧ Jrnl (skimState a tok) d ∧
      RecoveryFinalPost (d.enterHop d.thisAddress strat) z source amount bbNAV ∧
      let m := d.exitHop z d.thisAddress strat
      bbNAV ≤ m.storageWords (.scoped strat.toNat (.map 101 m.thisAddress)) := by
  obtain ⟨a,d,z,b,jA,jD,hR,hB,_⟩ := finalizeDefault_success href hI hw h
  exact ⟨a,d,z,b,jA,jD,hR,hB⟩

/-! Concrete public-entry witnesses. The CDO invariant and wiring describe
one deployed CDO world. Strategy entry points execute in that world's native
strategy-hop view, with the CDO as sender. Each call starts from the same
pre-state independently. Both claims pay one word; each finalizer collects one
word from a nonzero source with allowance one and nonzero total basis. -/
def publicWitnessState : ContractState :=
  { storageArray := fun _ => []
    msgValue := 0
    blockTimestamp := 0
    knownAddresses := fun _ => Core.FiniteAddressSet.empty
    thisAddress := Core.Address.ofNat 4
    sender := Core.Address.ofNat 1
    storageWords := fun k =>
      if k = .addr 212 then 2
      else if k = .addr 213 then 2
      else if k = .addr 207 then 3
      else if k = .addr 214 then 5
      else if k = .addr 215 then 6
      else if k = .addr 228 then 7
      else if k = .addr 101 then 1
      else if k = .slot 1296002 then 1
      else if k = .scoped 2 (.addr 203) then 3
      else if k = .scoped 2 (.addr 204) then 3
      else if k = .scoped 2 (.addr 205) then 4
      else if k = .contractSlot 2 231 then 1
      else if k = .contractSlot 2 103 then 2
      else if k = .scoped 2 (.map 101 (Core.Address.ofNat 1)) then 1
      else if k = .scoped 2 (.map 101 (Core.Address.ofNat 4)) then 1
      else if k = .scoped 2 (.map 209 (Core.Address.ofNat 1)) then 1
      else if k = .scoped 2 (.map 210 (Core.Address.ofNat 1)) then 1
      else if k = .contractSlot 3 2 then 2
      else if k = .scoped 3 (.map 0 (Core.Address.ofNat 2)) then 1
      else if k = .scoped 3 (.map 0 (Core.Address.ofNat 1)) then 1
      else if k = .scoped 3 (.map2 1 (Core.Address.ofNat 1) (Core.Address.ofNat 2)) then 1
      else 0 }

abbrev publicWitnessCtx := Links.paretoCtx (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3)
abbrev publicWitnessStrategy := publicWitnessState.enterHop publicWitnessState.thisAddress (Core.Address.ofNat 2)

def ResultValue {α : Type} (r : ContractResult α) (v : α) : Prop :=
  match r with
  | .success w _ => w = v
  | .revert _ _ => False

instance resultValueDecidable {α : Type} [DecidableEq α] (r : ContractResult α) (v : α) :
    Decidable (ResultValue r v) :=
  match r with
  | .success w _ => inferInstanceAs (Decidable (w = v))
  | .revert _ _ => inferInstanceAs (Decidable False)

theorem resultValue_success {α : Type} {r : ContractResult α} {v : α}
    (h : ResultValue r v) : ∃ t, r = .success v t := by
  cases r with
  | success w t => obtain rfl := h; exact ⟨t,rfl⟩
  | «revert» msg t => exact False.elim h

theorem publicWitness_refines : RefinesPareto publicWitnessCtx
    (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3) :=
  pareto_refines (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3)

theorem publicWitness_cdoInv : StepsCdo.CdoInv (Core.Address.ofNat 2) (Core.Address.ofNat 3) publicWitnessState := by
  constructor
  · rfl
  · rfl
  · decide
  · decide
  · decide
  · constructor <;> decide
  · rfl

theorem publicWitness_cdoWired : CdoWired (Core.Address.ofNat 2) (Core.Address.ofNat 3)
    (Core.Address.ofNat 5) (Core.Address.ofNat 6) publicWitnessState := by
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · rfl
  · rfl
  · decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem claimWithdrawRequest_nonvacuous : ∃ t : ContractState,
    RefinesPareto publicWitnessCtx (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3) ∧
    StepsCdo.CdoInv (Core.Address.ofNat 2) (Core.Address.ofNat 3) publicWitnessState ∧
    CdoWired (Core.Address.ofNat 2) (Core.Address.ofNat 3) (Core.Address.ofNat 5) (Core.Address.ofNat 6) publicWitnessState ∧
    IdleCreditVault.claimWithdrawRequest publicWitnessCtx (Core.Address.ofNat 1) publicWitnessStrategy = .success 1 t := by
  have hExec : ∃ t, IdleCreditVault.claimWithdrawRequest publicWitnessCtx (Core.Address.ofNat 1) publicWitnessStrategy = .success 1 t := by
    apply resultValue_success
    decide +kernel
  obtain ⟨t,ht⟩ := hExec
  exact ⟨t,publicWitness_refines,publicWitness_cdoInv,publicWitness_cdoWired,ht⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem claimInstantWithdrawRequest_nonvacuous : ∃ t : ContractState,
    RefinesPareto publicWitnessCtx (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3) ∧
    StepsCdo.CdoInv (Core.Address.ofNat 2) (Core.Address.ofNat 3) publicWitnessState ∧
    CdoWired (Core.Address.ofNat 2) (Core.Address.ofNat 3) (Core.Address.ofNat 5) (Core.Address.ofNat 6) publicWitnessState ∧
    IdleCreditVault.claimInstantWithdrawRequest publicWitnessCtx (Core.Address.ofNat 1) publicWitnessStrategy = .success () t := by
  have hExec : ∃ t, IdleCreditVault.claimInstantWithdrawRequest publicWitnessCtx (Core.Address.ofNat 1) publicWitnessStrategy = .success () t := by
    apply resultValue_success
    decide +kernel
  obtain ⟨t,ht⟩ := hExec
  exact ⟨t,publicWitness_refines,publicWitness_cdoInv,publicWitness_cdoWired,ht⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem finalizeDefaultRecovery_nonvacuous : ∃ t : ContractState,
    RefinesPareto publicWitnessCtx (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3) ∧
    StepsCdo.CdoInv (Core.Address.ofNat 2) (Core.Address.ofNat 3) publicWitnessState ∧
    CdoWired (Core.Address.ofNat 2) (Core.Address.ofNat 3) (Core.Address.ofNat 5) (Core.Address.ofNat 6) publicWitnessState ∧
    IdleCreditVault.finalizeDefaultRecovery publicWitnessCtx 1 (Core.Address.ofNat 1) publicWitnessStrategy = .success 0 t := by
  have hExec : ∃ t, IdleCreditVault.finalizeDefaultRecovery publicWitnessCtx 1 (Core.Address.ofNat 1) publicWitnessStrategy = .success 0 t := by
    apply resultValue_success
    decide +kernel
  obtain ⟨t,ht⟩ := hExec
  exact ⟨t,publicWitness_refines,publicWitness_cdoInv,publicWitness_cdoWired,ht⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem finalizeDefault_nonvacuous : ∃ t : ContractState,
    RefinesPareto publicWitnessCtx (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3) ∧
    StepsCdo.CdoInv (Core.Address.ofNat 2) (Core.Address.ofNat 3) publicWitnessState ∧
    CdoWired (Core.Address.ofNat 2) (Core.Address.ofNat 3) (Core.Address.ofNat 5) (Core.Address.ofNat 6) publicWitnessState ∧
    IdleCDOEpochVariant.finalizeDefault publicWitnessCtx 1 (Core.Address.ofNat 1) publicWitnessState = .success () t := by
  have hExec : ∃ t, IdleCDOEpochVariant.finalizeDefault publicWitnessCtx 1 (Core.Address.ofNat 1) publicWitnessState = .success () t := by
    apply resultValue_success
    decide +kernel
  obtain ⟨t,ht⟩ := hExec
  exact ⟨t,publicWitness_refines,publicWitness_cdoInv,publicWitness_cdoWired,ht⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
