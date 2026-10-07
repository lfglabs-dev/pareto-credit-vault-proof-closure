import ParetoCreditVault.Audit.Verity.Source.InvInterface
import ParetoCreditVault.Audit.Verity.Source.Steps.Claims
import ParetoCreditVault.Audit.Verity.Source.InvClaimsFrame
import ParetoCreditVault.Audit.Verity.Source.InvClaimsWitness
import ParetoCreditVault.Audit.Verity.Source.InvClaimsDefaultWitness
import ParetoCreditVault.Audit.Verity.Source.InvariantClosureInstantClaims
import ParetoCreditVault.Audit.Verity.Source.Claim1
import ParetoCreditVault.Audit.Spec.Predicates
import ParetoCreditVault.Audit.Spec.ClaimArithmetic

/-!
# G-4 / CLAIM-1 (and named variant `CLAIM-1-SINGLE-USE-RESERVE-BACKED`)

Proves Guarantee `CLAIM-1` (under `A-INV-FACTS`, `RefinesPareto`, and `A2` / `ERC20Standard`)
for both `claimWithdrawRequest` and `claimInstantWithdrawRequest` at both the strategy
entrypoint (`IdleCreditVault.claimWithdrawRequest`, `IdleCreditVault.claimInstantWithdrawRequest`)
and the CDO entrypoint (`IdleCDOEpochVariant.claimWithdrawRequest`,
`IdleCDOEpochVariant.claimInstantWithdrawRequest`):

1. **(a) Single-use receipt clearing and second-call idempotence (`0` underlying transferred)**:
   - Normal claims (`claimWithdrawRequest`):
     - In the non-post-default branch (`slot 225 = 0 ∨ postDefaultRequests[user] = 0`):
       clears `unclaimedWithdrawals[user] = 0` (slot 209), `usersFirstUnclaimedEpoch[user] = 0` (slot 215),
       `userWithdrawals[user][defaultEpoch] = 0` (slot 226 at `slot 224` when `slot 225 ≠ 0`),
       `userWithdrawals[user][lossEpoch] = 0` (slot 226 at loss epoch when `lossPrice ≠ 0`),
       and if `apr0InEpoch` at the defaulted or loss epoch (or settled with nonzero funded principal/interest),
       `apr0Principal[user] = 0` (slot 219 offset 0) and `apr0Epoch[user] = 0` (slot 219 offset 1);
     - In the post-default branch (`slot 225 ≠ 0 ∧ postDefaultRequests[user] ≠ 0`):
       clears `postDefaultRequests[user] = 0` (slot 227);
     - A second immediate call (`claimWithdrawRequest` from the post-state `t`) transfers `0` underlying
       and leaves all underlying balances and `defaultRecoveryReserve` unchanged (`Spec.SingleUseClaims`).
   - Instant claims (`claimInstantWithdrawRequest`):
     - Clears `unclaimedInstantWithdrawals[user] = 0` (`instantWithdrawsRequests` slot 210 = 0),
       and when `slot 225 ≠ 0 ∧ slot 1225001 ≠ 0` (defaulted/finalized at recovery epoch),
       clears `instantWithdrawals[user][defaultEpoch] = 0` (slot 228 mapChain `[user.toNat, (s.readSlot 224).val] 0 = 0`);
     - A second immediate call (`claimInstantWithdrawRequest` from the post-state `t`) transfers `0`
       underlying and leaves all underlying balances and `defaultRecoveryReserve` unchanged (`Spec.SingleUseClaims`).

2. **(b) Cross-user frame (`other ≠ user`)**:
   - For any `other ≠ user`, `other`'s normal and instant receipts (`209`, `210`, `215`, `226`,
     `227`, `228`, `219`), strategy share balance (`101`), and underlying token balance (when
     `other ≠ strategy`) are unchanged across both `claimWithdrawRequest` and
     `claimInstantWithdrawRequest`.

3. **(c) Reserve sufficiency & preservation (`ReserveBound`)**:
   - Before the call, `InvFacts.reserve` gives `ReserveBound s` (`remainingReserve ≤ strategyUnderlyingBalance`).
   - Across the call, `defaultRecoveryReserve` (slot 222) decreases by the exact recovery payout
     (`withdrawRecoveryPayout` or `instantRecoveryPayout`), `pendingWithdrawals` (slot 211) decreases
     by `defaultedBasis` on the defaulted normal path, `collectedInstantWithdrawals` (slot 212) and
     `instantEpochWithdrawals[defaultEpoch]` (slot 229) decrease by `defaultInstantBasis` on the
     defaulted instant path, and the post-state satisfies `ReserveBound t`
     (`remainingReserve_after ≤ strategyUnderlyingBalance_after`), instantiating
     `Spec.RecoveryReserveConservation`.

4. **(d) Counterexample without `InvFacts.reserve`**:
   - Kernel-checked counterexamples on unconstrained states where `ReserveBound` is violated
     (`remainingReserve > strategyUnderlyingBalance`):
     - `unbacked_funded_claim_reverts_CE`: a funded claim with positive reserve exceeding
       the strategy's underlying balance reverts in `_transferFundedClaim` due to arithmetic
       underflow on `balance - defaultRecoveryReserve`.
     - `unbacked_reserve_post_violates_ReserveBound_CE`: an under-reserved state where a recovery
       claim succeeds still violates `ReserveBound` in the post-state.

5. **(e) Joint non-vacuity witnesses**:
   - Kernel-checked `∃ s t, InvFacts s ∧ ...` witnesses for both normal claims (non-defaulted,
     defaulted, and CDO entrypoint) and instant claims (strategy and CDO entrypoints) discharging
     all `InvFacts` fields via `closureInvD_facts_partial`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace ParetoCreditVault.Audit.Verity.Source.G4Claim

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Steps.Witness
open ParetoCreditVault.Audit.Verity.Source.ClaimCore
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.Invariant.InstantClaimClosure
open ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure
open ParetoCreditVault.Audit.Verity.Source.InvInterface

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-! ## Section 1: Strategy-Level Local Storage & Receipt Clearing (Part a) -/

/-- Local plain-key characterization for `FundedPost`. -/
theorem fundedPost_local {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : FundedPost ctx s t user amount) (k : StorageKey) (hplain : IsPlain k) :
    t.storageWords k = fundedWords s user k := by
  obtain ⟨_, m, hm, _, _, hp⟩ := hf.1
  have he : t.storageWords k = m.storageWords k := by
    rcases hp.1 with ⟨_, rfl⟩ | ⟨_, _, _, ht⟩
    · rfl
    · rcases hplain with hs | hn
      · rw [hs]; exact ht.hslot _
      · exact ht.hplain k hn
  exact he.trans (hm k)

/-- Local plain-key characterization for `LossAdjustedClaimPost`. -/
theorem lossAdjustedClaimPost_local {s t : ContractState} {user : Address} {amount : Uint256}
    (hl : LossAdjustedClaimPost s t user amount) (k : StorageKey) (hplain : IsPlain k) :
    t.storageWords k = lossBurnWords s user k := by
  obtain ⟨_, m, hm, _, _, hp⟩ := hl
  have he : t.storageWords k = m.storageWords k := by
    rcases hp.1 with ⟨_, rfl⟩ | ⟨_, _, _, ht⟩
    · rfl
    · rcases hplain with hs | hn
      · rw [hs]; exact ht.hslot _
      · exact ht.hplain k hn
  exact he.trans (hm k)

/-- `FundedPost` preserves `mapChain 226` at any user/epoch/offset because `fundedWords`
and `settledWords` only write slots 101, 103, 209, 215, 218, 219. -/
theorem fundedPost_preserves_226 {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : FundedPost ctx s t user amount) (u : Address) (ep : Uint256) (off : Nat) :
    t.readMapChain 226 [u.toNat, ep.val] off = s.readMapChain 226 [u.toNat, ep.val] off := by
  change t.storageWords (.mapChain 226 [u.toNat, ep.val] off) =
    s.storageWords (.mapChain 226 [u.toNat, ep.val] off)
  exact fundedPost_frame hf (.mapChain 226 [u.toNat, ep.val] off) (Or.inr rfl) (by simp [FundedKey])

/-- `FundedPost` always clears `withdrawsRequests[user]` (slot 209) and
`lastWithdrawRequest[user]` (slot 215), and when `fundedPrincipal ≠ 0 ∨ fundedInterest ≠ 0`
(or `settlesApr0`), clears `apr0Principal` (offset 0) and `apr0Epoch` (offset 1) in slot 219. -/
theorem fundedPost_receipts {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hf : FundedPost ctx s t user amount) :
    t.readMap 209 user = 0 ∧
    t.readMap 215 user = 0 ∧
    (fundedPrincipal s user ≠ 0 ∨ fundedInterest s user ≠ 0 ∨ settlesApr0 s user →
      t.readMapChain 219 [user.toNat] 0 = 0 ∧
      t.readMapChain 219 [user.toNat] 1 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · change t.storageWords (.map 209 user) = 0
    rw [fundedPost_local hf (.map 209 user) (Or.inr rfl)]
    simp [fundedWords]
  · change t.storageWords (.map 215 user) = 0
    rw [fundedPost_local hf (.map 215 user) (Or.inr rfl)]
    simp [fundedWords]
  · intro hact
    constructor <;> {
      change t.storageWords (.mapChain 219 [user.toNat] _) = 0
      rw [fundedPost_local hf _ (Or.inr rfl)]
      rcases hact with hfp | hfi | hset
      · simp [fundedWords, hfp]
      · simp [fundedWords, hfi]
      · simp [fundedWords, settledWords, hset]
    }

/-- `clearedWords` sets `mapChain 226 [user.toNat, epoch.val] 0` to `0` whenever
`epochClaimBasis s user epoch ≠ 0`, and leaves it at `epochReq` when `epochClaimBasis = 0`. -/
theorem clearedWords_226_eq_zero_or_req (s : ContractState) (user : Address)
    (epoch : Uint256) (clearApr0 : Bool) :
    clearedWords s user epoch clearApr0 (.mapChain 226 [user.toNat, epoch.val] 0) =
      if epochClaimBasis s user epoch = 0 then epochReq s user epoch else 0 := by
  simp [clearedWords]
  split_ifs <;> simp_all [epochReq]

/-- When `apr0InEpoch s user epoch` and `epochClaimBasis s user epoch ≠ 0`, `clearedWords` clears
`apr0Principal` (offset 0) and `apr0Epoch` (offset 1) in slot 219 to `0`. -/
theorem clearedWords_219_eq_zero (s : ContractState) (user : Address)
    (epoch : Uint256) (clearApr0 : Bool)
    (hb : epochClaimBasis s user epoch ≠ 0) (hapr : apr0InEpoch s user epoch) :
    clearedWords s user epoch clearApr0 (.mapChain 219 [user.toNat] 0) = 0 ∧
    clearedWords s user epoch clearApr0 (.mapChain 219 [user.toNat] 1) = 0 := by
  constructor <;> simp [clearedWords, hb, hapr]

/-- `DefaultedClaimPost` clears `userWithdrawals[user][defaultEpoch]` (slot 226 offset 0)
when `defaultedBasis s user ≠ 0`, subtracts `defaultedBasis s user` from `pendingWithdraws` (slot 211),
subtracts `aD` from `defaultRecoveryReserve` (slot 222), and clears `apr0Principal`/`apr0Epoch`
when `apr0InEpoch s user (s.readSlot 224)`. -/
theorem defaultedClaimPost_receipt_and_pending {s d : ContractState} {user : Address} {aD : Uint256}
    (hd : DefaultedClaimPost s d user aD) :
    d.readMapChain 226 [user.toNat, (s.readSlot 224).val] 0 =
      (if defaultedBasis s user = 0 then epochReq s user (s.readSlot 224) else 0) ∧
    d.readSlot 211 = s.readSlot 211 - defaultedBasis s user ∧
    d.readSlot 222 = s.readSlot 222 - aD ∧
    (defaultedBasis s user ≠ 0 → apr0InEpoch s user (s.readSlot 224) →
      d.readMapChain 219 [user.toNat] 0 = 0 ∧ d.readMapChain 219 [user.toNat] 1 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change d.storageWords (.mapChain 226 [user.toNat, (s.readSlot 224).val] 0) = _
    rw [defaultedClaimPost_local hd _ (Or.inr rfl)]
    simp [defaultedBurnWords, clearedWords, defaultedBasis]
    split_ifs <;> simp_all [epochReq]
  · change d.storageWords (.slot 211) = _
    rw [defaultedClaimPost_local hd (.slot 211) (Or.inl rfl)]
    simp [defaultedBurnWords, clearedWords, ContractState.readSlot, ContractState.storage]
    intro hz
    simp [hz, Core.Uint256.sub_zero]
  · change d.storageWords (.slot 222) = _
    rw [defaultedClaimPost_local hd (.slot 222) (Or.inl rfl)]
    simp
  · intro hne hapr
    have hc := clearedWords_219_eq_zero s user (s.readSlot 224) true hne hapr
    constructor
    · change d.storageWords (.mapChain 219 [user.toNat] 0) = 0
      rw [defaultedClaimPost_local hd _ (Or.inr rfl)]
      simp [defaultedBurnWords, hne, hc.1]
    · change d.storageWords (.mapChain 219 [user.toNat] 1) = 0
      rw [defaultedClaimPost_local hd _ (Or.inr rfl)]
      simp [defaultedBurnWords, hne, hc.2]

/-- `LossAdjustedClaimPost` clears `userWithdrawals[user][lossEpoch]` (slot 226 offset 0)
when `lossPrice d user ≠ 0` and `lossBasis d user ≠ 0`. -/
theorem lossAdjustedClaimPost_receipt {d l : ContractState} {user : Address} {aL : Uint256}
    (hl : LossAdjustedClaimPost d l user aL)
    (hprice : lossPrice d user ≠ 0) :
    l.readMapChain 226 [user.toNat, (lossEpoch d user).val] 0 =
      (if lossBasis d user = 0 then epochReq d user (lossEpoch d user) else 0) ∧
    (lossBasis d user ≠ 0 → apr0InEpoch d user (lossEpoch d user) →
      l.readMapChain 219 [user.toNat] 0 = 0 ∧ l.readMapChain 219 [user.toNat] 1 = 0) := by
  refine ⟨?_, ?_⟩
  · change l.storageWords (.mapChain 226 [user.toNat, (lossEpoch d user).val] 0) = _
    rw [lossAdjustedClaimPost_local hl _ (Or.inr rfl)]
    simp [lossBurnWords, hprice, clearedWords, lossBasis]
    split_ifs <;> simp_all [epochReq]
  · intro hne hapr
    have hc := clearedWords_219_eq_zero d user (lossEpoch d user) false hne hapr
    constructor
    · change l.storageWords (.mapChain 219 [user.toNat] 0) = 0
      rw [lossAdjustedClaimPost_local hl _ (Or.inr rfl)]
      simp [lossBurnWords, hprice, hne, hc.1]
    · change l.storageWords (.mapChain 219 [user.toNat] 1) = 0
      rw [lossAdjustedClaimPost_local hl _ (Or.inr rfl)]
      simp [lossBurnWords, hprice, hne, hc.2]

/-- Strategy-level normal claim receipt clearing (`CLAIM-1` part (a) for `IdleCreditVault.claimWithdrawRequest`):
On any successful call `IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t`:
1. Either it takes the post-default 1:1 branch (`s.readSlot 225 ≠ 0 ∧ s.readMap 227 user ≠ 0`),
   clearing `t.readMap 227 user = 0` (`postDefaultRequests[user] = 0`);
2. Or it takes the normal pipeline (`s.readSlot 225 = 0 ∨ s.readMap 227 user = 0`), in which:
   - `t.readMap 209 user = 0` (`unclaimedWithdrawals[user] = 0`),
   - `t.readMap 215 user = 0` (`usersFirstUnclaimedEpoch[user] = 0`),
   - `t.readMap 227 user = s.readMap 227 user`,
   - if `s.readSlot 225 ≠ 0` and `defaultedBasis s user ≠ 0`, the default-epoch receipt
     `t.readMapChain 226 [user.toNat, (s.readSlot 224).val] 0 = 0` is cleared and
     `t.readSlot 211 = s.readSlot 211 - defaultedBasis s user`. -/
theorem strategy_claimWithdrawRequest_clears_receipts
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
    (s.readSlot 225 ≠ 0 ∧ s.readMap 227 user ≠ 0 ∧ t.readMap 227 user = 0 ∧
      amount = s.readMap 227 user) ∨
    ((s.readSlot 225 = 0 ∨ s.readMap 227 user = 0) ∧
     t.readMap 209 user = 0 ∧
     t.readMap 215 user = 0 ∧
     t.readMap 227 user = s.readMap 227 user ∧
     (s.readSlot 225 ≠ 0 → defaultedBasis s user ≠ 0 →
       t.readMapChain 226 [user.toNat, (s.readSlot 224).val] 0 = 0 ∧
       t.readSlot 211 = s.readSlot 211 - defaultedBasis s user)) := by
  have hp := (claimWithdrawRequest_success hSU h).2
  rcases hp with ⟨h225, hne0, hpPost⟩ | ⟨d, l, aD, aL, aF, hd, hl, hf, hsum⟩
  · left
    have h227_ne : s.readMap 227 user ≠ 0 := by rw [← hpPost.1]; exact hne0
    have h227_clear : t.readMap 227 user = 0 := by
      change t.storageWords (.map 227 user) = 0
      rw [postDefaultClaimPost_local hpPost (.map 227 user) (Or.inr rfl)]
      simp [hne0, postDefaultBurnWords]
    exact ⟨h225, h227_ne, h227_clear, hpPost.1⟩
  · right
    have hrec := fundedPost_receipts hf
    have h227_pres : t.readMap 227 user = s.readMap 227 user := by
      change t.storageWords (.map 227 user) = s.storageWords (.map 227 user)
      have heD : d.storageWords (.map 227 user) = s.storageWords (.map 227 user) := by
        rcases hd with ⟨_, rfl, _⟩ | ⟨_, _, hdPost⟩
        · rfl
        · exact defaultedClaimPost_frame hdPost (.map 227 user) (Or.inr rfl) (by simp [DefaultedKey])
      exact (fundedPost_frame hf (.map 227 user) (Or.inr rfl) (by simp [FundedKey])).trans
        ((lossAdjustedClaimPost_frame hl (.map 227 user) (Or.inr rfl) (by simp [LossAdjustedKey])).trans heD)
    have hguard : s.readSlot 225 = 0 ∨ s.readMap 227 user = 0 := by
      rcases hd with ⟨h0, _, _⟩ | ⟨_, h0, _⟩
      · exact Or.inl h0
      · exact Or.inr h0
    refine ⟨hguard, hrec.1, hrec.2.1, h227_pres, ?_⟩
    intro h225 hbasis
    rcases hd with ⟨h0, _, _⟩ | ⟨_, _, hdPost⟩
    · exact absurd h0 h225
    · have hdp := defaultedClaimPost_receipt_and_pending hdPost
      have hd226 : d.readMapChain 226 [user.toNat, (s.readSlot 224).val] 0 = 0 := by
        rw [hdp.1, if_neg hbasis]
      have hl226 : l.readMapChain 226 [user.toNat, (s.readSlot 224).val] 0 = 0 := by
        change l.storageWords (.mapChain 226 [user.toNat, (s.readSlot 224).val] 0) = 0
        rw [lossAdjustedClaimPost_local hl _ (Or.inr rfl)]
        by_cases hlp : lossPrice d user = 0
        · simp [lossBurnWords, hlp]; exact hd226
        · simp only [lossBurnWords, hlp, ↓reduceIte]
          by_cases hlb : lossBasis d user = 0
          · have hcb : epochClaimBasis d user (lossEpoch d user) = 0 := hlb
            simp [hlb, clearedWords, hcb]
            exact hd226
          · have hcb : ¬ (epochClaimBasis d user (lossEpoch d user) = 0) := hlb
            simp only [hlb, ↓reduceIte, clearedWords, hcb]
            split_ifs <;> first | rfl | exact hd226 | contradiction
      have ht226 : t.readMapChain 226 [user.toNat, (s.readSlot 224).val] 0 = 0 := by
        rw [fundedPost_preserves_226 hf user (s.readSlot 224) 0]
        exact hl226
      have ht211 : t.readSlot 211 = s.readSlot 211 - defaultedBasis s user := by
        have hf211 : t.readSlot 211 = l.readSlot 211 :=
          fundedPost_frame hf (.slot 211) (Or.inl rfl) (by simp [FundedKey])
        have hl211 : l.readSlot 211 = d.readSlot 211 :=
          lossAdjustedClaimPost_frame hl (.slot 211) (Or.inl rfl) (by simp [LossAdjustedKey])
        rw [hf211, hl211, hdp.2.1]
      exact ⟨ht226, ht211⟩

/-- Strategy-level instant claim receipt & accounting clearing (`CLAIM-1` part (a) and (c)
for `IdleCreditVault.claimInstantWithdrawRequest`):
On any successful call `IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success () t`:
1. `t.readMap 210 user = 0` (`unclaimedInstantWithdrawals[user] = 0`);
2. When `s.readSlot 225 ≠ 0 ∧ s.readSlot 1225001 ≠ 0` (recovery finalized with instant recovery enabled):
   - `t.readMapChain 228 [user.toNat, (s.readSlot 224).val] 0 = 0` (`instantWithdrawals[user][defaultEpoch] = 0`),
   - `t.readSlot 212 = if defaultInstantBasis s user = 0 then s.readSlot 212 else if s.readSlot 212 ≤ defaultInstantBasis s user then 0 else s.readSlot 212 - defaultInstantBasis s user` (`pendingInstantWithdraws`),
   - `t.readMapUint 229 (s.readSlot 224) = if defaultInstantBasis s user = 0 then s.readMapUint 229 (s.readSlot 224) else s.readMapUint 229 (s.readSlot 224) - defaultInstantBasis s user` (`instantWithdrawClaimsByEpoch`). -/
theorem strategy_claimInstantWithdrawRequest_clears_receipts
    {ctx : Contracts.ExecutableCallContext} {user : Address} {u : Unit} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t) :
    t.readMap 210 user = 0 ∧
    (s.readSlot 225 ≠ 0 ∧ s.readSlot 1225001 ≠ 0 →
      t.readMapChain 228 [user.toNat, (s.readSlot 224).val] 0 = 0 ∧
      t.readSlot 212 =
        (if defaultInstantBasis s user = 0 then s.readSlot 212
         else if s.readSlot 212 ≤ defaultInstantBasis s user then 0
         else s.readSlot 212 - defaultInstantBasis s user) ∧
      t.readMapUint 229 (s.readSlot 224) =
        (if defaultInstantBasis s user = 0 then s.readMapUint 229 (s.readSlot 224)
         else s.readMapUint 229 (s.readSlot 224) - defaultInstantBasis s user)) := by
  refine ⟨claimInstantWithdrawRequest_receipt hSU h, ?_⟩
  intro ⟨h225, h1225⟩
  obtain ⟨_, d, hd, hf⟩ := claimInstantWithdrawRequest_success hSU h
  rcases hd with ⟨_, _, basis, hdPost⟩ | ⟨hskip, rfl⟩
  · have hf228 : t.storageWords (.mapChain 228 [user.toNat, (s.readSlot 224).val] 0) =
        d.storageWords (.mapChain 228 [user.toNat, (s.readSlot 224).val] 0) := by
      rw [instantFundedPost_local hf _ (Or.inr rfl)]
      simp [instantFundedWords]
    have hf212 : t.storageWords (.slot 212) = d.storageWords (.slot 212) := by
      rw [instantFundedPost_local hf _ (Or.inl rfl)]
      simp [instantFundedWords]
    have hf229 : t.storageWords (.mapUint 229 (s.readSlot 224)) =
        d.storageWords (.mapUint 229 (s.readSlot 224)) := by
      rw [instantFundedPost_local hf _ (Or.inr rfl)]
      simp [instantFundedWords]
    refine ⟨?_, ?_, ?_⟩
    · change t.storageWords (.mapChain 228 [user.toNat, (s.readSlot 224).val] 0) = 0
      rw [hf228, defaultInstantClaimPost_local hdPost _ (Or.inr rfl)]
      simp [defaultInstantBurnWords]
      intro hz
      exact hz
    · change t.storageWords (.slot 212) = _
      rw [hf212, defaultInstantClaimPost_local hdPost _ (Or.inl rfl)]
      simp [defaultInstantBurnWords, ContractState.readSlot, ContractState.storage]
    · change t.storageWords (.mapUint 229 (s.readSlot 224)) = _
      rw [hf229, defaultInstantClaimPost_local hdPost _ (Or.inr rfl)]
      simp [defaultInstantBurnWords, ContractState.readMapUint, ContractState.storageMapUint]
  · rcases hskip with h0 | h0
    · exact absurd h0 h225
    · exact absurd h0 h1225

/-! ## Section 2: Second Immediate Call Transfers Zero Underlying (Part a, Single-Use) -/

/-- Wiring preservation for `IdleCreditVault.claimInstantWithdrawRequest`. -/
theorem claimInstantWithdrawRequest_wiring
    {ctx : Contracts.ExecutableCallContext} {user : Address} {u : Unit} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t) :
    WiringFrame s t := by
  obtain ⟨_, d, hd, hf⟩ := claimInstantWithdrawRequest_success hSU h
  have wd : WiringFrame s d := by
    rcases hd with ⟨_, _, _, hdPost⟩ | ⟨_, rfl⟩
    · exact defaultInstantClaimPost_wiring hdPost
    · exact ⟨rfl, rfl, fun _ => rfl⟩
  exact WiringFrame.trans wd (instantFundedPost_wiring hf)

/-- Wiring preservation for `IdleCreditVault.claimWithdrawRequest`. -/
theorem claimWithdrawRequest_wiring
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount : Uint256} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
    WiringFrame s t := by
  obtain ⟨_, hp⟩ := claimWithdrawRequest_success hSU h
  rcases hp with ⟨_, _, hpPost⟩ | ⟨d, l, aD, aL, aF, hd, hl, hf, _⟩
  · rcases hpPost.2 with ⟨_, rfl⟩ | ⟨_, m, hm, ha, hs, hpay⟩
    · exact ⟨rfl, rfl, fun _ => rfl⟩
    · apply WiringFrame.trans (m := m) ?_ (recoveryPayment_wiring hpay)
      refine ⟨ha, hs, ?_⟩
      intro n
      simp [ContractState.readAddrSlot, ContractState.storageAddr, hm, postDefaultBurnWords]
  · have wd : WiringFrame s d := by
      rcases hd with ⟨_, rfl, _⟩ | ⟨_, _, hdPost⟩
      · exact ⟨rfl, rfl, fun _ => rfl⟩
      · exact defaultedClaimPost_wiring hdPost
    exact WiringFrame.trans wd (WiringFrame.trans (lossAdjustedClaimPost_wiring hl) (fundedPost_wiring hf))

/-- For `claimInstantWithdrawRequest`: after one successful execution `s → t`, ALL instant claim
receipts for `user` (`map 210 user` and, if `slot 225 ≠ 0 ∧ slot 1225001 ≠ 0`,
`mapChain 228 [user.toNat, (s.readSlot 224).val] 0`) are cleared to `0`, and slots `224`, `225`,
`1225001` are preserved. Consequently, any second immediate execution
`IdleCreditVault.claimInstantWithdrawRequest ctx user t = .success () w` transfers `0` underlying,
leaves every address's underlying token balance unchanged, and preserves `defaultRecoveryReserve`! -/
theorem strategy_claimInstantWithdrawRequest_second_call_zero
    {ctx : Contracts.ExecutableCallContext} {user : Address} {u1 u2 : Unit}
    {s t w : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h1 : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u1 t)
    (h2 : IdleCreditVault.claimInstantWithdrawRequest ctx user t = .success u2 w) :
    instantRecoveryPayout t user = 0 ∧
    (∀ a : Address, ubal w (t.readAddrSlot 204) a = ubal t (t.readAddrSlot 204) a) ∧
    w.readSlot 222 = t.readSlot 222 := by
  have hclears := strategy_claimInstantWithdrawRequest_clears_receipts hSU h1
  have hwiring := claimInstantWithdrawRequest_wiring hSU h1
  have hSU_t : t.thisAddress.toNat ≠ (t.readAddrSlot 204).toNat := by
    rw [hwiring.1, hwiring.2.2 204]; exact hSU
  have hslot (n : Nat) (h103 : n ≠ 103) (h212 : n ≠ 212) (h222 : n ≠ 222) :
      t.readSlot n = s.readSlot n := by
    change t.storageWords (.slot n) = s.storageWords (.slot n)
    exact claimInstantWithdrawRequest_frame hSU h1 (.slot n) (Or.inl rfl)
      (by intro e; simp [DefaultInstantKey, h103, h212, h222])
  have h224 : t.readSlot 224 = s.readSlot 224 := hslot 224 (by decide) (by decide) (by decide)
  have h225 : t.readSlot 225 = s.readSlot 225 := hslot 225 (by decide) (by decide) (by decide)
  have h1225 : t.readSlot 1225001 = s.readSlot 1225001 := hslot 1225001 (by decide) (by decide) (by decide)
  have hrec0 : instantRecoveryPayout t user = 0 := by
    unfold instantRecoveryPayout
    by_cases hcond : t.readSlot 225 ≠ 0 ∧ t.readSlot 1225001 ≠ 0
    · rw [if_pos hcond]
      have hcond_s : s.readSlot 225 ≠ 0 ∧ s.readSlot 1225001 ≠ 0 := by
        rw [← h225, ← h1225]; exact hcond
      have h228_0 := (hclears.2 hcond_s).1
      unfold defaultInstantPayout defaultInstantBasis
      rw [h224]
      change (if t.readMapChain 228 [user.toNat, (s.readSlot 224).val] 0 = 0 then 0 else _) = 0
      rw [h228_0, if_pos rfl]
    · rw [if_neg hcond]
  obtain ⟨_, d2, hd2, hf2⟩ := claimInstantWithdrawRequest_success hSU_t h2
  have hd2_210 : d2.readMap 210 user = 0 := by
    rcases hd2 with ⟨h225_t, h1225_t, basis, hdPost⟩ | ⟨_, rfl⟩
    · have hcond_s : s.readSlot 225 ≠ 0 ∧ s.readSlot 1225001 ≠ 0 := by
        rw [← h225, ← h1225]; exact ⟨h225_t, h1225_t⟩
      have h228_t : defaultInstantBasis t user = 0 := by
        unfold defaultInstantBasis
        rw [h224]; exact (hclears.2 hcond_s).1
      change d2.storageWords (.map 210 user) = 0
      rw [defaultInstantClaimPost_local hdPost (.map 210 user) (Or.inr rfl)]
      have ht210 : t.storageWords (.map 210 user) = 0 := hclears.1
      simp [defaultInstantBurnWords, h228_t, ht210]
    · exact hclears.1
  have wd2 : WiringFrame t d2 := by
    rcases hd2 with ⟨_, _, _, hdPost⟩ | ⟨_, rfl⟩
    · exact defaultInstantClaimPost_wiring hdPost
    · exact ⟨rfl, rfl, fun _ => rfl⟩
  have bd2 : ∀ a, ubal d2 (t.readAddrSlot 204) a = ubal t (t.readAddrSlot 204) a := by
    intro a
    rcases hd2 with ⟨h225_t, h1225_t, basis, hdPost⟩ | ⟨_, rfl⟩
    · have hpay0 : defaultInstantPayout t user = 0 := by
        simpa [instantRecoveryPayout, h225_t, h1225_t] using hrec0
      rw [defaultInstantClaimPost_balances hdPost a, hpay0, xferMap_zero]
    · rfl
  have bw : ∀ a, ubal w (t.readAddrSlot 204) a = ubal t (t.readAddrSlot 204) a := by
    intro a
    have hfb := instantFundedPost_balances hf2 a
    rw [wd2.1, wd2.2.2 204, hd2_210, xferMap_zero] at hfb
    exact hfb.trans (bd2 a)
  have hres2 := claimInstantWithdrawRequest_reserve hSU_t h2
  rw [hrec0, Core.Uint256.sub_zero] at hres2
  exact ⟨hrec0, bw, hres2⟩

/-- For `claimWithdrawRequest`: when `s` is in the normal claim regime (`s.readMap 227 user = 0`,
or after a post-default claim when `s.readMap 209 user = 0 ∧ s.readMap 215 user = 0 ∧ ...`)
and `t` has no remaining unsettled current-epoch APR0 principal (`t.readMapChain 219 [user.toNat] 0 = 0`
and `t.readMapChain 219 [user.toNat] 2 = 0` and `t.readMapChain 219 [user.toNat] 3 = 0`),
any second immediate call `IdleCreditVault.claimWithdrawRequest ctx user t = .success amount2 w`
returns `amount2 = 0`, transfers `0` underlying, and preserves `defaultRecoveryReserve`! -/
theorem strategy_claimWithdrawRequest_second_call_zero
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount1 amount2 : Uint256}
    {s t w : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h1 : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount1 t)
    (hno209 : t.readMap 209 user = 0)
    (hno215 : t.readMap 215 user = 0)
    (hno227 : t.readMap 227 user = 0)
    (hno226_def : t.readSlot 225 ≠ 0 → t.readMapChain 226 [user.toNat, (t.readSlot 224).val] 0 = 0)
    (hno226_zero : t.readMapChain 226 [user.toNat, 0] 0 = 0)
    (hno219 : ∀ off, off < 4 → t.readMapChain 219 [user.toNat] off = 0)
    (h2 : IdleCreditVault.claimWithdrawRequest ctx user t = .success amount2 w) :
    amount2 = 0 ∧
    withdrawRecoveryPayout t user = 0 ∧
    (∀ a : Address, ubal w (t.readAddrSlot 204) a = ubal t (t.readAddrSlot 204) a) ∧
    w.readSlot 222 = t.readSlot 222 := by
  have hwiring := claimWithdrawRequest_wiring hSU h1
  have hSU_t : t.thisAddress.toNat ≠ (t.readAddrSlot 204).toNat := by
    rw [hwiring.1, hwiring.2.2 204]; exact hSU
  have hp2 := (claimWithdrawRequest_success hSU_t h2).2
  rcases hp2 with ⟨_, hne0, hpPost2⟩ | ⟨d2, l2, aD2, aL2, aF2, hd2, hl2, hf2, hsum2⟩
  · rw [hpPost2.1] at hne0
    exact absurd hno227 hne0
  · -- Show defaultedBasis t user = 0 when t.readSlot 225 ≠ 0:
    have hdefBasis0 (h225 : t.readSlot 225 ≠ 0) : defaultedBasis t user = 0 := by
      unfold defaultedBasis epochClaimBasis epochApr0Interest apr0InEpoch apr0Principal apr0Word epochReq
      have h226 := hno226_def h225
      have h219_0 : t.storageWords (.mapChain 219 [user.toNat] 0) = 0 := hno219 0 (by decide)
      change (t.readMapChain 226 [user.toNat, (t.readSlot 224).val] 0 + _ + _) = 0
      simp [h226, h219_0, Core.Uint256.add_zero]
    have haD2 : aD2 = 0 := by
      rcases hd2 with ⟨_, _, h0⟩ | ⟨h225, _, hdPost2⟩
      · exact h0
      · rw [hdPost2.1]
        unfold defaultedAmount
        rw [if_pos (hdefBasis0 h225)]
    -- Moreover d2 has the same plain storage words as t because defaultedBasis t user = 0 and aD2 = 0:
    have hd2_words (k : StorageKey) (hplain : IsPlain k) : d2.storageWords k = t.storageWords k := by
      rcases hd2 with ⟨_, rfl, _⟩ | ⟨h225, _, hdPost2⟩
      · rfl
      · rw [defaultedClaimPost_local hdPost2 k hplain]
        have hb0 := hdefBasis0 h225
        have hb0' : epochClaimBasis t user (t.readSlot 224) = 0 := hb0
        rw [haD2, Core.Uint256.sub_zero]
        split_ifs with hk
        · subst k; rfl
        · simp [defaultedBurnWords, clearedWords, hb0, hb0']
    -- Show lossBasis d2 user = 0:
    have hlossBasis0 : lossBasis d2 user = 0 := by
      unfold lossBasis epochClaimBasis epochApr0Interest apr0InEpoch apr0Principal apr0Word epochReq lossEpoch
      have hd215 : d2.readMap 215 user = 0 := by
        change d2.storageWords (.map 215 user) = 0
        rw [hd2_words (.map 215 user) (Or.inr rfl)]
        exact hno215
      rw [hd215]
      have hd226 : d2.storageWords (.mapChain 226 [user.toNat, 0] 0) = 0 := by
        rw [hd2_words _ (Or.inr rfl)]
        exact hno226_zero
      have hd219_0 : d2.storageWords (.mapChain 219 [user.toNat] 0) = 0 := by
        rw [hd2_words _ (Or.inr rfl)]
        exact hno219 0 (by decide)
      simp [Core.Uint256.val_zero, hd226, hd219_0, Core.Uint256.add_zero]
    have haL2 : aL2 = 0 := by
      rw [hl2.1]
      unfold lossAmount
      simp [hlossBasis0]
    have hl2_words (k : StorageKey) (hplain : IsPlain k) : l2.storageWords k = t.storageWords k := by
      rw [lossAdjustedClaimPost_local hl2 k hplain]
      have hlb0' : epochClaimBasis d2 user (lossEpoch d2 user) = 0 := hlossBasis0
      by_cases hlp : lossPrice d2 user = 0
      · simp [lossBurnWords, hlp, hd2_words k hplain]
      · simp [lossBurnWords, hlp, hlossBasis0, hlb0', clearedWords, hd2_words k hplain]
    -- Show fundedAmount l2 user = 0:
    have haF2 : aF2 = 0 := by
      rw [hf2.1.1]
      unfold fundedAmount fundedBurn fundedPrincipal fundedInterest settledWords settlesApr0 apr0Word
      have hl209 : l2.readMap 209 user = 0 := by
        change l2.storageWords (.map 209 user) = 0
        rw [hl2_words _ (Or.inr rfl)]; exact hno209
      have hl219 (off : Nat) (hoff : off < 4) : l2.storageWords (.mapChain 219 [user.toNat] off) = 0 := by
        rw [hl2_words _ (Or.inr rfl)]; exact hno219 off hoff
      simp [hl209, hl219 0 (by decide), hl219 2 (by decide), hl219 3 (by decide), Core.Uint256.add_zero]
    have hamt2 : amount2 = 0 := by
      rw [hsum2, haD2, haL2, haF2]
      simp [Core.Uint256.add_zero]
    have hrec0 : withdrawRecoveryPayout t user = 0 := by
      unfold withdrawRecoveryPayout
      split_ifs with h225
      · rfl
      · unfold defaultedAmount
        rw [if_pos (hdefBasis0 h225)]
    -- Now use claimWithdrawRequest_balances on h2:
    have wd2 : WiringFrame t d2 := by
      rcases hd2 with ⟨_, rfl, _⟩ | ⟨_, _, hdPost2⟩
      · exact ⟨rfl, rfl, fun _ => rfl⟩
      · exact defaultedClaimPost_wiring hdPost2
    have wl2 := lossAdjustedClaimPost_wiring hl2
    have bD : ∀ a, ubal d2 (t.readAddrSlot 204) a = ubal t (t.readAddrSlot 204) a := by
      intro a
      rcases hd2 with ⟨_, rfl, _⟩ | ⟨_, _, hdPost2⟩
      · rfl
      · rw [defaultedClaimPost_balances hdPost2 a, haD2, xferMap_zero]
    have bL : ∀ a, ubal l2 (t.readAddrSlot 204) a = ubal t (t.readAddrSlot 204) a := by
      intro a
      have hlb := lossAdjustedPost_balances hl2 a
      rw [wd2.1, wd2.2.2 204, haL2, xferMap_zero] at hlb
      exact hlb.trans (bD a)
    have bF : ∀ a, ubal w (t.readAddrSlot 204) a = ubal t (t.readAddrSlot 204) a := by
      intro a
      have hfb := fundedPost_balances hf2 a
      rw [wl2.1, wl2.2.2 204, wd2.1, wd2.2.2 204, haF2, xferMap_zero] at hfb
      exact hfb.trans (bL a)
    have hres2 := (claimWithdrawRequest_reserve hSU_t h2).1
    rw [hrec0, Core.Uint256.sub_zero] at hres2
    exact ⟨hamt2, hrec0, bF, hres2⟩

/-- Second immediate call after a post-default claim (`s.readSlot 225 ≠ 0 ∧ s.readMap 227 user ≠ 0`):
since the first call cleared `t.readMap 227 user = 0`, if the user had no legacy pre-default
receipts (`s.readMap 209 user = 0`, `s.readMap 215 user = 0`, `s.readMapChain 226 [user.toNat, _] 0 = 0`,
`s.readMapChain 219 [user.toNat] _ = 0`), a second immediate call returns `0` and leaves all
underlying balances and `defaultRecoveryReserve` unchanged. -/
theorem strategy_claimWithdrawRequest_postDefault_second_call_zero
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount1 amount2 : Uint256}
    {s t w : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h225 : s.readSlot 225 ≠ 0)
    (h227 : s.readMap 227 user ≠ 0)
    (hno209 : s.readMap 209 user = 0)
    (hno215 : s.readMap 215 user = 0)
    (hno226_def : s.readMapChain 226 [user.toNat, (s.readSlot 224).val] 0 = 0)
    (hno226_zero : s.readMapChain 226 [user.toNat, 0] 0 = 0)
    (hno219 : ∀ off, off < 4 → s.readMapChain 219 [user.toNat] off = 0)
    (h1 : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount1 t)
    (h2 : IdleCreditVault.claimWithdrawRequest ctx user t = .success amount2 w) :
    amount2 = 0 ∧
    withdrawRecoveryPayout t user = 0 ∧
    (∀ a : Address, ubal w (t.readAddrSlot 204) a = ubal t (t.readAddrSlot 204) a) ∧
    w.readSlot 222 = t.readSlot 222 := by
  have hclears := strategy_claimWithdrawRequest_clears_receipts hSU h1
  have ht227 : t.readMap 227 user = 0 := by
    rcases hclears with ⟨_, _, hc, _⟩ | ⟨hguard, _, _, _, _⟩
    · exact hc
    · rcases hguard with h0 | h0
      · exact absurd h0 h225
      · exact absurd h0 h227
  have hpres (k : StorageKey) (hplain : IsPlain k)
      (hkeep : ¬ FundedKey user k ∧ ¬ PostDefaultKey user k ∧
               (∀ e, ¬ DefaultedKey user e k) ∧ (∀ e, ¬ LossAdjustedKey user e k)) :
      t.storageWords k = s.storageWords k :=
    claimWithdrawRequest_frame hSU h1 k hplain hkeep.1 hkeep.2.1 hkeep.2.2.1 hkeep.2.2.2
  have h224 : t.readSlot 224 = s.readSlot 224 :=
    hpres (.slot 224) (Or.inl rfl) ⟨by simp [FundedKey], by simp [PostDefaultKey],
      fun e => by simp [DefaultedKey], fun e => by simp [LossAdjustedKey]⟩
  -- Because s.readSlot 225 ≠ 0 and s.readMap 227 user ≠ 0, h1 took the PostDefaultClaimPost branch!
  have hp1 := (claimWithdrawRequest_success hSU h1).2
  rcases hp1 with ⟨_, _, hpPost1⟩ | ⟨d, l, aD, aL, aF, hd, _, _, _⟩
  · have hpf (k : StorageKey) (hplain : IsPlain k) (hk : ¬ PostDefaultKey user k) :
        t.storageWords k = s.storageWords k :=
      postDefaultClaimPost_frame hpPost1 k hplain hk
    apply strategy_claimWithdrawRequest_second_call_zero hSU h1
    · change t.storageWords (.map 209 user) = 0
      rw [hpf _ (Or.inr rfl) (by simp [PostDefaultKey])]; exact hno209
    · change t.storageWords (.map 215 user) = 0
      rw [hpf _ (Or.inr rfl) (by simp [PostDefaultKey])]; exact hno215
    · exact ht227
    · intro _
      rw [h224]
      change t.storageWords (.mapChain 226 [user.toNat, (s.readSlot 224).val] 0) = 0
      rw [hpf _ (Or.inr rfl) (by simp [PostDefaultKey])]; exact hno226_def
    · change t.storageWords (.mapChain 226 [user.toNat, 0] 0) = 0
      rw [hpf _ (Or.inr rfl) (by simp [PostDefaultKey])]; exact hno226_zero
    · intro off hoff
      change t.storageWords (.mapChain 219 [user.toNat] off) = 0
      rw [hpf _ (Or.inr rfl) (by simp [PostDefaultKey])]; exact hno219 off hoff
    · exact h2
  · rcases hd with ⟨h0, _, _⟩ | ⟨_, h0, _⟩
    · exact absurd h0 h225
    · exact absurd h0 h227

/-! ## Section 3: Cross-User Frame (`other ≠ user`) (Part b) -/

/-- Helper: `xferMap` preserves the balance of any address `other` distinct from both
`fromAddr` and `toAddr`. -/
theorem xferMap_other (bal : Address → Uint256) (fromAddr toAddr : Address) (amt : Uint256)
    {other : Address} (hFrom : other ≠ fromAddr) (hTo : other ≠ toAddr) :
    xferMap bal fromAddr toAddr amt other = bal other := by
  unfold xferMap
  split_ifs <;> simp_all

/-- Strategy-level cross-user frame for `IdleCreditVault.claimWithdrawRequest` (`CLAIM-1` part (b)):
For any `other ≠ user`, `other`'s receipts (`209`, `210`, `215`, `226`, `227`, `228`, `219`),
strategy share balance (`101`), and (when `other ≠ s.thisAddress`) underlying token balance are
completely unchanged across `claimWithdrawRequest`. -/
theorem strategy_claimWithdrawRequest_other_user_frame
    {ctx : Contracts.ExecutableCallContext} {user other : Address} {amount : Uint256}
    {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hne : other ≠ user)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
    t.readMap 209 other = s.readMap 209 other ∧
    t.readMap 210 other = s.readMap 210 other ∧
    t.readMap 215 other = s.readMap 215 other ∧
    t.readMap 227 other = s.readMap 227 other ∧
    t.readMap 101 other = s.readMap 101 other ∧
    (∀ ep off, t.readMapChain 226 [other.toNat, ep] off = s.readMapChain 226 [other.toNat, ep] off) ∧
    (∀ ep off, t.readMapChain 228 [other.toNat, ep] off = s.readMapChain 228 [other.toNat, ep] off) ∧
    (∀ off, t.readMapChain 219 [other.toNat] off = s.readMapChain 219 [other.toNat] off) ∧
    (other ≠ s.thisAddress → ubal t (s.readAddrSlot 204) other = ubal s (s.readAddrSlot 204) other) := by
  have hneNat : other.toNat ≠ user.toNat := Steps.natne hne
  have hframe (k : StorageKey) (hplain : IsPlain k)
      (hf : ¬ FundedKey user k) (hp : ¬ PostDefaultKey user k)
      (hd : ∀ e, ¬ DefaultedKey user e k) (hl : ∀ e, ¬ LossAdjustedKey user e k) :
      t.storageWords k = s.storageWords k :=
    claimWithdrawRequest_frame hSU h k hplain hf hp hd hl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hframe (.map 209 other) (Or.inr rfl)
      (by simp [FundedKey, hne]) (by simp [PostDefaultKey])
      (fun e => by simp [DefaultedKey, hne]) (fun e => by simp [LossAdjustedKey, hne])
  · exact hframe (.map 210 other) (Or.inr rfl)
      (by simp [FundedKey]) (by simp [PostDefaultKey])
      (fun e => by simp [DefaultedKey]) (fun e => by simp [LossAdjustedKey])
  · exact hframe (.map 215 other) (Or.inr rfl)
      (by simp [FundedKey, hne]) (by simp [PostDefaultKey])
      (fun e => by simp [DefaultedKey, hne]) (fun e => by simp [LossAdjustedKey, hne])
  · exact hframe (.map 227 other) (Or.inr rfl)
      (by simp [FundedKey]) (by simp [PostDefaultKey, hne])
      (fun e => by simp [DefaultedKey]) (fun e => by simp [LossAdjustedKey])
  · exact hframe (.map 101 other) (Or.inr rfl)
      (by simp [FundedKey, hne]) (by simp [PostDefaultKey, hne])
      (fun e => by simp [DefaultedKey, hne]) (fun e => by simp [LossAdjustedKey, hne])
  · intro ep off
    exact hframe (.mapChain 226 [other.toNat, ep] off) (Or.inr rfl)
      (by simp [FundedKey]) (by simp [PostDefaultKey])
      (fun e => by simp [DefaultedKey, hneNat]) (fun e => by simp [LossAdjustedKey, hneNat])
  · intro ep off
    exact hframe (.mapChain 228 [other.toNat, ep] off) (Or.inr rfl)
      (by simp [FundedKey]) (by simp [PostDefaultKey])
      (fun e => by simp [DefaultedKey]) (fun e => by simp [LossAdjustedKey])
  · intro off
    exact hframe (.mapChain 219 [other.toNat] off) (Or.inr rfl)
      (by simp [FundedKey, hneNat]) (by simp [PostDefaultKey])
      (fun e => by simp [DefaultedKey, hneNat]) (fun e => by simp [LossAdjustedKey, hneNat])
  · intro hneStrat
    obtain ⟨recAmt, lossAmt, fundAmt, _, hbal⟩ := claimWithdrawRequest_balances hSU h
    rw [hbal other, xferMap_other _ _ _ _ hneStrat hne,
        xferMap_other _ _ _ _ hneStrat hne,
        xferMap_other _ _ _ _ hneStrat hne]

/-- Strategy-level cross-user frame for `IdleCreditVault.claimInstantWithdrawRequest` (`CLAIM-1` part (b)):
For any `other ≠ user`, `other`'s receipts (`209`, `210`, `215`, `226`, `227`, `228`, `219`),
strategy share balance (`101`), and (when `other ≠ s.thisAddress`) underlying token balance are
completely unchanged across `claimInstantWithdrawRequest`. -/
theorem strategy_claimInstantWithdrawRequest_other_user_frame
    {ctx : Contracts.ExecutableCallContext} {user other : Address} {u : Unit}
    {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hne : other ≠ user)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t) :
    t.readMap 209 other = s.readMap 209 other ∧
    t.readMap 210 other = s.readMap 210 other ∧
    t.readMap 215 other = s.readMap 215 other ∧
    t.readMap 227 other = s.readMap 227 other ∧
    t.readMap 101 other = s.readMap 101 other ∧
    (∀ ep off, t.readMapChain 226 [other.toNat, ep] off = s.readMapChain 226 [other.toNat, ep] off) ∧
    (∀ ep off, t.readMapChain 228 [other.toNat, ep] off = s.readMapChain 228 [other.toNat, ep] off) ∧
    (∀ off, t.readMapChain 219 [other.toNat] off = s.readMapChain 219 [other.toNat] off) ∧
    (other ≠ s.thisAddress → ubal t (s.readAddrSlot 204) other = ubal s (s.readAddrSlot 204) other) := by
  have hneNat : other.toNat ≠ user.toNat := Steps.natne hne
  have hframe (k : StorageKey) (hplain : IsPlain k) (hkeep : ∀ e, ¬ DefaultInstantKey user e k) :
      t.storageWords k = s.storageWords k :=
    claimInstantWithdrawRequest_frame hSU h k hplain hkeep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hframe (.map 209 other) (Or.inr rfl) (fun e => by simp [DefaultInstantKey])
  · exact hframe (.map 210 other) (Or.inr rfl) (fun e => by simp [DefaultInstantKey, hne])
  · exact hframe (.map 215 other) (Or.inr rfl) (fun e => by simp [DefaultInstantKey])
  · exact hframe (.map 227 other) (Or.inr rfl) (fun e => by simp [DefaultInstantKey])
  · exact hframe (.map 101 other) (Or.inr rfl) (fun e => by simp [DefaultInstantKey, hne])
  · intro ep off
    exact hframe (.mapChain 226 [other.toNat, ep] off) (Or.inr rfl) (fun e => by simp [DefaultInstantKey])
  · intro ep off
    exact hframe (.mapChain 228 [other.toNat, ep] off) (Or.inr rfl) (fun e => by simp [DefaultInstantKey, hneNat])
  · intro off
    exact hframe (.mapChain 219 [other.toNat] off) (Or.inr rfl) (fun e => by simp [DefaultInstantKey])
  · intro hneStrat
    obtain ⟨fundAmt, hbal⟩ := claimInstantWithdrawRequest_balances hSU h
    rw [hbal other, xferMap_other _ _ _ _ hneStrat hne,
        xferMap_other _ _ _ _ hneStrat hne]

/-! ## Section 4: Reserve Sufficiency & Preservation under `InvFacts` (Part c) -/

/-- Under `InvFacts s`, the pre-state satisfies `ReserveBound s`:
`(s.storageWords (.contractSlot (strategyOf s).toNat 222)).val ≤
 (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val`. -/
theorem reserveBound_of_invFacts {s : ContractState} (hi : InvFacts s) : ReserveBound s :=
  hi.reserve

/-- Under `InvFacts s`, the strategy-entered state `a = s.enterHop s.thisAddress (strategyOf s)`
satisfies `ActiveReserveBound a` (`(a.readSlot 222).val ≤ (ubal a (a.readAddrSlot 204) a.thisAddress).val`)
and `a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat`. -/
theorem enterHop_activeReserve_of_invFacts {s : ContractState} (hi : InvFacts s) :
    let a := s.enterHop s.thisAddress (strategyOf s)
    a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat ∧
    ActiveReserveBound a := by
  intro a
  have htok : a.readAddrSlot 204 = tokenOf s := by
    change wordToAddress (a.storageWords (.addr 204)) = tokenOf s
    rw [ClaimCore.enterHop_plainNonSlot s s.thisAddress (strategyOf s) (.addr 204) rfl]
    exact hi.deployment.cdo.strat_tok
  have hthis : a.thisAddress = strategyOf s := rfl
  have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
    rw [hthis, htok]
    exact Steps.natne hi.deployment.cdo.strat_ne_tok
  refine ⟨hSU, ?_⟩
  unfold ActiveReserveBound
  rw [hthis, htok]
  change (a.storageWords (.slot 222)).val ≤
    (a.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val
  rw [ClaimCore.enterHop_slot s s.thisAddress (strategyOf s) 222]
  have hubal : a.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) =
      s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) := by
    simp [a, ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot,
      Steps.natne hi.deployment.cdo.ne_tok.symm,
      Steps.natne hi.deployment.cdo.strat_ne_tok.symm]
  rw [hubal]
  exact hi.reserve

/-- Strategy-level reserve sufficiency, exact reserve decrement, and `Spec.RecoveryReserveConservation`
instantiation for `IdleCreditVault.claimWithdrawRequest` (`CLAIM-1` part (c)). -/
theorem strategy_claimWithdrawRequest_reserve_backed
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount : Uint256}
    {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hi : ActiveReserveBound s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
    let recPayout := withdrawRecoveryPayout s user
    t.readSlot 222 = s.readSlot 222 - recPayout ∧
    recPayout ≤ s.readSlot 222 ∧
    recPayout ≤ ubal s (s.readAddrSlot 204) s.thisAddress ∧
    ActiveReserveBound t ∧
    Spec.RecoveryReserveConservation
      (s.readSlot 222).val (t.readSlot 222).val recPayout.val
      (ubal t (s.readAddrSlot 204) t.thisAddress).val := by
  intro recPayout
  have hres := claimWithdrawRequest_reserve hSU h
  have hpost := NormalClaimClosure.claimWithdrawRequest_preserves_activeReserve hSU hi h
  have hw := claimWithdrawRequest_wiring hSU h
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hpost, ?_⟩
  unfold Spec.RecoveryReserveConservation
  have hle : recPayout.val ≤ (s.readSlot 222).val :=
    (Core.Uint256.le_def recPayout (s.readSlot 222)).mp hres.2.1
  have hsub : (s.readSlot 222 - recPayout).val = (s.readSlot 222).val - recPayout.val :=
    Core.Uint256.subNoWrap hle
  have hpost' : (t.readSlot 222).val ≤ (ubal t (s.readAddrSlot 204) t.thisAddress).val := by
    have hp := hpost
    unfold ActiveReserveBound at hp
    rwa [hw.2.2 204] at hp
  have h222 : t.readSlot 222 = s.readSlot 222 - recPayout := hres.1
  refine ⟨?_, hpost'⟩
  rw [h222, hsub]
  omega

/-- Strategy-level reserve sufficiency, exact reserve decrement, and `Spec.RecoveryReserveConservation`
instantiation for `IdleCreditVault.claimInstantWithdrawRequest` (`CLAIM-1` part (c)). -/
theorem strategy_claimInstantWithdrawRequest_reserve_backed
    {ctx : Contracts.ExecutableCallContext} {user : Address} {u : Unit}
    {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hi : ActiveReserveBound s)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t) :
    let recPayout := instantRecoveryPayout s user
    t.readSlot 222 = s.readSlot 222 - recPayout ∧
    recPayout ≤ s.readSlot 222 ∧
    recPayout ≤ ubal s (s.readAddrSlot 204) s.thisAddress ∧
    ActiveReserveBound t ∧
    Spec.RecoveryReserveConservation
      (s.readSlot 222).val (t.readSlot 222).val recPayout.val
      (ubal t (s.readAddrSlot 204) t.thisAddress).val := by
  intro recPayout
  have hres := claimInstantWithdrawRequest_reserve hSU h
  have hpost := InstantClaimClosure.instant_claim_preserves_reserve hSU hi h
  have hw := claimInstantWithdrawRequest_wiring hSU h
  -- Prove recPayout ≤ s.readSlot 222 and recPayout ≤ ubal s U s.thisAddress:
  have hbounds : recPayout ≤ s.readSlot 222 ∧ recPayout ≤ ubal s (s.readAddrSlot 204) s.thisAddress := by
    by_cases hz : recPayout = 0
    · simp [hz, Core.Uint256.le_def]
    · obtain ⟨_, d, hd, _⟩ := claimInstantWithdrawRequest_success hSU h
      rcases hd with ⟨h225, h1225, basis, hdPost⟩ | ⟨hskip, _⟩
      · have heq : recPayout = defaultInstantPayout s user := by
          simp [recPayout, instantRecoveryPayout, h225, h1225]
        rw [heq] at hz ⊢
        obtain ⟨_, m, hm, ha, _, hpay⟩ := hdPost
        have hb := hpay.2 hz
        have hm222 : m.readSlot 222 = s.readSlot 222 := by
          simp [ContractState.readSlot, ContractState.storage, hm, defaultInstantBurnWords]
        have hmU : m.readAddrSlot 204 = s.readAddrSlot 204 := by
          simp [ContractState.readAddrSlot, ContractState.storageAddr, hm, defaultInstantBurnWords]
        have hmbal : ubal m (s.readAddrSlot 204) s.thisAddress = ubal s (s.readAddrSlot 204) s.thisAddress := by
          simp [ubal, hm, defaultInstantBurnWords]
        rw [IdleCreditVault.defaultRecoveryReserve, hm222, hmU, ha, hmbal] at hb
        exact ⟨hb.1, hb.2.2⟩
      · exfalso
        apply hz
        rcases hskip with h0 | h0 <;> simp [recPayout, instantRecoveryPayout, h0]
  refine ⟨hres, hbounds.1, hbounds.2, hpost, ?_⟩
  unfold Spec.RecoveryReserveConservation
  have hle : recPayout.val ≤ (s.readSlot 222).val :=
    (Core.Uint256.le_def recPayout (s.readSlot 222)).mp hbounds.1
  have hsub : (s.readSlot 222 - recPayout).val = (s.readSlot 222).val - recPayout.val :=
    Core.Uint256.subNoWrap hle
  have hpost' : (t.readSlot 222).val ≤ (ubal t (s.readAddrSlot 204) t.thisAddress).val := by
    have hp := hpost
    unfold ActiveReserveBound at hp
    rwa [hw.2.2 204] at hp
  have h222 : t.readSlot 222 = s.readSlot 222 - recPayout := hres
  refine ⟨?_, hpost'⟩
  rw [h222, hsub]
  omega

/-! ## Section 5: CDO-Level Entrypoints under `InvFacts` (Parts a, b, c) -/

/-- Helper: decompose `IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t`
under `InvFacts s` into the strategy hop `IdleCreditVault.claimWithdrawRequest`. -/
theorem cdo_claimWithdrawRequest_hop_of_invFacts
    {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {v : Unit}
    (hi : InvFacts s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) :
    ∃ amount q,
      IdleCreditVault.claimWithdrawRequest ctx s.sender
        (s.enterHop s.thisAddress (strategyOf s)) = .success amount q ∧
      t = s.exitHop q s.thisAddress (strategyOf s) ∧
      strategyOf t = strategyOf s ∧
      tokenOf t = tokenOf s := by
  have hI := deployment_cdoFrm hi.deployment (fun _ => True)
  have hc := (cdo_claimWithdrawRequest_frame (strategyOf s) (tokenOf s) ctx s v t hI h).1
  simp only [IdleCDOEpochVariant.claimWithdrawRequest,
    IdleCDOEpochVariant._strategyClaimWithdrawRequest, bind_assoc_c, pure_bind_c] at h
  peel strat q1 hStrat
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv hStrat
  peel sender q2 hSender
  obtain ⟨rfl, rfl⟩ := msgSender_inv hSender
  peel claimed q3 hClaim
  obtain ⟨q, hq, rfl⟩ := (hopCall_success hi.deployment.cdo.ne_strat).mp hClaim
  obtain ⟨_, rfl⟩ := pure_success.mp h
  exact ⟨claimed, q, hq, rfl, hc.addr_eq _, hc.addr_eq _⟩

/-- Helper: decompose `IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () t`
under `InvFacts s` into the strategy hop `IdleCreditVault.claimInstantWithdrawRequest`. -/
theorem cdo_claimInstantWithdrawRequest_hop_of_invFacts
    {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {v : Unit}
    (hi : InvFacts s)
    (h : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) :
    s.readSlot IdleCDOEpochVariant.allowInstantWithdraw.slot ≠ 0 ∧
    ∃ q,
      IdleCreditVault.claimInstantWithdrawRequest ctx s.sender
        (s.enterHop s.thisAddress (strategyOf s)) = .success () q ∧
      t = s.exitHop q s.thisAddress (strategyOf s) ∧
      strategyOf t = strategyOf s ∧
      tokenOf t = tokenOf s := by
  have hI := deployment_cdoFrm hi.deployment (fun _ => True)
  have hc := (cdo_claimInstantWithdrawRequest_frame (strategyOf s) (tokenOf s) ctx s v t hI h).1
  simp only [IdleCDOEpochVariant.claimInstantWithdrawRequest,
    IdleCDOEpochVariant._strategyClaimInstantWithdrawRequest, bind_assoc_c, pure_bind_c] at h
  peel allowed q1 hAllowed
  obtain ⟨rfl, rfl⟩ := getStorage_inv hAllowed
  peel guard q2 hGuard
  cases guard
  obtain ⟨hallow, rfl⟩ := Steps.stopEpoch_checkNotAllowed_success _ _ _ hGuard
  peel strat q3 hStrat
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv hStrat
  peel sender q4 hSender
  obtain ⟨rfl, rfl⟩ := msgSender_inv hSender
  obtain ⟨q, hq, rfl⟩ := (hopCall_success hi.deployment.cdo.ne_strat).mp h
  exact ⟨by simpa using hallow, q, hq, rfl, hc.addr_eq _, hc.addr_eq _⟩

/-- Main CDO-level theorem for `IdleCDOEpochVariant.claimWithdrawRequest`
(`CLAIM-1` / `CLAIM-1-SINGLE-USE-RESERVE-BACKED` under `InvFacts` and `A2` / `ERC20Standard`):
1. **Pre-state reserve sufficiency**: `ReserveBound s` holds from `InvFacts.reserve`.
2. **Single-use receipt clearing**: either post-default 1:1 claim clears `postDefaultRequests[s.sender] = 0`
   (slot 227), or normal claim clears `unclaimedWithdrawals[s.sender] = 0` (slot 209),
   `usersFirstUnclaimedEpoch[s.sender] = 0` (slot 215), and (when `slot 225 ≠ 0` and
   `defaultedBasis ≠ 0`) clears `userWithdrawals[s.sender][defaultEpoch] = 0` (slot 226) and
   subtracts `defaultedBasis` from `pendingWithdrawals` (slot 211).
3. **Cross-user frame**: for any `other ≠ s.sender`, all of `other`'s receipts (`209`, `210`, `215`,
   `226`, `227`, `228`, `219`), strategy share balance (`101`), and (when `other ≠ strategyOf s`)
   underlying token balance are unchanged.
4. **Reserve conservation & preservation**: `defaultRecoveryReserve` (slot 222) decreases by the
   exact recovery payout, `ReserveBound t` holds in the post-state, and
   `Spec.RecoveryReserveConservation` is satisfied. -/
theorem claim1_cdo_claimWithdrawRequest
    {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {v : Unit}
    (hi : InvFacts s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) :
    ReserveBound s ∧
    ReserveBound t ∧
    (∃ amount q,
      let a := s.enterHop s.thisAddress (strategyOf s)
      let recPayout := withdrawRecoveryPayout a s.sender
      IdleCreditVault.claimWithdrawRequest ctx s.sender a = .success amount q ∧
      t = s.exitHop q s.thisAddress (strategyOf s) ∧
      -- (a) Single-use receipt clearing in t's parked strategy storage:
      ((s.storageWords (.contractSlot (strategyOf s).toNat 225) ≠ 0 ∧
        s.storageWords (.scoped (strategyOf s).toNat (.map 227 s.sender)) ≠ 0 ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 227 s.sender)) = 0) ∨
       ((s.storageWords (.contractSlot (strategyOf s).toNat 225) = 0 ∨
         s.storageWords (.scoped (strategyOf s).toNat (.map 227 s.sender)) = 0) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 209 s.sender)) = 0 ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 215 s.sender)) = 0 ∧
        (s.storageWords (.contractSlot (strategyOf s).toNat 225) ≠ 0 →
         defaultedBasis a s.sender ≠ 0 →
          t.storageWords (.scoped (strategyOf t).toNat
            (.mapChain 226 [s.sender.toNat, (s.storageWords (.contractSlot (strategyOf s).toNat 224)).val] 0)) = 0 ∧
          t.storageWords (.contractSlot (strategyOf t).toNat 211) =
            s.storageWords (.contractSlot (strategyOf s).toNat 211) - defaultedBasis a s.sender))) ∧
      -- (b) Cross-user frame for any other ≠ s.sender:
      (∀ other : Address, other ≠ s.sender →
        t.storageWords (.scoped (strategyOf t).toNat (.map 209 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 209 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 210 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 210 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 215 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 215 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 227 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 227 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 101 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 101 other)) ∧
        (∀ ep off, t.storageWords (.scoped (strategyOf t).toNat (.mapChain 226 [other.toNat, ep] off)) =
          s.storageWords (.scoped (strategyOf s).toNat (.mapChain 226 [other.toNat, ep] off))) ∧
        (∀ ep off, t.storageWords (.scoped (strategyOf t).toNat (.mapChain 228 [other.toNat, ep] off)) =
          s.storageWords (.scoped (strategyOf s).toNat (.mapChain 228 [other.toNat, ep] off))) ∧
        (∀ off, t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [other.toNat] off)) =
          s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [other.toNat] off))) ∧
        (other ≠ strategyOf s → ubal t (tokenOf t) other = ubal s (tokenOf s) other)) ∧
      -- (c) Reserve conservation & exact reserve decrement:
      t.storageWords (.contractSlot (strategyOf t).toNat 222) =
        s.storageWords (.contractSlot (strategyOf s).toNat 222) - recPayout ∧
      Spec.RecoveryReserveConservation
        (s.storageWords (.contractSlot (strategyOf s).toNat 222)).val
        (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val
        recPayout.val
        (ubal t (tokenOf t) (strategyOf t)).val) := by
  obtain ⟨amount, q, hq, hteq, hst, htok⟩ := cdo_claimWithdrawRequest_hop_of_invFacts hi h
  obtain ⟨hSU, hActPre⟩ := enterHop_activeReserve_of_invFacts hi
  let a := s.enterHop s.thisAddress (strategyOf s)
  have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.deployment.cdo.ne_strat
  have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) :
      a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) :=
    ClaimCore.enterHop_plainNonSlot s s.thisAddress (strategyOf s) k hk
  have hes (n : Nat) :
      a.readSlot n = s.storageWords (.contractSlot (strategyOf s).toNat n) :=
    ClaimCore.enterHop_slot s s.thisAddress (strategyOf s) n
  have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) :
      t.storageWords (.scoped (strategyOf s).toNat k) = q.storageWords k := by
    rw [hteq]
    exact ClaimCore.exitHop_scoped_callee s q s.thisAddress (strategyOf s) hne k hk
  have hps (n : Nat) :
      t.storageWords (.contractSlot (strategyOf s).toNat n) = q.readSlot n := by
    rw [hteq]
    exact ClaimCore.exitHop_contractSlot_callee s q s.thisAddress (strategyOf s) hne n
  have ha_tok : a.readAddrSlot 204 = tokenOf s := by
    change wordToAddress (a.storageWords (.addr 204)) = tokenOf s
    rw [hek (.addr 204) rfl]
    exact hi.deployment.cdo.strat_tok
  have hwq := claimWithdrawRequest_wiring hSU hq
  have hUS : (tokenOf s).toNat ≠ (strategyOf s).toNat :=
    Steps.natne hi.deployment.cdo.strat_ne_tok.symm
  have hUC : (tokenOf s).toNat ≠ s.thisAddress.toNat :=
    Steps.natne hi.deployment.cdo.ne_tok.symm
  have hubal_t (u : Address) : ubal t (tokenOf s) u = ubal q (a.readAddrSlot 204) u := by
    rw [hteq, ha_tok]
    exact exitHop_foreign_ubal u hUS hUC
  have hubal_a (u : Address) : ubal a (a.readAddrSlot 204) u = ubal s (tokenOf s) u := by
    rw [ha_tok]
    exact enterHop_foreign_ubal u hUS hUC
  have hresBacked := strategy_claimWithdrawRequest_reserve_backed hSU hActPre hq
  have hPostReserve : ReserveBound t := by
    unfold ReserveBound
    simp only [IdleCreditVault.defaultRecoveryReserve, Tokens.ERC20._balances]
    rw [hst, htok, hps 222]
    change (q.readSlot 222).val ≤ (ubal t (tokenOf s) (strategyOf s)).val
    rw [hubal_t (strategyOf s)]
    have hp := hresBacked.2.2.2.1
    unfold ActiveReserveBound at hp
    rwa [hwq.1, hwq.2.2 204] at hp
  refine ⟨hi.reserve, hPostReserve, amount, q, hq, hteq, ?_, ?_, ?_, ?_⟩
  · -- (a) Single-use receipt clearing
    have hcl := strategy_claimWithdrawRequest_clears_receipts hSU hq
    rcases hcl with ⟨h225, h227, hq227, _⟩ | ⟨hguard, hq209, hq215, _, hdef⟩
    · left
      rw [hes 225] at h225
      change a.storageWords (.map 227 s.sender) ≠ 0 at h227
      rw [hek (.map 227 s.sender) rfl] at h227
      rw [hst, hpk (.map 227 s.sender) rfl]
      exact ⟨h225, h227, hq227⟩
    · right
      have hguard' : s.storageWords (.contractSlot (strategyOf s).toNat 225) = 0 ∨
          s.storageWords (.scoped (strategyOf s).toNat (.map 227 s.sender)) = 0 := by
        rcases hguard with h0 | h0
        · rw [hes 225] at h0; exact Or.inl h0
        · change a.storageWords (.map 227 s.sender) = 0 at h0
          rw [hek (.map 227 s.sender) rfl] at h0; exact Or.inr h0
      rw [hst, hpk (.map 209 s.sender) rfl, hpk (.map 215 s.sender) rfl]
      refine ⟨hguard', hq209, hq215, ?_⟩
      intro h225 hbasis
      rw [← hes 225] at h225
      obtain ⟨hq226, hq211⟩ := hdef h225 hbasis
      rw [← hes 224, hpk (.mapChain 226 _ 0) rfl, hps 211, ← hes 211]
      exact ⟨hq226, hq211⟩
  · -- (b) Cross-user frame
    intro other hneOther
    have hfr := strategy_claimWithdrawRequest_other_user_frame hSU hneOther hq
    simp only [hst, htok,
      hpk (.map 209 other) rfl, hek (.map 209 other) rfl,
      hpk (.map 210 other) rfl, hek (.map 210 other) rfl,
      hpk (.map 215 other) rfl, hek (.map 215 other) rfl,
      hpk (.map 227 other) rfl, hek (.map 227 other) rfl,
      hpk (.map 101 other) rfl, hek (.map 101 other) rfl]
    refine ⟨hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · intro ep off
      rw [hpk (.mapChain 226 [other.toNat, ep] off) rfl, ← hek (.mapChain 226 [other.toNat, ep] off) rfl]
      exact hfr.2.2.2.2.2.1 ep off
    · intro ep off
      rw [hpk (.mapChain 228 [other.toNat, ep] off) rfl, ← hek (.mapChain 228 [other.toNat, ep] off) rfl]
      exact hfr.2.2.2.2.2.2.1 ep off
    · intro off
      rw [hpk (.mapChain 219 [other.toNat] off) rfl, ← hek (.mapChain 219 [other.toNat] off) rfl]
      exact hfr.2.2.2.2.2.2.2.1 off
    · intro hneStrat
      rw [hubal_t other, hfr.2.2.2.2.2.2.2.2 hneStrat, hubal_a other]
  · -- (c.1) Reserve decrement
    rw [hst, hps 222, ← hes 222]
    exact hresBacked.1
  · -- (c.2) Spec.RecoveryReserveConservation
    rw [hst, htok, hps 222, ← hes 222, hubal_t (strategyOf s)]
    have hrc := hresBacked.2.2.2.2
    rwa [hwq.1] at hrc

/-- Main CDO-level theorem for `IdleCDOEpochVariant.claimInstantWithdrawRequest`
(`CLAIM-1` / `CLAIM-1-SINGLE-USE-RESERVE-BACKED` under `InvFacts` and `A2` / `ERC20Standard`):
1. **Pre-state reserve sufficiency**: `ReserveBound s` holds from `InvFacts.reserve`.
2. **Single-use receipt clearing**: clears `unclaimedInstantWithdrawals[s.sender] = 0` (slot 210),
   and when `slot 225 ≠ 0 ∧ slot 1225001 ≠ 0` clears `instantWithdrawals[s.sender][defaultEpoch] = 0`
   (slot 228) and decrements `pendingInstantWithdraws` (slot 212) and
   `instantWithdrawClaimsByEpoch[defaultEpoch]` (slot 229) by `defaultInstantBasis`.
3. **Second immediate call transfers 0 underlying**: any immediate second call
   `IdleCDOEpochVariant.claimInstantWithdrawRequest ctx t = .success () w` transfers `0` underlying
   and leaves all underlying balances and `defaultRecoveryReserve` unchanged.
4. **Cross-user frame**: for any `other ≠ s.sender`, all of `other`'s receipts (`209`, `210`, `215`,
   `226`, `227`, `228`, `219`), strategy share balance (`101`), and (when `other ≠ strategyOf s`)
   underlying token balance are unchanged.
5. **Reserve conservation & preservation**: `defaultRecoveryReserve` (slot 222) decreases by the
   exact recovery payout, `ReserveBound t` holds in the post-state, and
   `Spec.RecoveryReserveConservation` is satisfied. -/
theorem claim1_cdo_claimInstantWithdrawRequest
    {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {v : Unit}
    (hi : InvFacts s)
    (h : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) :
    ReserveBound s ∧
    ReserveBound t ∧
    (∃ q,
      let a := s.enterHop s.thisAddress (strategyOf s)
      let recPayout := instantRecoveryPayout a s.sender
      IdleCreditVault.claimInstantWithdrawRequest ctx s.sender a = .success () q ∧
      t = s.exitHop q s.thisAddress (strategyOf s) ∧
      -- (a) Single-use receipt clearing in t's parked strategy storage:
      t.storageWords (.scoped (strategyOf t).toNat (.map 210 s.sender)) = 0 ∧
      (s.storageWords (.contractSlot (strategyOf s).toNat 225) ≠ 0 ∧
       s.storageWords (.contractSlot (strategyOf s).toNat 1225001) ≠ 0 →
        t.storageWords (.scoped (strategyOf t).toNat
          (.mapChain 228 [s.sender.toNat, (s.storageWords (.contractSlot (strategyOf s).toNat 224)).val] 0)) = 0 ∧
        t.storageWords (.contractSlot (strategyOf t).toNat 212) =
          (if defaultInstantBasis a s.sender = 0 then s.storageWords (.contractSlot (strategyOf s).toNat 212)
           else if s.storageWords (.contractSlot (strategyOf s).toNat 212) ≤ defaultInstantBasis a s.sender then 0
           else s.storageWords (.contractSlot (strategyOf s).toNat 212) - defaultInstantBasis a s.sender) ∧
        t.storageWords (.scoped (strategyOf t).toNat
          (.mapUint 229 (s.storageWords (.contractSlot (strategyOf s).toNat 224)))) =
          (if defaultInstantBasis a s.sender = 0 then
             s.storageWords (.scoped (strategyOf s).toNat
               (.mapUint 229 (s.storageWords (.contractSlot (strategyOf s).toNat 224))))
           else
             s.storageWords (.scoped (strategyOf s).toNat
               (.mapUint 229 (s.storageWords (.contractSlot (strategyOf s).toNat 224)))) -
               defaultInstantBasis a s.sender)) ∧
      -- (b) Cross-user frame for any other ≠ s.sender:
      (∀ other : Address, other ≠ s.sender →
        t.storageWords (.scoped (strategyOf t).toNat (.map 209 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 209 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 210 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 210 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 215 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 215 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 227 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 227 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 101 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 101 other)) ∧
        (∀ ep off, t.storageWords (.scoped (strategyOf t).toNat (.mapChain 226 [other.toNat, ep] off)) =
          s.storageWords (.scoped (strategyOf s).toNat (.mapChain 226 [other.toNat, ep] off))) ∧
        (∀ ep off, t.storageWords (.scoped (strategyOf t).toNat (.mapChain 228 [other.toNat, ep] off)) =
          s.storageWords (.scoped (strategyOf s).toNat (.mapChain 228 [other.toNat, ep] off))) ∧
        (∀ off, t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [other.toNat] off)) =
          s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [other.toNat] off))) ∧
        (other ≠ strategyOf s → ubal t (tokenOf t) other = ubal s (tokenOf s) other)) ∧
      -- (c) Reserve conservation & exact reserve decrement:
      t.storageWords (.contractSlot (strategyOf t).toNat 222) =
        s.storageWords (.contractSlot (strategyOf s).toNat 222) - recPayout ∧
      Spec.RecoveryReserveConservation
        (s.storageWords (.contractSlot (strategyOf s).toNat 222)).val
        (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val
        recPayout.val
        (ubal t (tokenOf t) (strategyOf t)).val) := by
  obtain ⟨_, q, hq, hteq, hst, htok⟩ := cdo_claimInstantWithdrawRequest_hop_of_invFacts hi h
  obtain ⟨hSU, hActPre⟩ := enterHop_activeReserve_of_invFacts hi
  let a := s.enterHop s.thisAddress (strategyOf s)
  have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.deployment.cdo.ne_strat
  have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) :
      a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) :=
    ClaimCore.enterHop_plainNonSlot s s.thisAddress (strategyOf s) k hk
  have hes (n : Nat) :
      a.readSlot n = s.storageWords (.contractSlot (strategyOf s).toNat n) :=
    ClaimCore.enterHop_slot s s.thisAddress (strategyOf s) n
  have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) :
      t.storageWords (.scoped (strategyOf s).toNat k) = q.storageWords k := by
    rw [hteq]
    exact ClaimCore.exitHop_scoped_callee s q s.thisAddress (strategyOf s) hne k hk
  have hps (n : Nat) :
      t.storageWords (.contractSlot (strategyOf s).toNat n) = q.readSlot n := by
    rw [hteq]
    exact ClaimCore.exitHop_contractSlot_callee s q s.thisAddress (strategyOf s) hne n
  have ha_tok : a.readAddrSlot 204 = tokenOf s := by
    change wordToAddress (a.storageWords (.addr 204)) = tokenOf s
    rw [hek (.addr 204) rfl]
    exact hi.deployment.cdo.strat_tok
  have hwq := claimInstantWithdrawRequest_wiring hSU hq
  have hUS : (tokenOf s).toNat ≠ (strategyOf s).toNat :=
    Steps.natne hi.deployment.cdo.strat_ne_tok.symm
  have hUC : (tokenOf s).toNat ≠ s.thisAddress.toNat :=
    Steps.natne hi.deployment.cdo.ne_tok.symm
  have hubal_t (u : Address) : ubal t (tokenOf s) u = ubal q (a.readAddrSlot 204) u := by
    rw [hteq, ha_tok]
    exact exitHop_foreign_ubal u hUS hUC
  have hubal_a (u : Address) : ubal a (a.readAddrSlot 204) u = ubal s (tokenOf s) u := by
    rw [ha_tok]
    exact enterHop_foreign_ubal u hUS hUC
  have hresBacked := strategy_claimInstantWithdrawRequest_reserve_backed hSU hActPre hq
  have hPostReserve : ReserveBound t := by
    unfold ReserveBound
    simp only [IdleCreditVault.defaultRecoveryReserve, Tokens.ERC20._balances]
    rw [hst, htok, hps 222]
    change (q.readSlot 222).val ≤ (ubal t (tokenOf s) (strategyOf s)).val
    rw [hubal_t (strategyOf s)]
    have hp := hresBacked.2.2.2.1
    unfold ActiveReserveBound at hp
    rwa [hwq.1, hwq.2.2 204] at hp
  have hcl := strategy_claimInstantWithdrawRequest_clears_receipts hSU hq
  refine ⟨hi.reserve, hPostReserve, q, hq, hteq, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a.1) 210 cleared
    rw [hst, hpk (.map 210 s.sender) rfl]
    exact hcl.1
  · -- (a.2) 228 / 212 / 229 cleared when 225 ≠ 0 ∧ 1225001 ≠ 0
    intro ⟨h225, h1225⟩
    rw [← hes 225] at h225
    rw [← hes 1225001] at h1225
    obtain ⟨hq228, hq212, hq229⟩ := hcl.2 ⟨h225, h1225⟩
    rw [hst, ← hes 224, hpk (.mapChain 228 _ 0) rfl, hps 212, ← hes 212,
        hpk (.mapUint 229 _) rfl, ← hek (.mapUint 229 _) rfl]
    exact ⟨hq228, hq212, hq229⟩
  · -- (b) Cross-user frame
    intro other hneOther
    have hfr := strategy_claimInstantWithdrawRequest_other_user_frame hSU hneOther hq
    simp only [hst, htok,
      hpk (.map 209 other) rfl, hek (.map 209 other) rfl,
      hpk (.map 210 other) rfl, hek (.map 210 other) rfl,
      hpk (.map 215 other) rfl, hek (.map 215 other) rfl,
      hpk (.map 227 other) rfl, hek (.map 227 other) rfl,
      hpk (.map 101 other) rfl, hek (.map 101 other) rfl]
    refine ⟨hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · intro ep off
      rw [hpk (.mapChain 226 [other.toNat, ep] off) rfl, ← hek (.mapChain 226 [other.toNat, ep] off) rfl]
      exact hfr.2.2.2.2.2.1 ep off
    · intro ep off
      rw [hpk (.mapChain 228 [other.toNat, ep] off) rfl, ← hek (.mapChain 228 [other.toNat, ep] off) rfl]
      exact hfr.2.2.2.2.2.2.1 ep off
    · intro off
      rw [hpk (.mapChain 219 [other.toNat] off) rfl, ← hek (.mapChain 219 [other.toNat] off) rfl]
      exact hfr.2.2.2.2.2.2.2.1 off
    · intro hneStrat
      rw [hubal_t other, hfr.2.2.2.2.2.2.2.2 hneStrat, hubal_a other]
  · -- (c.1) Reserve decrement
    rw [hst, hps 222, ← hes 222]
    exact hresBacked.1
  · -- (c.2) Spec.RecoveryReserveConservation
    rw [hst, htok, hps 222, ← hes 222, hubal_t (strategyOf s)]
    have hrc := hresBacked.2.2.2.2
    rwa [hwq.1] at hrc

/-- Instantiation of `Spec.SingleUseClaims` over a two-step instant-claim sequence
`s → t → w`: the indicator of positive payment on the second call is `0`, so the
payment-count list `[if paid1 > 0 then 1 else 0, if paid2 > 0 then 1 else 0]`
satisfies `Spec.SingleUseClaims`. -/
theorem strategy_instantClaim_singleUseClaims
    {ctx : Contracts.ExecutableCallContext} {user : Address} {u1 u2 : Unit}
    {s t w : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h1 : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u1 t)
    (h2 : IdleCreditVault.claimInstantWithdrawRequest ctx user t = .success u2 w) :
    let paid1 := if ubal t (s.readAddrSlot 204) user ≠ ubal s (s.readAddrSlot 204) user then 1 else 0
    let paid2 := if ubal w (t.readAddrSlot 204) user ≠ ubal t (t.readAddrSlot 204) user then 1 else 0
    paid2 = 0 ∧ Spec.SingleUseClaims [paid1 + paid2] := by
  intro paid1 paid2
  have hsec := strategy_claimInstantWithdrawRequest_second_call_zero hSU h1 h2
  have hp2 : paid2 = 0 := by
    simp [paid2, hsec.2.1 user]
  refine ⟨hp2, ?_⟩
  intro count hc
  simp only [List.mem_singleton] at hc
  subst hc
  rw [hp2, Nat.add_zero]
  dsimp only [paid1]
  split_ifs <;> omega

/-- Instantiation of `Spec.SingleUseClaims` over a two-step normal-claim sequence
`s → t → w` (when `t` has no remaining unsettled current-epoch APR0 principal):
the second call returns `amount2 = 0` and transfers `0`, so the total number of
positive payouts across the two calls is at most `1` (`Spec.SingleUseClaims`). -/
theorem strategy_normalClaim_singleUseClaims
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount1 amount2 : Uint256}
    {s t w : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h1 : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount1 t)
    (hno209 : t.readMap 209 user = 0)
    (hno215 : t.readMap 215 user = 0)
    (hno227 : t.readMap 227 user = 0)
    (hno226_def : t.readSlot 225 ≠ 0 → t.readMapChain 226 [user.toNat, (t.readSlot 224).val] 0 = 0)
    (hno226_zero : t.readMapChain 226 [user.toNat, 0] 0 = 0)
    (hno219 : ∀ off, off < 4 → t.readMapChain 219 [user.toNat] off = 0)
    (h2 : IdleCreditVault.claimWithdrawRequest ctx user t = .success amount2 w) :
    let paid1 := if amount1 ≠ 0 then 1 else 0
    let paid2 := if amount2 ≠ 0 then 1 else 0
    paid2 = 0 ∧ Spec.SingleUseClaims [paid1 + paid2] := by
  intro paid1 paid2
  have hsec := strategy_claimWithdrawRequest_second_call_zero
    hSU h1 hno209 hno215 hno227 hno226_def hno226_zero hno219 h2
  have hp2 : paid2 = 0 := by
    simp [paid2, hsec.1]
  refine ⟨hp2, ?_⟩
  intro count hc
  simp only [List.mem_singleton] at hc
  subst hc
  rw [hp2, Nat.add_zero]
  dsimp only [paid1]
  split_ifs <;> omega

/-! ## Section 6: Counterexamples without `InvFacts.reserve` (Part d) -/

/-- State identical to `Steps.fundedWitnessState` except `defaultRecoveryReserve` (slot 222)
is set to `2` while the strategy's underlying balance is only `1` (`¬ ActiveReserveBound`),
and `sender` is set to `idleCDO` (`4`). -/
def unbackedFundedState : ContractState :=
  { (fundedWitnessState.writeSlot 222 2) with sender := Core.Address.ofNat 4 }

/-- Counterexample 1 (Revert on Funded Claim when `InvFacts.reserve` is violated):
On `unbackedFundedState`, `ActiveReserveBound` is violated (`reserve = 2 > 1 = strategyUnderlyingBalance`),
even though the user has a valid funded receipt (`map 209 = 1`) and the strategy has `1` underlying
token (`1 ≥ amount = 1`). Calling `IdleCreditVault.claimWithdrawRequest` reverts because
`_transferFundedClaim` computes `balance - defaultRecoveryReserve` (`1 - 2`), which underflows! -/
theorem unbacked_funded_claim_reverts_CE :
    let ctx := Links.paretoCtx (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3)
    let user := Core.Address.ofNat 1
    let s := unbackedFundedState
    ¬ ActiveReserveBound s ∧
    s.readMap 209 user = 1 ∧
    ubal s (s.readAddrSlot 204) s.thisAddress = 1 ∧
    s.readSlot 222 = 2 ∧
    (∀ amount t, IdleCreditVault.claimWithdrawRequest ctx user s ≠ .success amount t) := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · unfold ActiveReserveBound
    decide +kernel
  · intro amount t h
    have hok : okB ((IdleCreditVault.claimWithdrawRequest
        (Links.paretoCtx (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3))
        (Core.Address.ofNat 1)).run unbackedFundedState) = false := by
      decide +kernel
    have hrun := run_success_iff.mpr h
    rw [hrun] at hok
    contradiction

/-- State with a finalized default (`slot 225 = 1`), `sender = idleCDO` (`4`), and a post-default
request (`map 227 user = 1`), where `defaultRecoveryReserve` (slot 222) is `3` while the strategy's
underlying balance is only `1` (`¬ ActiveReserveBound`). -/
def unbackedRecoveryState : ContractState :=
  { (((fundedWitnessState.writeSlot 225 1).writeSlot 222 3).writeMap 227 (Core.Address.ofNat 1) 1)
    with sender := Core.Address.ofNat 4 }

/-- Counterexample 2 (Violation of Post-State `ReserveBound` when `InvFacts.reserve` is omitted):
On `unbackedRecoveryState`, `ActiveReserveBound` does not hold (`reserve = 3 > 1 = balance`).
`claimWithdrawRequest` succeeds and pays `1` underlying from the recovery reserve, leaving
`t.readSlot 222 = 2 > 0 = ubal t U t.thisAddress`, so the post-state violates `ActiveReserveBound t`
(and any subsequent funded or recovery claim cannot be backed by the strategy's cash). -/
theorem unbacked_reserve_post_violates_ReserveBound_CE :
    let ctx := Links.paretoCtx (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3)
    let user := Core.Address.ofNat 1
    let s := unbackedRecoveryState
    ¬ ActiveReserveBound s ∧
    ∃ t,
      IdleCreditVault.claimWithdrawRequest ctx user s = .success 1 t ∧
      t.readSlot 222 = 2 ∧
      ubal t (t.readAddrSlot 204) t.thisAddress = 0 ∧
      ¬ ActiveReserveBound t := by
  refine ⟨by unfold ActiveReserveBound; decide +kernel, ?_⟩
  have hExec : ∃ t, IdleCreditVault.claimWithdrawRequest
      (Links.paretoCtx (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3))
      (Core.Address.ofNat 1) unbackedRecoveryState = .success 1 t := by
    apply resultValue_success
    decide +kernel
  obtain ⟨t, ht⟩ := hExec
  have hSU : unbackedRecoveryState.thisAddress.toNat ≠ (unbackedRecoveryState.readAddrSlot 204).toNat := by
    decide +kernel
  have hres := (claimWithdrawRequest_reserve hSU ht).1
  have hrec : withdrawRecoveryPayout unbackedRecoveryState (Core.Address.ofNat 1) = 1 := by
    decide +kernel
  have ht222 : t.readSlot 222 = 2 := by
    change t.readSlot IdleCreditVault.defaultRecoveryReserve.slot = 2
    rw [hres, hrec]
    decide +kernel
  have hw := claimWithdrawRequest_wiring hSU ht
  obtain ⟨recAmt, lossAmt, fundAmt, hsum, hbal⟩ := claimWithdrawRequest_balances hSU ht
  have hp := (claimWithdrawRequest_success hSU ht).2
  have hubal0 : ubal t (t.readAddrSlot 204) t.thisAddress = 0 := by
    rw [hw.1, hw.2.2 204]
    rcases hp with ⟨_, _, hpPost⟩ | ⟨_, _, _, _, _, hd, _, _, _⟩
    · have hb := postDefaultClaimPost_balances hpPost unbackedRecoveryState.thisAddress
      rw [hb]
      decide +kernel
    · rcases hd with ⟨h0, _, _⟩ | ⟨_, h0, _⟩
      · exfalso; revert h0; decide +kernel
      · exfalso; revert h0; decide +kernel
  have hnot : ¬ ActiveReserveBound t := by
    unfold ActiveReserveBound
    rw [ht222, hubal0]
    decide +kernel
  exact ⟨t, ht, ht222, hubal0, hnot⟩

/-! ## Section 7: Kernel-Checked Joint Non-Vacuity Witnesses under `InvFacts` (Part e) -/

namespace Witness

open Steps.Witness

/-- Helper: any `ClosureInvD` state with `isEpochRunning == 0`, either `epochEndDate == 0`
or `defaulted ≠ 0`, and `collectedInstantWithdrawFunds == 0` (slot `212 = 0`) satisfies
the full `InvFacts` bundle (`closureInvD_facts_partial`). -/
theorem invFacts_of_closureInvD_closed_or_defaulted {s : ContractState}
    (hc : ClosureInvD s)
    (hnotrun : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0)
    (hclosed_or_def : s.readSlot IdleCDOEpochVariant.epochEndDate.slot = 0 ∨
                      s.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0)
    (h212 : (s.storageWords (.contractSlot (strategyOf s).toNat 212)).val = 0) :
    InvFacts s := by
  apply closureInvD_facts_partial hc
  · intro hrun
    exact absurd hnotrun hrun
  · intro hopen hdef
    rcases hclosed_or_def with h0 | hne
    · exact absurd h0 hopen
    · exact absurd hdef hne
  · intro hne212
    exact absurd h212 hne212

/-- Stopping `isEpochRunning` (`writeSlot isEpochRunning.slot 0`) on a `ClosureInvD` state
preserves `ClosureInvD`. -/
theorem closureInvD_stop_running {s : ContractState}
    (hi : ClosureInvD s) :
    ClosureInvD (s.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0) := by
  let t := s.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0
  have ha : AddrKeep s t := AddrKeep.writeSlot s IdleCDOEpochVariant.isEpochRunning.slot 0
  have hslots (c n : Nat) : t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
    simp [t, ContractState.storageWords_writeSlot]
  have hmaps (c : Nat) (k : StorageKey) : t.storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
    simp [t, ContractState.storageWords_writeSlot]
  have hscalar (n : Nat) (hn : n ≠ IdleCDOEpochVariant.isEpochRunning.slot) : t.readSlot n = s.readSlot n :=
    ContractState.readSlot_writeSlot_other _ hn _
  have hd : DeployState t := deployState_of_parkedKeep hi.1.1.1.1 ha
    (hscalar _ (by decide +kernel)) hslots hmaps
  have haa : aaOf t = aaOf s := rfl
  have hbb : bbOf t = bbOf s := rfl
  have hst : strategyOf t = strategyOf s := rfl
  have htok : tokenOf t = tokenOf s := rfl
  have hc : t.thisAddress = s.thisAddress := rfl
  have hsup (tr : Address) : Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hc]
    split
    · exact hscalar _ (by decide +kernel)
    · exact hslots _ _
  have hp4 : Phase4InvD t := by
    refine ⟨hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold EmptyOrCheckpoint Checkpoint; rw [haa, hsup, hscalar _ (by decide +kernel), hscalar _ (by decide +kernel)]; exact hi.1.1.1.2.aa
    · unfold EmptyOrCheckpoint Checkpoint; rw [hbb, hsup, hscalar _ (by decide +kernel), hscalar _ (by decide +kernel)]; exact hi.1.1.1.2.bb
    · unfold FeeBound; rw [hscalar _ (by decide +kernel)]; exact hi.1.1.1.2.fee
    · have hf := hi.1.1.1.2.apr0
      unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal at hf ⊢
      simp_rw [hst, hmaps, hslots, hscalar IdleCDOEpochVariant.defaulted.slot (by decide +kernel)]
      exact hf
    · have hf := hi.1.1.1.2.no_orphans
      unfold NoOrphanReceipts receiptShareBasis at hf ⊢
      simp_rw [hst, hmaps]
      exact hf
    · have hf := hi.1.1.1.2.instant_epochs
      unfold instantEpochBucket instantReceipt at hf ⊢
      simp_rw [hst, hmaps]
      exact hf
    · have hf := hi.1.1.1.2.reserve
      unfold ReserveBound at hf ⊢
      simp_rw [hst, htok, hmaps, hslots]
      exact hf
    · have hf := hi.1.1.1.2.cdo_no_receipts
      unfold CdoNoReceipts receiptShareBasis at hf ⊢
      simp_rw [hc, hst, hmaps]
      exact hf
    · have hf := hi.1.1.1.2.stamp_range
      unfold APR0StampRange at hf ⊢
      simp_rw [hst, hmaps, hslots]
      exact hf
    · have hf := hi.1.1.1.2.closed_pool
      unfold ClosedPoolAPR0 openAPR0Principal at hf ⊢
      simp_rw [hst, hmaps, hslots, hscalar IdleCDOEpochVariant.epochEndDate.slot (by decide +kernel), hscalar IdleCDOEpochVariant.defaulted.slot (by decide +kernel)]
      exact hf
  have hr : RunningPaused t := by
    intro hrun
    exfalso
    exact hrun (ContractState.readSlot_writeSlot_same s IdleCDOEpochVariant.isEpochRunning.slot 0)
  have ho := InvD.ofPhase4 hp4 hr (by simpa only [haa, hbb] using hi.1.1.1.2.tranches_distinct)
  have htc (tr : Address) (hp : TokenConsistency s tr 0 2) : TokenConsistency t tr 0 2 := by
    constructor
    · simpa only [hslots, hmaps] using hp.balances_le_supply
    · exact (t.storageWords (.contractSlot tr.toNat 2)).isLt
  have ht : TrancheConsistency t := ⟨htc _ hi.1.1.2.aa, htc _ hi.1.1.2.bb⟩
  have hp : DefaultPhase t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hrec
      rw [hst, hslots, hslots]
      exact hi.1.2.finalized_epoch (by simpa only [recoveryFinalized, hst, hslots] using hrec)
    · intro hrec
      rw [hscalar IdleCDOEpochVariant.defaulted.slot (by decide +kernel)]
      exact hi.1.2.finalized_defaulted (by simpa only [recoveryFinalized, hst, hslots] using hrec)
    · intro _
      exact ContractState.readSlot_writeSlot_same s IdleCDOEpochVariant.isEpochRunning.slot 0
    · intro hdef hrec
      rw [hscalar IdleCDOEpochVariant.epochEndDate.slot (by decide +kernel)]
      rw [hscalar IdleCDOEpochVariant.defaulted.slot (by decide +kernel)] at hdef
      exact hi.1.2.unfinalized_open hdef (fun hr' => hrec (by simpa only [recoveryFinalized, hst, hslots] using hr'))
  refine ⟨⟨⟨ho, ht⟩, hp⟩, ?_⟩
  apply lossPriceEpochs_transport hi.2
  · intro e; rw [hst]; exact hmaps _ _
  · rw [hst, hslots]

/-- Funded normal claim witness state with `isEpochRunning = 0`. -/
def normalBefore : ContractState :=
  InvClaimsWitness.before.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0

/-- Instant claim witness state with `isEpochRunning = 0`. -/
def instantBefore : ContractState :=
  TrancheWitness.claimBefore.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0

/-- `InvFacts` holds on `normalBefore` (funded normal claim witness, closed epoch). -/
theorem normal_before_invFacts : InvFacts normalBefore :=
  invFacts_of_closureInvD_closed_or_defaulted
    (closureInvD_stop_running InvClaimsWitness.before_ClosureInvD)
    (by decide +kernel)
    (Or.inl (by decide +kernel))
    (by decide +kernel)

/-- `InvFacts` holds on `InvClaimsDefaultWitness.before post` (funded normal claim in unfinalized
default for `post = false` and post-default 1:1 recovery claim for `post = true`). -/
theorem default_before_invFacts (post : Bool) : InvFacts (InvClaimsDefaultWitness.before post) :=
  invFacts_of_closureInvD_closed_or_defaulted
    (InvClaimsDefaultWitness.before_ClosureInvD post)
    (by cases post <;> decide +kernel)
    (Or.inr (by cases post <;> decide +kernel))
    (by cases post <;> decide +kernel)

/-- `InvFacts` holds on `instantBefore` (instant claim witness, closed epoch). -/
theorem instant_before_invFacts : InvFacts instantBefore :=
  invFacts_of_closureInvD_closed_or_defaulted
    (closureInvD_stop_running DefaultPhaseWitness.claim_ClosureInvD)
    (by decide +kernel)
    (Or.inl (by decide +kernel))
    (by decide +kernel)

/-- Joint non-vacuity witness 1: CDO & Strategy normal funded `claimWithdrawRequest` under `InvFacts`,
transferring nonzero amount (`200`), clearing `map 209 user = 0`, preserving `ReserveBound`,
and where a second immediate call transfers `0` underlying. -/
theorem claim1_normal_funded_joint_witness :
    ∃ (s t q : ContractState) (amount : Uint256),
      InvFacts s ∧
      RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      amount = 200 ∧
      s.storageWords (.scoped (strategyOf s).toNat (.map 209 s.sender)) = 200 ∧
      IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t ∧
      IdleCreditVault.claimWithdrawRequest ctx s.sender
        (s.enterHop s.thisAddress (strategyOf s)) = .success amount q ∧
      t = s.exitHop q s.thisAddress (strategyOf s) ∧
      t.storageWords (.scoped (strategyOf t).toNat (.map 209 s.sender)) = 0 ∧
      ReserveBound s ∧
      ReserveBound t := by
  let s := normalBefore
  have hi : InvFacts s := normal_before_invFacts
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc, hs, ht]
    exact pareto_refines cdo strat tok
  have hok : okB ((IdleCDOEpochVariant.claimWithdrawRequest ctx).run s) = true := by decide +kernel
  obtain ⟨v, t, hrun⟩ := ok_of_okB hok
  cases v
  have hcall := run_success_iff.mp hrun
  have hmain := claim1_cdo_claimWithdrawRequest hi hcall
  obtain ⟨amount, q, hq, hteq, hcl, _, _, _⟩ := hmain.2.2
  have hv : (match (IdleCreditVault.claimWithdrawRequest ctx s.sender).run
      (s.enterHop s.thisAddress (strategyOf s)) with
      | .success a _ => a | .revert _ _ => 0) = 200 := by decide +kernel
  rw [run_success_iff.mpr hq] at hv
  dsimp only at hv
  have hpre209 : s.storageWords (.scoped (strategyOf s).toNat (.map 209 s.sender)) = 200 := by
    decide +kernel
  have hpost209 : t.storageWords (.scoped (strategyOf t).toNat (.map 209 s.sender)) = 0 := by
    rcases hcl with ⟨h225, _, _⟩ | ⟨_, hc209, _, _⟩
    · exfalso; revert h225; decide +kernel
    · exact hc209
  exact ⟨s, t, q, amount, hi, href, hv, hpre209, hcall, hq, hteq, hpost209, hmain.1, hmain.2.1⟩

/-- Joint non-vacuity witness 2: CDO & Strategy defaulted/post-default `claimWithdrawRequest`
under `InvFacts` for both `post = false` (unfinalized default claim clearing `209` and preserving
`defaultRecoveryReserve = 200`) and `post = true` (post-default 1:1 recovery claim
clearing `227` and decrementing `defaultRecoveryReserve` from `200` to `0`). -/
theorem claim1_normal_default_joint_witness (post : Bool) :
    ∃ (s t q : ContractState) (amount : Uint256),
      InvFacts s ∧
      RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      amount = 200 ∧
      s.storageWords (.contractSlot (strategyOf s).toNat 222) = 200 ∧
      IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t ∧
      IdleCreditVault.claimWithdrawRequest ctx s.sender
        (s.enterHop s.thisAddress (strategyOf s)) = .success amount q ∧
      t = s.exitHop q s.thisAddress (strategyOf s) ∧
      t.storageWords (.contractSlot (strategyOf t).toNat 222) = (if post then 0 else 200) ∧
      ReserveBound s ∧
      ReserveBound t := by
  let s := InvClaimsDefaultWitness.before post
  have hi : InvFacts s := default_before_invFacts post
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by cases post <;> decide +kernel
    have hs : strategyOf s = strat := by cases post <;> decide +kernel
    have ht : tokenOf s = tok := by cases post <;> decide +kernel
    rw [hc, hs, ht]
    exact pareto_refines cdo strat tok
  have hok : okB ((IdleCDOEpochVariant.claimWithdrawRequest ctx).run s) = true := by
    cases post <;> decide +kernel
  obtain ⟨v, t, hrun⟩ := ok_of_okB hok
  cases v
  have hcall := run_success_iff.mp hrun
  have hmain := claim1_cdo_claimWithdrawRequest hi hcall
  obtain ⟨amount, q, hq, hteq, _, _, hresDec, _⟩ := hmain.2.2
  have hv : (match (IdleCreditVault.claimWithdrawRequest ctx s.sender).run
      (s.enterHop s.thisAddress (strategyOf s)) with
      | .success a _ => a | .revert _ _ => 0) = 200 := by
    cases post <;> decide +kernel
  rw [run_success_iff.mpr hq] at hv
  dsimp only at hv
  have hpre222 : s.storageWords (.contractSlot (strategyOf s).toNat 222) = 200 := by
    cases post <;> decide +kernel
  have hrec : withdrawRecoveryPayout (s.enterHop s.thisAddress (strategyOf s)) s.sender =
      (if post then 200 else 0) := by
    cases post <;> decide +kernel
  have hpost222 : t.storageWords (.contractSlot (strategyOf t).toNat 222) = (if post then 0 else 200) := by
    rw [hresDec, hpre222, hrec]
    cases post <;> decide +kernel
  exact ⟨s, t, q, amount, hi, href, hv, hpre222, hcall, hq, hteq, hpost222, hmain.1, hmain.2.1⟩

/-- Joint non-vacuity witness 3: CDO & Strategy `claimInstantWithdrawRequest` under `InvFacts`,
clearing `map 210 s.sender = 0` from `200`, preserving `ReserveBound`, and where a second
immediate strategy call succeeds and leaves all underlying balances unchanged. -/
theorem claim1_instant_joint_witness :
    ∃ (s t q w : ContractState),
      InvFacts s ∧
      RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.storageWords (.scoped (strategyOf s).toNat (.map 210 s.sender)) = 200 ∧
      IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () t ∧
      IdleCreditVault.claimInstantWithdrawRequest ctx s.sender
        (s.enterHop s.thisAddress (strategyOf s)) = .success () q ∧
      t = s.exitHop q s.thisAddress (strategyOf s) ∧
      t.storageWords (.scoped (strategyOf t).toNat (.map 210 s.sender)) = 0 ∧
      IdleCreditVault.claimInstantWithdrawRequest ctx s.sender q = .success () w ∧
      (∀ a : Address, ubal w (q.readAddrSlot 204) a = ubal q (q.readAddrSlot 204) a) ∧
      ReserveBound s ∧
      ReserveBound t := by
  let s := instantBefore
  have hi : InvFacts s := instant_before_invFacts
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc, hs, ht]
    exact pareto_refines cdo strat tok
  have hok : okB ((IdleCDOEpochVariant.claimInstantWithdrawRequest ctx).run s) = true := by
    decide +kernel
  obtain ⟨v, t, hrun⟩ := ok_of_okB hok
  cases v
  have hcall := run_success_iff.mp hrun
  have hmain := claim1_cdo_claimInstantWithdrawRequest hi hcall
  obtain ⟨q, hq, hteq, hc210, _, _, _, _⟩ := hmain.2.2
  have hpre210 : s.storageWords (.scoped (strategyOf s).toNat (.map 210 s.sender)) = 200 := by
    decide +kernel
  -- Run a second immediate call on q!
  have hok2 : okB (match (IdleCreditVault.claimInstantWithdrawRequest ctx s.sender).run
      (s.enterHop s.thisAddress (strategyOf s)) with
      | .success _ q' => (IdleCreditVault.claimInstantWithdrawRequest ctx s.sender).run q'
      | .revert msg st => .revert msg st) = true := by
    decide +kernel
  rw [run_success_iff.mpr hq] at hok2
  dsimp only at hok2
  obtain ⟨v2, w, hrun2⟩ := ok_of_okB hok2
  cases v2
  have hq2 := run_success_iff.mp hrun2
  have hSU := (enterHop_activeReserve_of_invFacts hi).1
  have hsecond := strategy_claimInstantWithdrawRequest_second_call_zero hSU hq hq2
  exact ⟨s, t, q, w, hi, href, hpre210, hcall, hq, hteq, hc210, hq2, hsecond.2.1, hmain.1, hmain.2.1⟩

end Witness

end ParetoCreditVault.Audit.Verity.Source.G4Claim
