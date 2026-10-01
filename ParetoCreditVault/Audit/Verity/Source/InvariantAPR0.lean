import ParetoCreditVault.Audit.Verity.Source.Steps.RequestLinks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Push

/-! APR0 phase and stamp induction over the merged generated request summaries.
Overflow bounds are extracted from actual successful generated execution. -/

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Steps
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- The current principal observed in active strategy coordinates. -/
def activeOpenPrincipal (s : ContractState) (u : Address) : Nat :=
  if s.readMapChain 219 [u.toNat] 1 = s.readSlot 216 then
    (s.readMapChain 219 [u.toNat] 0).val else 0

/-- Lazy settlement changes old receipts but does not advance the epoch. -/
theorem settlement_epoch (s : ContractState) (user : Address) :
    (apr0SettledState s user).readSlot 216 = s.readSlot 216 := by
  unfold apr0SettledState
  dsimp only
  split_ifs <;> simp

/-- A settlement clears only older principal. Every current-epoch principal
observation remains unchanged, including addresses other than the user. -/
theorem settlement_openPrincipal (s : ContractState) (user u : Address) :
    activeOpenPrincipal (apr0SettledState s user) u = activeOpenPrincipal s u := by
  unfold apr0SettledState
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rename_i hp he
      have hne : s.readMapChain 219 [user.toNat] 1 ≠ s.readSlot 216 := by
        intro hEq
        apply he
        rw [hEq]
        change (s.readSlot 216).val ≤ (s.readSlot 216).val
        exact Nat.le_refl _
      have hEpochne : s.readSlot 216 ≠ 0 := by
        intro hzero
        apply he
        change (s.readSlot 216).val ≤ (s.readMapChain 219 [user.toNat] 1).val
        rw [hzero]
        exact Nat.zero_le _
      by_cases hu : u = user
      · subst u
        split_ifs <;> simp_all [activeOpenPrincipal]
        all_goals (intro hzero; rw [← hzero]; rfl)
      · have hun : u.toNat ≠ user.toNat := fun h => hu (Core.Address.toNat_injective _ _ h)
        split_ifs <;> simp_all [activeOpenPrincipal]

/-- The full-address current-principal sum is unchanged by the merged lazy
settlement summary. This is the first component of normal request induction. -/
theorem settlement_openSum (s : ContractState) (user : Address) :
    (∑ u : Fin (2 ^ 160), activeOpenPrincipal (apr0SettledState s user) (Core.Address.ofNat u.val)) =
      ∑ u : Fin (2 ^ 160), activeOpenPrincipal s (Core.Address.ofNat u.val) := by
  simp_rw [settlement_openPrincipal]
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Bounded source stamps ensure that lazy settlement either clears the
user principal or leaves principal stamped in the current epoch. -/
theorem settled_zero_or_current (s : ContractState) (user : Address)
    (hr : (s.readMapChain 219 [user.toNat] 1).val ≤ (s.readSlot 216).val) :
    (apr0SettledState s user).readMapChain 219 [user.toNat] 0 = 0 ∨
      (apr0SettledState s user).readMapChain 219 [user.toNat] 1 = s.readSlot 216 := by
  unfold apr0SettledState
  dsimp only
  split
  · left
    simpa only [beq_iff_eq] using (by assumption : (s.readMapChain 219 [user.toNat] 0 == 0) = true)
  · split
    · right
      apply Core.Uint256.ext
      have hge : (s.readSlot 216).val ≤ (s.readMapChain 219 [user.toNat] 1).val := by
        simpa only [Core.Uint256.le_def] using (by assumption : s.readSlot 216 ≤ s.readMapChain 219 [user.toNat] 1)
      omega
    · left
      split_ifs <;> simp

/-- A normal APR0 request cannot retain a future stamp under clause (i).
This is a property of the merged summary, independent of word-addition bounds. -/
theorem request_stamp_current (s : ContractState) (amount : Uint256) (user : Address)
    (hr : (s.readMapChain 219 [user.toNat] 1).val ≤ (s.readSlot 216).val) :
    (apr0RequestState s amount user).readMapChain 219 [user.toNat] 1 = s.readSlot 216 := by
  have hz := settled_zero_or_current s user hr
  have he := settlement_epoch s user
  unfold apr0RequestState
  dsimp only
  rcases hz with hz | hz
  · simp [hz,he]
  · by_cases hp : (apr0SettledState s user).readMapChain 219 [user.toNat] 0 = 0
    · simp [hp,he]
    · simp [hp,hz]
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Steps
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem request_epoch (s : ContractState) (amount : Uint256) (user : Address) :
    (apr0RequestState s amount user).readSlot 216 = s.readSlot 216 := by
  unfold apr0RequestState
  dsimp only
  rw [ContractState.readSlot_writeSlot_other _ (by decide),ContractState.readSlot_writeMapChain]
  simp only [beq_iff_eq]
  by_cases hp : (apr0SettledState s user).readMapChain 219 [user.toNat] 0 = 0
  · rw [if_pos hp,ContractState.readSlot_writeMapChain]
    exact settlement_epoch s user
  · rw [if_neg hp]
    exact settlement_epoch s user

theorem request_principal (s : ContractState) (amount : Uint256) (user : Address) :
    (apr0RequestState s amount user).readMapChain 219 [user.toNat] 0 =
      EVM.Uint256.add ((apr0SettledState s user).readMapChain 219 [user.toNat] 0) amount := by
  unfold apr0RequestState
  dsimp only
  split_ifs <;> simp

theorem request_foreign_words (s : ContractState) (amount : Uint256) (user u : Address) (o : Nat)
    (hu : u ≠ user) :
    (apr0RequestState s amount user).readMapChain 219 [u.toNat] o =
      (apr0SettledState s user).readMapChain 219 [u.toNat] o := by
  have hun : u.toNat ≠ user.toNat := fun h => hu (Core.Address.toNat_injective _ _ h)
  unfold apr0RequestState
  dsimp only
  split_ifs <;> simp [hun]

theorem settled_principal_is_open (s : ContractState) (user : Address)
    (hr : (s.readMapChain 219 [user.toNat] 1).val ≤ (s.readSlot 216).val) :
    ((apr0SettledState s user).readMapChain 219 [user.toNat] 0).val = activeOpenPrincipal s user := by
  have hcurrent : activeOpenPrincipal (apr0SettledState s user) user =
      ((apr0SettledState s user).readMapChain 219 [user.toNat] 0).val := by
    rcases settled_zero_or_current s user hr with hz | hz
    · simp [activeOpenPrincipal,hz]
    · simp [activeOpenPrincipal,settlement_epoch,hz]
  rw [settlement_openPrincipal] at hcurrent
  exact hcurrent.symm

/-- Checked principal addition increases the current user principal by the
request amount. No future-stamp case remains under clause (i). -/
theorem request_user_delta (s : ContractState) (amount : Uint256) (user : Address)
    (hr : (s.readMapChain 219 [user.toNat] 1).val ≤ (s.readSlot 216).val)
    (hb : ((apr0SettledState s user).readMapChain 219 [user.toNat] 0).val + amount.val < Core.Uint256.modulus) :
    activeOpenPrincipal (apr0RequestState s amount user) user = activeOpenPrincipal s user + amount.val := by
  change (if (apr0RequestState s amount user).readMapChain 219 [user.toNat] 1 =
    (apr0RequestState s amount user).readSlot 216 then
    ((apr0RequestState s amount user).readMapChain 219 [user.toNat] 0).val else 0) = _
  rw [request_stamp_current s amount user hr,request_epoch]
  simp only [ite_true]
  rw [request_principal,Core.Uint256.addNoWrap hb,settled_principal_is_open s user hr]

theorem request_foreign_open (s : ContractState) (amount : Uint256) (user u : Address)
    (hu : u ≠ user) :
    activeOpenPrincipal (apr0RequestState s amount user) u = activeOpenPrincipal s u := by
  change (if (apr0RequestState s amount user).readMapChain 219 [u.toNat] 1 =
    (apr0RequestState s amount user).readSlot 216 then
    ((apr0RequestState s amount user).readMapChain 219 [u.toNat] 0).val else 0) = _
  rw [request_epoch,request_foreign_words s amount user u 1 hu,
    request_foreign_words s amount user u 0 hu,← settlement_epoch s user]
  exact settlement_openPrincipal s user u

/-- Full-domain delta for normal-request APR0 principal. This is summed over
all addresses, using the generated model's injective 160-bit address index. -/
theorem request_openSum_delta (s : ContractState) (amount : Uint256) (user : Address)
    (hr : (s.readMapChain 219 [user.toNat] 1).val ≤ (s.readSlot 216).val)
    (hb : ((apr0SettledState s user).readMapChain 219 [user.toNat] 0).val + amount.val < Core.Uint256.modulus) :
    (∑ u : Fin (2 ^ 160), activeOpenPrincipal (apr0RequestState s amount user) (Core.Address.ofNat u.val)) =
      (∑ u : Fin (2 ^ 160), activeOpenPrincipal s (Core.Address.ofNat u.val)) + amount.val := by
  classical
  let idx : Fin (2 ^ 160) := ⟨user.toNat,user.isLt⟩
  have hidx : Core.Address.ofNat idx.val = user := by
    apply Core.Address.toNat_injective
    exact Nat.mod_eq_of_lt user.isLt
  let f := fun u : Fin (2 ^ 160) => activeOpenPrincipal s (Core.Address.ofNat u.val)
  have hf : ∀ u : Fin (2 ^ 160), activeOpenPrincipal (apr0RequestState s amount user) (Core.Address.ofNat u.val) =
      Function.update f idx (f idx + amount.val) u := by
    intro u
    by_cases he : u = idx
    · subst u
      simp only [hidx]
      rw [Function.update_self]
      simpa [f,hidx] using request_user_delta s amount user hr hb
    · have hne : Core.Address.ofNat u.val ≠ user := by
        intro h
        apply he
        apply Fin.ext
        have hx := congrArg Core.Address.toNat h
        change u.val % (2 ^ 160) = user.toNat at hx
        rw [Nat.mod_eq_of_lt u.isLt] at hx
        exact hx
      rw [request_foreign_open s amount user _ hne,Function.update_of_ne he]
  simp_rw [hf]
  rw [Finset.sum_update_of_mem (Finset.mem_univ idx)]
  have hs := Finset.sum_sdiff (s₁ := {idx}) (s₂ := Finset.univ) (f := f) (by simp)
  simp only [Finset.sum_singleton] at hs
  change _ = (∑ u,f u) + amount.val
  omega
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem settlement_slot (s : ContractState) (user : Address) (n : Nat) :
    (apr0SettledState s user).readSlot n = s.readSlot n := by
  unfold apr0SettledState
  dsimp only
  split_ifs <;> simp

set_option hygiene false in
macro "apr_checked_prim " hs:ident : tactic => `(tactic| first
  | with_reducible (obtain ⟨ha, rfl⟩ := addU_success.mp $hs; have hbound := (safeAddU_some ha).2; obtain rfl := request_add_value ha; clear ha; try clear $hs)
  | request_prim $hs)
set_option hygiene false in
macro "apr_checked_run" : tactic => `(tactic| repeat' (first
  | with_reducible (exact absurd h revertCustomError_not_success)
  | with_reducible (exact absurd hs revertCustomError_not_success)
  | (exfalso; contradiction)
  | (split at hs; apr_checked_prim hs)
  | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h; try apr_checked_prim hs)
  | (split at h)
  | apr_checked_prim h))

/-- Actual generated success supplies both addition bounds used in the
normal-request APR0 delta. The bounds are not added public assumptions. -/
theorem request_checked_bounds (amount : Uint256) (user : Address)
    {s t : ContractState} {v : Unit}
    (h : IdleCreditVault._requestWithdrawApr0 amount user s = .success v t) :
    ((apr0SettledState s user).readMapChain 219 [user.toNat] 0).val + amount.val < Core.Uint256.modulus ∧
      (s.readSlot 218).val + amount.val < Core.Uint256.modulus := by
  simp only [IdleCreditVault._requestWithdrawApr0,IdleCreditVault.structMember,
    IdleCreditVault.setStructMember,bind_assoc_c,pure_bind_c] at h
  apr_checked_run
  all_goals obtain rfl := settleApr0_success user (by assumption)
  all_goals simp_all [IdleCreditVault.epochNumber,IdleCreditVault.apr0TotalPrincipal,settlement_slot]
  all_goals have hmax : Core.MAX_UINT256 < Core.Uint256.modulus := by decide +kernel
  all_goals omega
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def ActiveAPR0Accounting (s : ContractState) : Prop :=
  (s.readSlot 218).val = ∑ u : Fin (2 ^ 160), activeOpenPrincipal s (Core.Address.ofNat u.val)

def ActivePhaseAccounting (s : ContractState) (defaulted : Uint256) : Prop :=
  (defaulted = 0 → ActiveAPR0Accounting s) ∧
  (defaulted ≠ 0 → (s.readSlot 218).val ≤ ∑ u : Fin (2 ^ 160), activeOpenPrincipal s (Core.Address.ofNat u.val))

theorem request_total (s : ContractState) (amount : Uint256) (user : Address) :
    (apr0RequestState s amount user).readSlot 218 = EVM.Uint256.add (s.readSlot 218) amount := by
  unfold apr0RequestState
  dsimp only
  rw [ContractState.readSlot_writeSlot_same,settlement_slot]

/-- Generated APR0 helper success preserves the pre-default equality and
post-default inequality; default phase is a caller-world observation. -/
theorem request_success_preserves_phase {s t : ContractState} {amount : Uint256}
    {user : Address} {v : Unit} (defaulted : Uint256)
    (hi : ActivePhaseAccounting s defaulted)
    (hr : (s.readMapChain 219 [user.toNat] 1).val ≤ (s.readSlot 216).val)
    (h : IdleCreditVault._requestWithdrawApr0 amount user s = .success v t) :
    ActivePhaseAccounting t defaulted := by
  have hb := request_checked_bounds amount user h
  obtain rfl := requestWithdrawApr0_success amount user h
  constructor
  · intro hd
    unfold ActiveAPR0Accounting
    rw [request_total,Core.Uint256.addNoWrap hb.2,request_openSum_delta s amount user hr hb.1]
    exact congrArg (fun n : Nat => n + amount.val) (hi.1 hd)
  · intro hd
    rw [request_total,Core.Uint256.addNoWrap hb.2,request_openSum_delta s amount user hr hb.1]
    exact Nat.add_le_add_right (hi.2 hd) amount.val
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def ActiveStampRange (s : ContractState) : Prop := ∀ u : Address,
  (s.readMapChain 219 [u.toNat] 1).val ≤ (s.readSlot 216).val ∧
  (s.readMapChain 219 [u.toNat] 0 = 0 → s.readMapChain 219 [u.toNat] 1 = 0)

theorem settlement_preserves_stampRange (s : ContractState) (user : Address)
    (hi : ActiveStampRange s) : ActiveStampRange (apr0SettledState s user) := by
  intro u
  unfold apr0SettledState
  dsimp only
  split
  · exact hi u
  · split
    · exact hi u
    · by_cases hu : u = user
      · subst u
        split_ifs <;> simp
      · have hun : u.toNat ≠ user.toNat := fun h => hu (Core.Address.toNat_injective _ _ h)
        split_ifs <;> simpa [hun] using hi u

/-- A nonzero checked APR0 request preserves both the stamp bound and
principal-zero stamp clearing, as required at normal public request arms. -/
theorem request_success_preserves_stampRange {s t : ContractState} {amount : Uint256}
    {user : Address} {v : Unit} (hi : ActiveStampRange s) (ha : amount ≠ 0)
    (h : IdleCreditVault._requestWithdrawApr0 amount user s = .success v t) : ActiveStampRange t := by
  have hb := (request_checked_bounds amount user h).1
  obtain rfl := requestWithdrawApr0_success amount user h
  intro u
  by_cases hu : u = user
  · subst u
    constructor
    · rw [request_stamp_current s amount user (hi user).1,request_epoch]
    · intro hp
      have hval := congrArg Core.Uint256.val hp
      rw [request_principal,Core.Uint256.addNoWrap hb] at hval
      have haZero : amount.val = 0 := by change _ = 0 at hval; omega
      exact False.elim (ha (Core.Uint256.ext haZero))
  · have hs := settlement_preserves_stampRange s user hi u
    simpa only [request_foreign_words s amount user u 1 hu,
      request_foreign_words s amount user u 0 hu,request_epoch,settlement_epoch] using hs
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
open scoped BigOperators

/-- Transport the APR0 clauses across a generated operation that frames its
aggregate, epoch and user principal/stamp words. -/
theorem phase_of_frame {s t : ContractState} (defaulted : Uint256)
    (hi : ActivePhaseAccounting s defaulted)
    (htotal : t.readSlot 218 = s.readSlot 218)
    (hepoch : t.readSlot 216 = s.readSlot 216)
    (hwords : ∀ u : Address, ∀ o : Nat, o ≤ 1 →
      t.readMapChain 219 [u.toNat] o = s.readMapChain 219 [u.toNat] o) :
    ActivePhaseAccounting t defaulted := by
  unfold ActivePhaseAccounting ActiveAPR0Accounting activeOpenPrincipal at *
  simp_rw [htotal,hepoch,hwords _ 0 (by decide),hwords _ 1 (by decide)]
  exact hi

theorem stampRange_of_frame {s t : ContractState}
    (hi : ActiveStampRange s)
    (hepoch : t.readSlot 216 = s.readSlot 216)
    (hwords : ∀ u : Address, ∀ o : Nat, o ≤ 1 →
      t.readMapChain 219 [u.toNat] o = s.readMapChain 219 [u.toNat] o) :
    ActiveStampRange t := by
  intro u
  rw [hwords u 0 (by decide),hwords u 1 (by decide),hepoch]
  exact hi u

/-- Settling older principal keeps the full current-epoch aggregate identity
and the post-default bound. -/
theorem settlement_preserves_phase (s : ContractState) (user : Address)
    (defaulted : Uint256) (hi : ActivePhaseAccounting s defaulted) :
    ActivePhaseAccounting (apr0SettledState s user) defaulted := by
  unfold ActivePhaseAccounting ActiveAPR0Accounting at *
  rw [settlement_slot,settlement_openSum]
  exact hi

theorem settlement_success_preserves_phase {s t : ContractState} {user : Address}
    {v : Unit} (defaulted : Uint256) (hi : ActivePhaseAccounting s defaulted)
    (h : IdleCreditVault._settleApr0 user s = .success v t) :
    ActivePhaseAccounting t defaulted := by
  obtain rfl := settleApr0_success user h
  exact settlement_preserves_phase s user defaulted hi
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
@[simp] theorem moved_readSlot (s : ContractState) (n : Nat) (u : Address) (v : Uint256) (k : Nat) :
    (mapState s n u v).readSlot k = s.readSlot k := by
  change (mapState s n u v).storageWords (.slot k) = s.storageWords (.slot k)
  rw [mapState_storageWords]
  simp
@[simp] theorem moved_readMapChain (s : ContractState) (n : Nat) (u : Address) (v : Uint256)
    (m : Nat) (ks : List Nat) (o : Nat) :
    (mapState s n u v).readMapChain m ks o = s.readMapChain m ks o := by
  change (mapState s n u v).storageWords (.mapChain m ks o) = s.storageWords (.mapChain m ks o)
  rw [mapState_storageWords]
  simp
/-- Settlement's principal effect is independent of its interest-rate and
settled-interest writes. -/
theorem settlement_principal (s : ContractState) (user : Address) :
    (apr0SettledState s user).readMapChain 219 [user.toNat] 0 =
      if s.readMapChain 219 [user.toNat] 0 == 0 then s.readMapChain 219 [user.toNat] 0
      else if s.readMapChain 219 [user.toNat] 1 >= s.readSlot 216 then s.readMapChain 219 [user.toNat] 0 else 0 := by
  unfold apr0SettledState
  dsimp only
  split_ifs <;> simp
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
/-- The APR0 arm of the generated public request supplies the checked
aggregate and settled user-principal bounds. -/
theorem public_request_apr0_bounds {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    (amount : Uint256) (user : Address) (principal : Uint256)
    {s t : ContractState} {v : Unit}
    (hcaller : s.sender = cdo) (hne : s.thisAddress ≠ cdo)
    (hinit : s.readSlot 231 ≠ 0) (hamount : amount ≠ 0)
    (hfinal : s.readSlot 225 = 0) (hapr : s.readSlot 217 = 0)
    (hend : s.storageWords (.contractSlot cdo.toNat 290) ≠ 0)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal s = .success v t) :
    ((apr0SettledState s user).readMapChain 219 [user.toNat] 0).val + amount.val < Core.Uint256.modulus ∧
      (s.readSlot 218).val + amount.val < Core.Uint256.modulus := by
  simp only [IdleCreditVault.requestWithdraw,bind_assoc_c,pure_bind_c] at h
  rw [bindM_success] at h
  obtain ⟨u0,s0,hcaller0,h⟩ := h
  obtain ⟨heq0,hcallerAddr⟩ := request_onlyCDO_state hcaller0
  subst s0
  have hwiring : s.readAddrSlot 205 = cdo := hcallerAddr.symm.trans hcaller
  rw [bindM_success] at h
  obtain ⟨u1,s1,hinitial,h⟩ := h
  obtain ⟨ci,ri,heq1⟩ := requestInitialized_success ctx hinitial
  have hi : requestInitializedState s = s := by
    simp [requestInitializedState,IdleCreditVault.defaultRecoveryInitialized,hinit]
  rw [hi] at heq1
  subst s1
  simp [hamount] at h
  rw [bindM_success] at h
  obtain ⟨snd,s2,hsender,h⟩ := h
  obtain ⟨hvs,hss⟩ := msgSender_inv hsender
  subst s2
  subst snd
  rw [bindM_success] at h
  obtain ⟨finalized,s3,hfinalread,h⟩ := h
  obtain ⟨hvf,hsf⟩ := getStorage_inv hfinalread
  subst s3
  subst finalized
  simp [IdleCreditVault.defaultRecoveryFinalized,hfinal] at h
  rw [bindM_success] at h
  obtain ⟨cdo0,s4,hcdo,h⟩ := h
  obtain ⟨hvc,hsc⟩ := getStorageAddr_inv hcdo
  subst s4
  subst cdo0
  rw [bindM_success] at h
  obtain ⟨endDate,s5,hread,h⟩ := h
  have hv := request_endDate_value href (s := withCallsRd s ci ri) (by simpa using hne)
    (by simpa only [withCallsRd_readAddrSlot,IdleCreditVault.idleCDO,hwiring] using hread)
  simp only [withCallsRd_storageWords] at hv
  obtain ⟨ce,re,hse⟩ := request_endDate_frame ctx _ hread
  subst s5
  simp [IdleCreditVault._burn,IdleCreditVault._mint,
    IdleCreditVault._beforeTokenTransfer,IdleCreditVault._afterTokenTransfer,
    IdleCreditVault.structMember,Contracts.emit,bind_assoc_c,pure_bind_c,ite_bind_c] at h
  request_run
  all_goals try (have hb := request_checked_bounds amount user (by assumption); clear h)
  all_goals clear hcaller0 hinitial hsender hfinalread hcdo hread
  all_goals simp_all [IdleCreditVault._balances,IdleCreditVault._totalSupply,
    IdleCreditVault.epochNumber,IdleCreditVault.pendingWithdraws,
    IdleCreditVault.lastWithdrawRequest,IdleCreditVault.unscaledApr,
    IdleCreditVault.withdrawsRequests,IdleCreditVault.withdrawsRequestsByEpoch,
    Contracts.MappingKeyWord.words,ContractState.readSlot_writeSlot_other,ContractState.readSlot_writeSlot_same,settlement_principal,settlement_slot]
  all_goals assumption
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
open scoped BigOperators

theorem request_state_preserves_phase (s : ContractState) (amount : Uint256) (user : Address)
    (defaulted : Uint256) (hi : ActivePhaseAccounting s defaulted)
    (hr : (s.readMapChain 219 [user.toNat] 1).val ≤ (s.readSlot 216).val)
    (hp : ((apr0SettledState s user).readMapChain 219 [user.toNat] 0).val + amount.val < Core.Uint256.modulus)
    (ht : (s.readSlot 218).val + amount.val < Core.Uint256.modulus) :
    ActivePhaseAccounting (apr0RequestState s amount user) defaulted := by
  constructor
  · intro hd
    unfold ActiveAPR0Accounting
    rw [request_total,Core.Uint256.addNoWrap ht,request_openSum_delta s amount user hr hp]
    exact congrArg (fun n : Nat => n + amount.val) (hi.1 hd)
  · intro hd
    rw [request_total,Core.Uint256.addNoWrap ht,request_openSum_delta s amount user hr hp]
    exact Nat.add_le_add_right (hi.2 hd) amount.val

theorem request_state_preserves_stampRange (s : ContractState) (amount : Uint256) (user : Address)
    (hi : ActiveStampRange s) (ha : amount ≠ 0)
    (hp : ((apr0SettledState s user).readMapChain 219 [user.toNat] 0).val + amount.val < Core.Uint256.modulus) :
    ActiveStampRange (apr0RequestState s amount user) := by
  intro u
  by_cases hu : u = user
  · subst u
    constructor
    · rw [request_stamp_current s amount user (hi user).1,request_epoch]
    · intro hz
      have hval := congrArg Core.Uint256.val hz
      rw [request_principal,Core.Uint256.addNoWrap hp] at hval
      have haZero : amount.val = 0 := by change _ = 0 at hval; omega
      exact False.elim (ha (Core.Uint256.ext haZero))
  · have hs := settlement_preserves_stampRange s user hi u
    simpa only [request_foreign_words s amount user u 1 hu,
      request_foreign_words s amount user u 0 hu,request_epoch,settlement_epoch] using hs
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def normalAPR0Basis (s : ContractState) (amount : Uint256) (user : Address)
    (principal endDate : Uint256) : ContractState :=
  let moved := strategyMoveState s principal amount user
  let pending := if endDate == 0 then moved else moved.writeSlot 211 (EVM.Uint256.add (s.readSlot 211) amount)
  mapState pending 215 user (s.readSlot 216)

theorem normalBasis_slot (s : ContractState) (amount : Uint256) (user : Address)
    (principal endDate : Uint256) (n : Nat) (hn : n ≠ 103) (hp : n ≠ 211) :
    (normalAPR0Basis s amount user principal endDate).readSlot n = s.readSlot n := by
  unfold normalAPR0Basis
  dsimp only
  split_ifs <;> simp [strategyMoveState,ContractState.readSlot_writeSlot_other,hn,hp]

theorem normalBasis_words (s : ContractState) (amount : Uint256) (user : Address)
    (principal endDate : Uint256) (u : Address) (o : Nat) :
    (normalAPR0Basis s amount user principal endDate).readMapChain 219 [u.toNat] o = s.readMapChain 219 [u.toNat] o := by
  unfold normalAPR0Basis
  dsimp only
  split_ifs <;> simp [strategyMoveState]

theorem normalBasis_preserves_phase (s : ContractState) (amount : Uint256) (user : Address)
    (principal endDate defaulted : Uint256) (hi : ActivePhaseAccounting s defaulted) :
    ActivePhaseAccounting (normalAPR0Basis s amount user principal endDate) defaulted := by
  apply phase_of_frame defaulted hi
  · exact normalBasis_slot _ _ _ _ _ _ (by decide) (by decide)
  · exact normalBasis_slot _ _ _ _ _ _ (by decide) (by decide)
  · intro u o _; exact normalBasis_words _ _ _ _ _ _ _

theorem normalBasis_preserves_stampRange (s : ContractState) (amount : Uint256) (user : Address)
    (principal endDate : Uint256) (hi : ActiveStampRange s) :
    ActiveStampRange (normalAPR0Basis s amount user principal endDate) := by
  apply stampRange_of_frame hi
  · exact normalBasis_slot _ _ _ _ _ _ (by decide) (by decide)
  · intro u o _; exact normalBasis_words _ _ _ _ _ _ _

theorem normalAPR0_state (s : ContractState) (amount : Uint256) (user : Address)
    (principal endDate : Uint256) (ha : s.readSlot 217 = 0) (hd : endDate ≠ 0) :
    normalWithdrawState s amount user principal endDate =
      apr0RequestState (normalAPR0Basis s amount user principal endDate) amount user := by
  simp [normalWithdrawState,normalAPR0Basis,ha,hd]
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem normalAPR0_state_preserves_domain (s : ContractState) (amount : Uint256) (user : Address)
    (principal endDate defaulted : Uint256)
    (hi : ActivePhaseAccounting s defaulted) (hr : ActiveStampRange s)
    (ha : s.readSlot 217 = 0) (hd : endDate ≠ 0) (hn : amount ≠ 0)
    (hp : ((apr0SettledState s user).readMapChain 219 [user.toNat] 0).val + amount.val < Core.Uint256.modulus)
    (ht : (s.readSlot 218).val + amount.val < Core.Uint256.modulus) :
    ActivePhaseAccounting (normalWithdrawState s amount user principal endDate) defaulted ∧
      ActiveStampRange (normalWithdrawState s amount user principal endDate) := by
  let b := normalAPR0Basis s amount user principal endDate
  have hiB := normalBasis_preserves_phase s amount user principal endDate defaulted hi
  have hrB := normalBasis_preserves_stampRange s amount user principal endDate hr
  have he : (apr0SettledState b user).readMapChain 219 [user.toNat] 0 =
      (apr0SettledState s user).readMapChain 219 [user.toNat] 0 := by
    simp only [b,settlement_principal,normalBasis_words,
      normalBasis_slot s amount user principal endDate 216 (by decide) (by decide)]
  have hpB : ((apr0SettledState b user).readMapChain 219 [user.toNat] 0).val + amount.val < Core.Uint256.modulus := by
    rw [he]; exact hp
  have htB : (b.readSlot 218).val + amount.val < Core.Uint256.modulus := by
    dsimp only [b]
    rw [normalBasis_slot _ _ _ _ _ _ (by decide) (by decide)]
    exact ht
  rw [normalAPR0_state s amount user principal endDate ha hd]
  exact ⟨request_state_preserves_phase b amount user defaulted hiB (hrB user).1 hpB htB,
    request_state_preserves_stampRange b amount user hrB hn hpB⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
/-- Phase and stamp induction at the actual generated public request's APR0
arm. Checked arithmetic is obtained from its execution, not its caller. -/
theorem public_request_apr0_preserves_domain {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    (amount : Uint256) (user : Address) (principal defaulted : Uint256)
    {s t : ContractState} {v : Unit}
    (hi : ActivePhaseAccounting s defaulted) (hr : ActiveStampRange s)
    (hcaller : s.sender = cdo) (hne : s.thisAddress ≠ cdo)
    (hinit : s.readSlot 231 ≠ 0) (hamount : amount ≠ 0)
    (hfinal : s.readSlot 225 = 0) (hapr : s.readSlot 217 = 0)
    (hend : s.storageWords (.contractSlot cdo.toNat 290) ≠ 0)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal s = .success v t) :
    ActivePhaseAccounting t defaulted ∧ ActiveStampRange t := by
  have hb := public_request_apr0_bounds href amount user principal hcaller hne hinit hamount hfinal hapr hend h
  have hd := normalAPR0_state_preserves_domain s amount user principal
    (s.storageWords (.contractSlot cdo.toNat 290)) defaulted hi hr hapr hend hamount hb.1 hb.2
  have he : strategyWithdrawState s amount user principal (s.storageWords (.contractSlot cdo.toNat 290)) =
      normalWithdrawState s amount user principal (s.storageWords (.contractSlot cdo.toNat 290)) := by
    simp [strategyWithdrawState,requestInitializedState,hinit,hamount,hfinal]
  have hj := strategy_requestWithdraw_success href amount user principal hcaller hne (run_success_iff.mpr h)
  rw [he] at hj
  constructor
  · apply phase_of_frame defaulted hd.1
    · rw [hj]; rfl
    · rw [hj]; rfl
    · intro u o _; rw [hj]; rfl
  · apply stampRange_of_frame hd.2
    · rw [hj]; rfl
    · intro u o _; rw [hj]; rfl
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem nonAPR_request_slot (s : ContractState) (amount : Uint256) (user : Address)
    (principal endDate : Uint256) (hinit : s.readSlot 231 ≠ 0)
    (hc : amount = 0 ∨ s.readSlot 225 ≠ 0 ∨ s.readSlot 217 ≠ 0 ∨ endDate = 0)
    (n : Nat) (hn : n ≠ 103) (hp : n ≠ 211) :
    (strategyWithdrawState s amount user principal endDate).readSlot n = s.readSlot n := by
  rcases hc with hz | hf | ha | hd
  all_goals simp_all [strategyWithdrawState,requestInitializedState,normalWithdrawState,strategyMoveState,
    ContractState.readSlot_writeSlot_other]
  all_goals split_ifs <;> simp_all [strategyMoveState,ContractState.readSlot_writeSlot_other]

theorem nonAPR_request_words (s : ContractState) (amount : Uint256) (user : Address)
    (principal endDate : Uint256) (hinit : s.readSlot 231 ≠ 0)
    (hc : amount = 0 ∨ s.readSlot 225 ≠ 0 ∨ s.readSlot 217 ≠ 0 ∨ endDate = 0)
    (u : Address) (o : Nat) :
    (strategyWithdrawState s amount user principal endDate).readMapChain 219 [u.toNat] o = s.readMapChain 219 [u.toNat] o := by
  rcases hc with hz | hf | ha | hd
  all_goals simp_all [strategyWithdrawState,requestInitializedState,normalWithdrawState,strategyMoveState]
  all_goals split_ifs <;> simp_all [strategyMoveState]
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
/-- All successful generated normal-request branches preserve the APR0 phase
and stamp domain when entered from an initialized deployed strategy. -/
theorem public_request_preserves_domain {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    (amount : Uint256) (user : Address) (principal defaulted : Uint256)
    {s t : ContractState} {v : Unit}
    (hi : ActivePhaseAccounting s defaulted) (hr : ActiveStampRange s)
    (hcaller : s.sender = cdo) (hne : s.thisAddress ≠ cdo)
    (hinit : s.readSlot 231 ≠ 0)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal s = .success v t) :
    ActivePhaseAccounting t defaulted ∧ ActiveStampRange t := by
  by_cases hc : amount = 0 ∨ s.readSlot 225 ≠ 0 ∨ s.readSlot 217 ≠ 0 ∨
      s.storageWords (.contractSlot cdo.toNat 290) = 0
  · have hj := strategy_requestWithdraw_success href amount user principal hcaller hne (run_success_iff.mpr h)
    have hslots (n : Nat) (hn : n ≠ 103) (hp : n ≠ 211) : t.readSlot n = s.readSlot n := by
      rw [hj]
      exact nonAPR_request_slot s amount user principal _ hinit hc n hn hp
    have hwords (u : Address) (o : Nat) : t.readMapChain 219 [u.toNat] o = s.readMapChain 219 [u.toNat] o := by
      rw [hj]
      exact nonAPR_request_words s amount user principal _ hinit hc u o
    constructor
    · exact phase_of_frame defaulted hi (hslots 218 (by decide) (by decide))
        (hslots 216 (by decide) (by decide)) (fun u o _ => hwords u o)
    · exact stampRange_of_frame hr (hslots 216 (by decide) (by decide)) (fun u o _ => hwords u o)
  · push_neg at hc
    exact public_request_apr0_preserves_domain href amount user principal defaulted hi hr
      hcaller hne hinit hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 h
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def ActiveClosedPool (s : ContractState) (endDate defaulted : Uint256) : Prop :=
  endDate = 0 → defaulted = 0 → s.readSlot 218 = 0 ∧
    (∑ u : Fin (2 ^ 160), activeOpenPrincipal s (Core.Address.ofNat u.val)) = 0

/-- On the closed-pool arm the generated request skips APR0 and frames the
whole principal bucket, including the full address sum. -/
theorem public_request_preserves_closedPool {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    (amount : Uint256) (user : Address) (principal defaulted : Uint256)
    {s t : ContractState} {v : Unit}
    (hi : ActiveClosedPool s (s.storageWords (.contractSlot cdo.toNat 290)) defaulted)
    (hcaller : s.sender = cdo) (hne : s.thisAddress ≠ cdo) (hinit : s.readSlot 231 ≠ 0)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal s = .success v t) :
    ActiveClosedPool t (s.storageWords (.contractSlot cdo.toNat 290)) defaulted := by
  intro hend hdefault
  have hc : amount = 0 ∨ s.readSlot 225 ≠ 0 ∨ s.readSlot 217 ≠ 0 ∨
      s.storageWords (.contractSlot cdo.toNat 290) = 0 := Or.inr (Or.inr (Or.inr hend))
  have hj := strategy_requestWithdraw_success href amount user principal hcaller hne (run_success_iff.mpr h)
  have hslots (n : Nat) (hn : n ≠ 103) (hp : n ≠ 211) : t.readSlot n = s.readSlot n := by
    rw [hj]
    exact nonAPR_request_slot s amount user principal _ hinit hc n hn hp
  have hwords (u : Address) (o : Nat) : t.readMapChain 219 [u.toNat] o = s.readMapChain 219 [u.toNat] o := by
    rw [hj]
    exact nonAPR_request_words s amount user principal _ hinit hc u o
  unfold activeOpenPrincipal
  simp only [hwords,hslots 216 (by decide) (by decide),hslots 218 (by decide) (by decide)]
  exact hi hend hdefault
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
/-- Moving older principal to settled principal uses generated checked
addition, so the receipt-share basis does not wrap. -/
theorem settlement_checked_principal {s t : ContractState} {user : Address} {v : Unit}
    (hp : s.readMapChain 219 [user.toNat] 0 ≠ 0)
    (he : (s.readMapChain 219 [user.toNat] 1).val < (s.readSlot 216).val)
    (h : IdleCreditVault._settleApr0 user s = .success v t) :
    (s.readMapChain 219 [user.toNat] 2).val + (s.readMapChain 219 [user.toNat] 0).val < Core.Uint256.modulus := by
  simp only [IdleCreditVault._settleApr0,IdleCreditVault.structMember,
    IdleCreditVault.setStructMember,bind_assoc_c,pure_bind_c] at h
  apr_checked_run
  all_goals have hmax : Core.MAX_UINT256 < Core.Uint256.modulus := by decide +kernel
  all_goals simp_all [IdleCreditVault.epochNumber,IdleCreditVault.apr0RateByEpoch]
  all_goals omega
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
/-- Successful settlement conserves principal plus settled principal as
natural numbers; only older principal moves between the two receipt words. -/
theorem settlement_success_principal_sum {s t : ContractState} {user : Address} {v : Unit}
    (h : IdleCreditVault._settleApr0 user s = .success v t) (u : Address) :
    (t.readMapChain 219 [u.toNat] 0).val + (t.readMapChain 219 [u.toNat] 2).val =
      (s.readMapChain 219 [u.toNat] 0).val + (s.readMapChain 219 [u.toNat] 2).val := by
  have hb := fun hp he => settlement_checked_principal (s := s) (user := user) hp he h
  obtain rfl := settleApr0_success user h
  unfold apr0SettledState
  dsimp only
  split
  · rfl
  · rename_i hp
    split
    · rfl
    · rename_i he
      have hp0 : s.readMapChain 219 [user.toNat] 0 ≠ 0 := by simpa using hp
      have he0 : (s.readMapChain 219 [user.toNat] 1).val < (s.readSlot 216).val := by
        change ¬ (s.readSlot 216).val ≤ (s.readMapChain 219 [user.toNat] 1).val at he
        omega
      have hn := Core.Uint256.addNoWrap (hb hp0 he0)
      by_cases hu : u = user
      · subst u
        split_ifs <;> simp [hn,Nat.add_comm]
      · have hun : u.toNat ≠ user.toNat := fun hx => hu (Core.Address.toNat_injective _ _ hx)
        split_ifs <;> simp [hun]
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem request_settlement_principal_sum {s t : ContractState} {user : Address}
    {amount : Uint256} {v : Unit}
    (h : IdleCreditVault._requestWithdrawApr0 amount user s = .success v t) (u : Address) :
    ((apr0SettledState s user).readMapChain 219 [u.toNat] 0).val +
      ((apr0SettledState s user).readMapChain 219 [u.toNat] 2).val =
      (s.readMapChain 219 [u.toNat] 0).val + (s.readMapChain 219 [u.toNat] 2).val := by
  simp only [IdleCreditVault._requestWithdrawApr0,bind_assoc_c,pure_bind_c] at h
  rw [bindM_success] at h
  obtain ⟨v0,s0,hs,h⟩ := h
  have hsum := settlement_success_principal_sum hs u
  obtain rfl := settleApr0_success user hs
  exact hsum

theorem request_settled_principal (s : ContractState) (amount : Uint256) (user u : Address) :
    (apr0RequestState s amount user).readMapChain 219 [u.toNat] 2 =
      (apr0SettledState s user).readMapChain 219 [u.toNat] 2 := by
  unfold apr0RequestState
  dsimp only
  split_ifs <;> simp

/-- APR0 request increases only the recipient's receipt principal by the
requested amount, including settlement of older principal. -/
theorem request_success_principal_sum {s t : ContractState} {user : Address}
    {amount : Uint256} {v : Unit}
    (h : IdleCreditVault._requestWithdrawApr0 amount user s = .success v t) (u : Address) :
    (t.readMapChain 219 [u.toNat] 0).val + (t.readMapChain 219 [u.toNat] 2).val =
      (s.readMapChain 219 [u.toNat] 0).val + (s.readMapChain 219 [u.toNat] 2).val +
        if u = user then amount.val else 0 := by
  have hb := (request_checked_bounds amount user h).1
  have hs := request_settlement_principal_sum h u
  obtain rfl := requestWithdrawApr0_success amount user h
  by_cases hu : u = user
  · subst u
    rw [request_principal,Core.Uint256.addNoWrap hb,request_settled_principal]
    simp only [if_true]
    omega
  · rw [request_foreign_words s amount user u 0 hu,request_settled_principal,if_neg hu,Nat.add_zero]
    exact hs
end ParetoCreditVault.Audit.Verity.Source.Invariant.APR0Closure
