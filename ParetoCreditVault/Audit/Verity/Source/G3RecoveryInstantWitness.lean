import ParetoCreditVault.Audit.Verity.Source.G3RecoveryClaims

/-! Joint support fixture. Two positive normal receipts, coherent full-domain
balance sums, backed reserve, and faithful generated calls. No public-call
reachability from fresh deployment is claimed. -/
namespace ParetoCreditVault.Audit.Verity.Source.G3RecoveryInstantWitness
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant InvInterface Strategy Cdo Steps G3Recovery
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev cdo : Address := 7
abbrev strat : Address := 3
abbrev tok : Address := 4
abbrev first : Address := 8
abbrev second : Address := 10
abbrev owner : Address := 9
abbrev ctx := Links.paretoCtx cdo strat tok

def receipt (u : Address) : Uint256 :=
  if u = first then 20 else if u = second then 30 else 0

def words : StorageKey → Uint256
  | .addr n => if n = 212 ∨ n = 213 then 3 else if n = 207 then 4
      else if n = 214 then 1 else if n = 215 then 2 else if n = 101 then 9 else 0
  | .slot n => if n = IdleCDOEpochVariant.defaulted.slot then 1
      else if n = IdleCDOEpochVariant.epochEndDate.slot then 1000 else 0
  | .contractSlot a n => if a = 3 then
      if n = 103 ∨ n = 222 then 50
      else if n = 212 then 25
      else if n = 223 then 1000000000000000000
      else if n = 216 ∨ n = 231 ∨ n = 224 ∨ n = 225 ∨ n = 1225001 then 1 else 0
      else if a = 4 ∧ n = 2 then 75 else 0
  | .scoped a (.addr n) => if a = 3 then
      if n = 205 then 7 else if n = 201 ∨ n = 204 then 4 else 0
      else if (a = 1 ∨ a = 2) ∧ n = 5 then 7 else 0
  | .scoped a (.map n u) => if a = 3 ∧ (n = 101 ∨ n = 210) then receipt u
      else if a = 4 ∧ n = 0 then if u = strat then 75 else 0 else 0
  | .scoped a (.map2 n u v) => if (a = 4 ∧ n = 1 ∨ a = 3 ∧ n = 102) ∧ u = cdo ∧ v = strat
      then Tokens.ERC20.MAX_UINT256 else 0
  | .scoped a (.mapChain n us off) => if a = 3 ∧ n = 228 ∧ off = 0 then
      if us = [first.toNat,1] then 20 else if us = [second.toNat,1] then 30 else 0
      else 0
  | .scoped a (.mapUint n e) => if a = 3 ∧ n = 229 then if e = 1 then 50 else 0 else 0
  | _ => 0

def before : ContractState :=
  { Verity.defaultState with thisAddress := cdo, sender := owner, storageWords := words }

theorem wiring : DeploymentWiring before := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · constructor <;> (try constructor) <;> decide +kernel

theorem address_injective : Function.Injective (fun u : Fin (2 ^ 160) => Core.Address.ofNat u.val) := by
  intro a b he
  apply Fin.ext
  have hv := congrArg Core.Address.toNat he
  simpa only [Core.Address.toNat_ofNat,show Core.Address.modulus = 2 ^ 160 from rfl,
    Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using hv

theorem sum_two_points {f : Fin (2 ^ 160) → Nat} (aIdx bIdx : Fin (2 ^ 160)) (a b : Nat)
    (hf : ∀ u : Fin (2 ^ 160), f u = (if u = aIdx then a else 0) + (if u = bIdx then b else 0)) :
    (∑ u : Fin (2 ^ 160), f u) = a + b := by
  simp_rw [hf]
  simp [Finset.sum_add_distrib]

theorem sum_zero_points {f : Fin (2 ^ 160) → Nat}
    (hf : ∀ u : Fin (2 ^ 160), f u = 0) :
    (∑ u : Fin (2 ^ 160), f u) = 0 := by
  simp_rw [hf]
  simp

theorem receipt_pointwise (u : Fin (2 ^ 160)) : (receipt (Core.Address.ofNat u.val)).val =
    (if u = addressIndex first then 20 else 0) +
    (if u = addressIndex second then 30 else 0) := by
  have h1 := address_eq_index u first
  have h2 := address_eq_index u second
  by_cases ha : u = addressIndex first
  · subst u; decide +kernel
  · by_cases hb : u = addressIndex second
    · subst u; decide +kernel
    · simp [receipt, ha, hb, h1, h2]

theorem receipt_sum : (∑ u : Fin (2 ^ 160), (receipt (Core.Address.ofNat u.val)).val) = 50 :=
  sum_two_points (addressIndex first) (addressIndex second) 20 30 receipt_pointwise

theorem instant_word (u : Address) (e : Uint256) :
    instantReceipt before u e = if e = 1 then receipt u else 0 := by
  by_cases he : e = 1
  · subst e
    by_cases h8 : u = first
    · subst u; decide +kernel
    · by_cases h10 : u = second
      · subst u; decide +kernel
      · simp [instantReceipt,before,words,receipt,h8,h10,natne h8,natne h10]
  · have hval : e.val ≠ 1 := by
      intro hz; apply he; exact Core.Uint256.ext hz
    simp [instantReceipt,before,words,he,hval]


theorem principal_zero (u : Address) :
    before.storageWords (.scoped (strategyOf before).toNat (.mapChain 219 [u.toNat] 0)) = 0 := rfl

theorem stamp_zero (u : Address) :
    before.storageWords (.scoped (strategyOf before).toNat (.mapChain 219 [u.toNat] 1)) = 0 := rfl

theorem open_zero (u : Address) : openAPR0Principal before u = 0 := by
  unfold openAPR0Principal; rw [principal_zero]; split <;> rfl

/-- All 23 frozen fields hold together. -/
theorem facts : InvFacts before := by
  constructor
  · exact wiring
  · apply tokenConsistency_of_single_balance (addressIndex strat) 75
    · intro u
      change (if Core.Address.ofNat u.val = strat then (75 : Uint256) else 0).val =
        if u = addressIndex strat then 75 else 0
      have hs := address_eq_index u strat
      by_cases h : u = addressIndex strat
      · subst u; decide +kernel
      · simp [h, hs]
    · decide +kernel
  · constructor
    · change (∑ u : Fin (2 ^ 160), (receipt (Core.Address.ofNat u.val)).val) ≤ 50
      rw [receipt_sum]
    · exact (before.storageWords _).isLt
  · constructor <;> constructor
    · change (∑ _u : Fin (2 ^ 160), (0 : Uint256).val) ≤ 0
      simp only [Core.Uint256.val_zero, Finset.sum_const_zero, Nat.le_refl]
    · exact (before.storageWords _).isLt
    · change (∑ _u : Fin (2 ^ 160), (0 : Uint256).val) ≤ 0
      simp only [Core.Uint256.val_zero, Finset.sum_const_zero, Nat.le_refl]
    · exact (before.storageWords _).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel
  · left; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · constructor
    · intro hz; exact False.elim ((by decide +kernel : before.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0) hz)
    · intro _
      rw [sum_zero_points (f := fun u => openAPR0Principal before (Core.Address.ofNat u.val)) (fun _ => open_zero _)]
      decide +kernel
  · intro u; rw [principal_zero,stamp_zero]; constructor
    · exact Nat.zero_le _
    · intro _; rfl
  · intro _ hz; exact False.elim ((by decide +kernel : before.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0) hz)
  · intro u
    change 0 + (receipt u).val + 0 + 0 + 0 ≤ (receipt u).val
    omega
  · intro e; unfold instantEpochBucket
    by_cases he : e = 1
    · rw [he]
      rw [sum_two_points (f := fun u => (instantReceipt before (Core.Address.ofNat u.val) 1).val)
        (addressIndex first) (addressIndex second) 20 30 (fun u => by
        rw [instant_word, if_pos rfl]
        exact receipt_pointwise u)]
      rfl
    · rw [sum_zero_points (f := fun u => (instantReceipt before (Core.Address.ofNat u.val) e).val)
        (fun u => by rw [instant_word, if_neg he]; rfl)]
      simp [he,before,words]

  · unfold ReserveBound; decide +kernel
  · unfold CdoNoReceipts receiptShareBasis; decide +kernel
  · intro hn; exact False.elim (hn (by decide +kernel))
  · decide +kernel
  · constructor <;> (try unfold recoveryFinalized) <;> decide +kernel
  · apply lossPriceEpochs_of_zero
    intro e; rfl
  · exact RunningEndDate.of_stopped (by decide +kernel)
  · intro _ hz; exact False.elim ((by decide +kernel : before.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0) hz)
  · intro _ _; constructor <;> decide +kernel

def resultState {α : Type} (c : Contract α) (s : ContractState) : ContractState :=
  match c s with
  | .success _ t => t
  | .revert _ t => t

def helperAfter (u : Address) : ContractState :=
  resultState (IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx u) (strategyView before)

theorem helper_success (u : Address) (hu : u = first ∨ u = second) :
    IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx u (strategyView before) = .success (receipt u) (helperAfter u) := by
  have hv : ResultValue (IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx u (strategyView before)) (receipt u) := by
    rcases hu with rfl | rfl <;> decide +kernel
  obtain ⟨t,ht⟩ := resultValue_success hv
  simpa [helperAfter,resultState,ht] using ht

def publicAfter (u : Address) : ContractState :=
  resultState (IdleCreditVault.claimInstantWithdrawRequest ctx u) (strategyView before)

theorem public_success (u : Address) (hu : u = first ∨ u = second) :
    IdleCreditVault.claimInstantWithdrawRequest ctx u (strategyView before) = .success () (publicAfter u) := by
  have hok : Steps.Witness.okB ((IdleCreditVault.claimInstantWithdrawRequest ctx u).run (strategyView before)) = true := by
    rcases hu with rfl | rfl <;> decide +kernel
  obtain ⟨v,t,hr⟩ := Steps.Witness.ok_of_okB hok
  cases v
  have ht := run_success_iff.mp hr
  simpa [publicAfter,resultState,ht] using ht

/-- Joint instant claim premises on both pending-remainder branches: user 8
clears less than the unfunded remainder; user 10 has a larger partially prefunded receipt. -/
theorem joint_nonvacuity : ∃ s : ContractState,
    InvFacts s ∧ first ≠ second ∧ (strategyView s).readSlot 225 ≠ 0 ∧
    (strategyView s).readSlot 1225001 ≠ 0 ∧
    (∀ u : Address, u = first ∨ u = second →
      ∃ t q : ContractState, ∃ basis : Uint256,
        basis.val > 0 ∧
        IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx u (strategyView s) = .success basis t ∧
        IdleCreditVault.claimInstantWithdrawRequest ctx u (strategyView s) = .success () q ∧
        (defaultInstantBasis (strategyView s) u).val > 0) := by
  refine ⟨before,facts,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro u hu
  refine ⟨helperAfter u,publicAfter u,receipt u,?_,helper_success u hu,public_success u hu,?_⟩
  all_goals rcases hu with rfl | rfl <;> decide +kernel

end ParetoCreditVault.Audit.Verity.Source.G3RecoveryInstantWitness
