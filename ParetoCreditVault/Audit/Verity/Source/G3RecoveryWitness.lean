import ParetoCreditVault.Audit.Verity.Source.G3RecoveryClosure

/-! Joint support fixture. Two positive normal receipts, coherent full-domain
balance sums, backed reserve, and faithful generated calls. No public-call
reachability from fresh deployment is claimed. -/
namespace ParetoCreditVault.Audit.Verity.Source.G3RecoveryWitness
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
      if n = 103 ∨ n = 211 ∨ n = 222 then 50 else if n = 216 ∨ n = 231 then 1 else 0
      else if a = 4 ∧ n = 2 then 51 else 0
  | .scoped a (.addr n) => if a = 3 then
      if n = 205 then 7 else if n = 201 ∨ n = 204 then 4 else 0
      else if (a = 1 ∨ a = 2) ∧ n = 5 then 7 else 0
  | .scoped a (.map n u) => if a = 3 ∧ (n = 101 ∨ n = 209) then receipt u
      else if a = 4 ∧ n = 0 then if u = strat then 50 else if u = owner then 1 else 0 else 0
  | .scoped a (.map2 n u v) => if ((a = 4 ∧ n = 1 ∧ (u = cdo ∨ u = owner)) ∨ (a = 3 ∧ n = 102 ∧ u = cdo)) ∧ v = strat
      then Tokens.ERC20.MAX_UINT256 else 0
  | .scoped a (.mapChain n us off) => if a = 3 ∧ n = 226 ∧ off = 0 then
      if us = [first.toNat,1] then 20 else if us = [second.toNat,1] then 30 else 0
      else 0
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

theorem receipt_sum : (∑ u : Fin (2 ^ 160), (receipt (Core.Address.ofNat u.val)).val) = 50 := by
  have h8 (u : Fin (2 ^ 160)) : Core.Address.ofNat u.val = first ↔ u = (8 : Fin (2 ^ 160)) :=
    address_injective.eq_iff
  have h10 (u : Fin (2 ^ 160)) : Core.Address.ofNat u.val = second ↔ u = (10 : Fin (2 ^ 160)) :=
    address_injective.eq_iff
  have hp (u : Fin (2 ^ 160)) : (receipt (Core.Address.ofNat u.val)).val =
      (if u = (8 : Fin (2 ^ 160)) then 20 else 0) +
      (if u = (10 : Fin (2 ^ 160)) then 30 else 0) := by
    unfold receipt
    simp only [h8,h10]
    split_ifs <;> simp_all
  simp_rw [hp]
  rw [Finset.sum_add_distrib]
  simp

theorem instant_zero (u : Address) (e : Uint256) : instantReceipt before u e = 0 := rfl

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
  · constructor
    · change (∑ u : Fin (2 ^ 160),
        (if Core.Address.ofNat u.val = strat then (50 : Uint256)
          else if Core.Address.ofNat u.val = owner then 1 else 0).val) ≤ 51
      have hs (u : Fin (2 ^ 160)) : Core.Address.ofNat u.val = strat ↔ u = (3 : Fin (2 ^ 160)) :=
        address_injective.eq_iff
      have ho (u : Fin (2 ^ 160)) : Core.Address.ofNat u.val = owner ↔ u = (9 : Fin (2 ^ 160)) :=
        address_injective.eq_iff
      have hp (u : Fin (2 ^ 160)) :
          (if Core.Address.ofNat u.val = strat then (50 : Uint256)
            else if Core.Address.ofNat u.val = owner then 1 else 0).val =
          (if u = (3 : Fin (2 ^ 160)) then 50 else 0) +
          (if u = (9 : Fin (2 ^ 160)) then 1 else 0) := by
        simp only [hs,ho]; split_ifs <;> simp_all
      simp_rw [hp]
      rw [Finset.sum_add_distrib]
      simp
    · exact (before.storageWords _).isLt
  · constructor
    · change (∑ u : Fin (2 ^ 160), (receipt (Core.Address.ofNat u.val)).val) ≤ 50
      rw [receipt_sum]
    · exact (before.storageWords _).isLt
  · constructor <;> constructor
    · change (∑ _u : Fin (2 ^ 160), (0 : Uint256).val) ≤ 0
      simp
    · exact (before.storageWords _).isLt
    · change (∑ _u : Fin (2 ^ 160), (0 : Uint256).val) ≤ 0
      simp
    · exact (before.storageWords _).isLt
  · decide +kernel
  · constructor <;> decide +kernel
  · left; decide +kernel
  · left; decide +kernel
  · decide +kernel
  · constructor
    · intro hz; exact False.elim ((by decide +kernel : before.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0) hz)
    · intro _; simp_rw [open_zero]; simp
  · intro u; rw [principal_zero,stamp_zero]; constructor
    · exact Nat.zero_le _
    · intro _; rfl
  · intro _ hz; exact False.elim ((by decide +kernel : before.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0) hz)
  · intro u
    change (receipt u).val + 0 + 0 + 0 + 0 ≤ (receipt u).val
    omega
  · intro e; unfold instantEpochBucket; simp_rw [instant_zero]; simp [before,words]
  · decide +kernel
  · unfold CdoNoReceipts receiptShareBasis; decide +kernel
  · intro hn; exact False.elim (hn (by decide +kernel))
  · decide +kernel
  · constructor <;> (try unfold recoveryFinalized) <;> decide +kernel
  · apply lossPriceEpochs_of_zero
    intro e; rfl
  · exact RunningEndDate.of_stopped (by decide +kernel)
  · intro _ hz; exact False.elim ((by decide +kernel : before.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0) hz)
  · exact collectedInstantReserveBacking_of_zero_pending (by decide +kernel)



theorem claim_basis (u : Address) : epochClaimBasis (strategyView before) u 1 = receipt u := by
  by_cases h8 : u = first
  · subst u; decide +kernel
  · by_cases h10 : u = second
    · subst u; decide +kernel
    · have hn8 := natne h8
      have hn10 := natne h10
      simp [epochClaimBasis,epochReq,apr0InEpoch,apr0Principal,apr0Epoch,epochApr0Interest,
        strategyView,ContractState.enterHop,ContractState.switchSlotWorld,
        ContractState.readMapChain,ContractState.storageMapChain,ContractState.readSlot,
        ContractState.storage,ContractState.readMapUint,ContractState.storageMapUint,
        before,words,receipt,h8,h10,hn8,hn10]

theorem default_ledger : DefaultReceiptLedger before := by
  change 50 = ∑ u : Fin (2 ^ 160), (epochClaimBasis (strategyView before) (Core.Address.ofNat u.val) 1).val
  simp_rw [claim_basis]
  exact receipt_sum.symm

def strategyAfter : ContractState :=
  resultState (IdleCreditVault.finalizeDefaultRecovery ctx 1 owner) (strategyView before)

theorem strategy_success : IdleCreditVault.finalizeDefaultRecovery ctx 1 owner
    (strategyView before) = .success 0 strategyAfter := by
  have hv : ResultValue (IdleCreditVault.finalizeDefaultRecovery ctx 1 owner (strategyView before)) 0 := by decide +kernel
  obtain ⟨t,ht⟩ := resultValue_success hv
  simpa [strategyAfter,resultState,ht] using ht

def publicAfter : ContractState := resultState (IdleCDOEpochVariant.finalizeDefault ctx 1 owner) before

theorem public_success : IdleCDOEpochVariant.finalizeDefault ctx 1 owner before =
    .success () publicAfter := by
  have hok : Steps.Witness.okB ((IdleCDOEpochVariant.finalizeDefault ctx 1 owner).run before) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := Steps.Witness.ok_of_okB hok
  cases v
  have ht := run_success_iff.mp hr
  simpa [publicAfter,resultState,ht] using ht

/-- Every finalization premise is discharged together, with two real positive
receipt holders. The support state is not asserted reachable from deployment. -/
theorem joint_nonvacuity : ∃ s t : ContractState,
    InvFacts s ∧ DefaultReceiptLedger s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    strategyOf s ≠ owner ∧
    IdleCreditVault.finalizeDefaultRecovery ctx 1 owner (strategyView s) = .success 0 t ∧
    first ≠ second ∧ epochClaimBasis (strategyView s) first ((strategyView s).readSlot 216) = 20 ∧
    epochClaimBasis (strategyView s) second ((strategyView s).readSlot 216) = 30 ∧
    t.readSlot 223 = 1020000000000000000 := by
  refine ⟨before,strategyAfter,facts,default_ledger,pareto_refines cdo strat tok,by decide +kernel,strategy_success,?_,?_,?_,?_⟩
  all_goals decide +kernel



/-- Public CDO frame theorem premises also hold jointly on the same two-user fixture. -/
theorem public_joint_nonvacuity : ∃ s t : ContractState,
    InvFacts s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    IdleCDOEpochVariant.finalizeDefault ctx 1 owner s = .success () t ∧
    normalReceipt s first 1 = 20 ∧ normalReceipt s second 1 = 30 ∧ first ≠ second := by
  exact ⟨before,publicAfter,facts,pareto_refines cdo strat tok,public_success,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end ParetoCreditVault.Audit.Verity.Source.G3RecoveryWitness
