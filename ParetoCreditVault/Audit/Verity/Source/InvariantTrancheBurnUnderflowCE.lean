import ParetoCreditVault.Audit.Verity.Source.InvariantTrancheConsistency

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheBurnUnderflowCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Storage-only malformed tranche budget: user balance = supply + 1.
No reachability or Solidity exploit is claimed. -/
def before : ContractState :=
  let s := CdoRequestNonvacuity.before.writeSlot Cdo.IdleCDOEpochVariant._paused.slot 1
  let s := Links.writeKey s (.scoped aa.toNat (.map 0 user)) 1000000000000000000000000001
  let s := Links.writeKey s (.contractSlot strat.toNat 217) 0
  let s := Links.writeKey s (.contractSlot strat.toNat 206) 0
  (s.writeContractSlot aa.toNat 2 1000000000000000000000000000).writeSlot priceAASlot 1

def activeBefore := before.enterHop before.thisAddress aa

def burnRun := (Tokens.IdleCDOTranche.burn user 1000000000000000000000000001).run activeBefore

theorem burn_succeeds : okB burnRun = true := by decide +kernel

def activeAfter : ContractState := match burnRun with | .success _ t => t | .revert _ t => t

theorem burn_success : ∃ v, Tokens.IdleCDOTranche.burn user 1000000000000000000000000001
    activeBefore = .success v activeAfter := by
  obtain ⟨v,t,h⟩ := ok_of_okB burn_succeeds
  have ht : activeAfter = t := by simp [activeAfter,h]
  exact ⟨v,by simpa only [ht] using run_success_iff.mp h⟩

theorem fields : before.storageWords (.scoped aa.toNat (.map 0 user)) = 1000000000000000000000000001 ∧
    before.storageWords (.contractSlot aa.toNat 2) = 1000000000000000000000000000 ∧
    activeAfter.readSlot 2 = Tokens.ERC20.MAX_UINT256 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  obtain ⟨v,h⟩ := burn_success
  have hs := tranche_burn_success h
  rw [hs]
  decide +kernel

theorem excluded_trancheConsistency : ¬ TrancheConsistency before := by
  intro hi
  have h := tokenConsistency_balance_le_supply hi.aa (addressIndex user)
  simp only [address_of_index] at h
  have ha : aaOf before = aa := by decide +kernel
  rw [ha,fields.1,fields.2.1] at h
  exact (by decide +kernel : ¬ ((1000000000000000000000000001 : Uint256).val ≤
    (1000000000000000000000000000 : Uint256).val)) h

/-- The generated unchecked OZ burn underflows only because this support
state violates the proposed tranche budget. Public CDO composition is separate. -/
theorem unchecked_burn_obstruction : ∃ s t v, ¬ TrancheConsistency s ∧
    (s.enterHop s.thisAddress aa).sender = (s.enterHop s.thisAddress aa).readAddrSlot 5 ∧
    Tokens.IdleCDOTranche.burn user 1000000000000000000000000001
      (s.enterHop s.thisAddress aa) = .success v t ∧
    t.readSlot 2 = Tokens.ERC20.MAX_UINT256 := by
  obtain ⟨v,h⟩ := burn_success
  exact ⟨before,activeAfter,v,excluded_trancheConsistency,by decide +kernel,h,fields.2.2⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheBurnUnderflowCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source

/-- Actual OZ balance authorization plus the full-address tranche budget
prevents its unchecked supply subtraction from wrapping. -/
theorem tranche_burn_amount_le_supply {s t : ContractState} {a : Address}
    {amount : Uint256} {v : Unit} (hi : ActiveTokenConsistency s 0 2)
    (h : Tokens.IdleCDOTranche.burn a amount s = .success v t) :
    amount.val ≤ (s.readSlot 2).val :=
  (tranche_burn_balance_guard h).trans (active_balance_le_supply hi a)

theorem tranche_burn_budget_nonvacuous : ∃ s t, ActiveTokenConsistency s 0 2 ∧
    Tokens.IdleCDOTranche.burn 5 1 s = .success () t ∧
    (1 : Uint256).val ≤ (s.readSlot 2).val ∧ ActiveTokenConsistency t 0 2 := by
  obtain ⟨s,t,hi,_,h,ht,_⟩ := TrancheWitness.burn_nonvacuous
  exact ⟨s,t,hi,h,tranche_burn_amount_le_supply hi h,ht⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant
