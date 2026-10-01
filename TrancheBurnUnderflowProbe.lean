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

def run := (Cdo.IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000000000001 aa).run before

theorem succeeds : okB run = true := by decide

def after : ContractState := match run with | .success _ t => t | .revert _ t => t

theorem actual_success : ∃ v, Cdo.IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000000000001 aa before = .success v after := by
  obtain ⟨v,t,h⟩ := ok_of_okB succeeds
  have ht : after = t := by simp [after,h]
  exact ⟨v,by simpa only [ht] using run_success_iff.mp h⟩

theorem fields : before.storageWords (.scoped aa.toNat (.map 0 user)) = 1000000000000000000000000001 ∧
    before.storageWords (.contractSlot aa.toNat 2) = 1000000000000000000000000000 ∧
    after.storageWords (.contractSlot aa.toNat 2) = Tokens.ERC20.MAX_UINT256 := by
  refine ⟨by decide,by decide,?_⟩
  obtain ⟨v,h⟩ := actual_success
  have hw : CdoWired strat tok aa bb before := by constructor <;> decide
  have hc : before.thisAddress = cdo := by decide
  have hf : RefinesPareto ctx before.thisAddress strat tok := by rw [hc]; exact pareto_refines _ _ _
  have hp := cdo_requestWithdraw_trancheSupply hf hw (by decide) h
  have ha : reqAmount (epochPrelude before strat tok) aa 1000000000000000000000000001 = 1000000000000000000000000001 := by decide
  rw [ha,show before.storageWords (.contractSlot aa.toNat trancheSupplySlot) = 1000000000000000000000000000 from by decide] at hp
  exact hp.trans (by decide)

theorem excluded_trancheConsistency : ¬ TrancheConsistency before := by
  intro hi
  have h := token_balance_le_supply hi.aa user
  have ha : aaOf before = aa := by decide
  rw [ha,fields.1,fields.2.1] at h
  exact (by decide : ¬ ((1000000000000000000000000001 : Uint256).val ≤ (1000000000000000000000000000 : Uint256).val)) h

end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheBurnUnderflowCE