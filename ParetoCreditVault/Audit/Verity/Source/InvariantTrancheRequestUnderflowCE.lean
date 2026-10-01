import ParetoCreditVault.Audit.Verity.Source.InvariantTrancheBurnUnderflowCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheRequestUnderflowCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev amount : Uint256 := 1000000000000000000000000001
abbrev supply : Uint256 := 1000000000000000000000000000
abbrev before := TrancheBurnUnderflowCE.before

def run := (Cdo.IdleCDOEpochVariant.requestWithdraw ctx amount aa).run before

theorem succeeds : okB run = true := by decide +kernel

def after : ContractState := match run with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem actual_success : ∃ v, Cdo.IdleCDOEpochVariant.requestWithdraw ctx amount aa before = .success v after := by
  obtain ⟨v,t,h⟩ := ok_of_okB succeeds
  have ht : after = t := by simp [after,h]
  exact ⟨v,by simpa only [ht] using run_success_iff.mp h⟩

theorem wrapped_supply : after.storageWords (.contractSlot aa.toNat 2) = Tokens.ERC20.MAX_UINT256 := by
  obtain ⟨v,h⟩ := actual_success
  have hw : CdoWired strat tok aa bb before := by constructor <;> decide +kernel
  have hc : before.thisAddress = cdo := by decide +kernel
  have hf : RefinesPareto ctx before.thisAddress strat tok := by rw [hc]; exact pareto_refines _ _ _
  have hp := cdo_requestWithdraw_trancheSupply hf hw (by decide +kernel) h
  have ha : reqAmount (epochPrelude before strat tok) aa amount = amount := by decide +kernel
  rw [ha,show before.storageWords (.contractSlot aa.toNat trancheSupplySlot) = supply from by decide +kernel] at hp
  exact hp.trans (by decide +kernel)

theorem obstruction : ∃ s t v, ¬ TrancheConsistency s ∧
    s.storageWords (.scoped aa.toNat (.map 0 user)) = amount ∧
    s.storageWords (.contractSlot aa.toNat 2) = supply ∧
    Cdo.IdleCDOEpochVariant.requestWithdraw ctx amount aa s = .success v t ∧
    t.storageWords (.contractSlot aa.toNat 2) = Tokens.ERC20.MAX_UINT256 := by
  obtain ⟨v,h⟩ := actual_success
  exact ⟨before,after,v,TrancheBurnUnderflowCE.excluded_trancheConsistency,
    TrancheBurnUnderflowCE.fields.1,TrancheBurnUnderflowCE.fields.2.1,h,wrapped_supply⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheRequestUnderflowCE
