import ParetoCreditVault.Audit.Verity.Source.InvRequestPrefix

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The request summary's tranche burn and split-update tail cannot change
strategy APR0 stamps, even before tranche accounting is composed. -/
theorem withdrawOps_preserves_stampRange {s : ContractState} (tr : Address)
    (amount und : Uint256) (hne : s.thisAddress ≠ strategyOf s) (hi : APR0StampRange s) :
    APR0StampRange (withdrawOpsState s tr amount und) := by
  let t := withdrawOpsState s tr amount und
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress
    (withdrawOps_frame s tr amount und (.addr IdleCDOEpochVariant.strategy.slot)
      (by simp [OwnAlias]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp))
  have hn := natne hne.symm
  have he : t.storageWords (.contractSlot (strategyOf s).toNat 216) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216) :=
    withdrawOps_frame s tr amount und _ (by simp [OwnAlias,hn]) (by simp [WfKey]) (by simp)
  have hm (u : Address) (o : Nat) :
      t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) :=
    withdrawOps_frame s tr amount und _ (by simp [OwnAlias,hn])
      (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp)
  intro u
  rw [hs,he,hm u 0,hm u 1]
  exact hi u

namespace InvRequestTailWitness
open Steps.Witness

theorem nonvacuous : ∃ s t v, ClosureInvD s ∧ s.thisAddress ≠ strategyOf s ∧ APR0StampRange s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    APR0StampRange (withdrawOpsState s aa 1000000000000000000 1) := by
  obtain ⟨s,t,v,hi,_,_,_,hn,h,_,_,_⟩ := InvRequestWitness.request_phaseLoss_nonvacuous
  have hs := hi.1.1.1.1.deployment.cdo.ne_strat
  exact ⟨s,t,v,hi,hs,hi.1.1.1.2.stamp_range,hn,h,
    withdrawOps_preserves_stampRange aa 1000000000000000000 1 hs hi.1.1.1.2.stamp_range⟩

end InvRequestTailWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
