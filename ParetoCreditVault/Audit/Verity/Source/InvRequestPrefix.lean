import ParetoCreditVault.Audit.Verity.Source.InvRequestStampRange

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The generated request summary's accounting/skim prefix cannot change
APR0 principal stamps or the strategy epoch. -/
theorem epochPrelude_preserves_stampRange {s : ContractState}
    (hw : DeploymentWiring s) (hi : APR0StampRange s) :
    APR0StampRange (epochPrelude s (strategyOf s) (tokenOf s)) := by
  let p := epochPrelude s (strategyOf s) (tokenOf s)
  have ha := epochPrelude_keep hw.cdo
  have hs : strategyOf p = strategyOf s := congrArg wordToAddress
    (ha.keys (.addr Cdo.IdleCDOEpochVariant.strategy.slot) trivial)
  have hn := natne hw.cdo.ne_strat.symm
  have he : p.storageWords (.contractSlot (strategyOf s).toNat 216) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216) :=
    prelude_frame hw.cdo _ (by simp [OwnAlias,hn]) (by simp [WfKey])
      (by simp [AccW]) (by simp [SkimW])
  have hm (u : Address) (o : Nat) :
      p.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) :=
    prelude_frame hw.cdo _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot])
      (by simp [AccW]) (by simp [SkimW])
  intro u
  rw [hs,he,hm u 0,hm u 1]
  exact hi u

namespace InvRequestPrefixWitness
open Steps.Witness

theorem nonvacuous : ∃ s t v, ClosureInvD s ∧ DeploymentWiring s ∧ APR0StampRange s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    APR0StampRange (epochPrelude s (strategyOf s) (tokenOf s)) := by
  obtain ⟨s,t,v,hi,_,_,_,hn,h,_,_,_⟩ := InvRequestWitness.request_phaseLoss_nonvacuous
  exact ⟨s,t,v,hi,hi.1.1.1.1.deployment,hi.1.1.1.2.stamp_range,hn,h,
    epochPrelude_preserves_stampRange hi.1.1.1.1.deployment hi.1.1.1.2.stamp_range⟩

end InvRequestPrefixWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
