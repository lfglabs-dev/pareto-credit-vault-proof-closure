import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStrategyVersions

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps

theorem scalarEpoch_preserves_initialized_words (e : EpochScalarEntry)
    {s t : ContractState} {v : e.resultType} (hs : e.WiringScope)
    (hw : DeploymentWiring s) (h : e.body s = .success v t) :
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hf := (scalarEpochWiring_body_frame e hs s v t hw.programmable_zero h).1
  have ha : strategyOf t = strategyOf s := hf.2.1 _ (Or.inr (Or.inl rfl))
  refine ⟨hf.2.2.2.2,?_⟩
  unfold strategyInitializedWord
  rw [ha]
  exact hf.1.1 _ _

theorem scalarEpoch_versions_nonvacuous : ∀ e ∈ ScalarEpochWitness.entries,
    ∃ (s t : ContractState) (v : e.resultType),
    e.WiringScope ∧ DeploymentWiring s ∧ cdoScalarWiringFrm.I s ∧
    Hoare cdoScalarWiringFrm e.body ∧ e.body s = .success v t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  intro e he
  obtain ⟨s,t,v,hs,hw,hi,hI,hf,h,hwpost,hpost,hversion⟩ := scalarEpoch_scope_nonvacuous e he
  exact ⟨s,t,v,hs,hw,hI,hf,h,scalarEpoch_preserves_initialized_words e hs hw h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
