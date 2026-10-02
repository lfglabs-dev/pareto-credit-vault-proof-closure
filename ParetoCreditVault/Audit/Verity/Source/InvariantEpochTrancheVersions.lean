import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStrategyVersions

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem tranche_preserves_initialized_words (e : TrancheEpochEntry) (caller tr : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s)
    (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : e.body (trancheEntryState s tr caller) = .success v q) :
    (s.exitHop q s.thisAddress tr).readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord (s.exitHop q s.thisAddress tr) = strategyInitializedWord s := by
  have hp := (tranche_epoch_body_frame e _ _ _ trivial h).1
  have hk : KeyAgree (fun c => c ≠ s.thisAddress.toNat) (s.enterHop s.thisAddress tr) q :=
    plainOnly_keyAgree hp
  have hplain := hopCall_plain (A := fun c => c ≠ s.thisAddress.toNat) (fun e => e rfl) hk
  have hs : strategyOf (s.exitHop q s.thisAddress tr) = strategyOf s :=
    congrArg wordToAddress (hplain (.addr IdleCDOEpochVariant.strategy.slot) rfl)
  have hne : tr ≠ strategyOf s := by
    rcases htr with rfl | rfl
    · exact hw.tranche_fresh.2.1
    · exact hw.tranche_fresh.2.2.2
  have hkx : KeyAgree (fun c => c ≠ (strategyOf s).toNat) (s.enterHop s.thisAddress tr) q :=
    plainOnly_keyAgree hp
  have ho : KeyAgree (fun c => c ≠ (strategyOf s).toNat) s (s.exitHop q s.thisAddress tr) :=
    keyAgree_trans (keyAgree_trans
      (enterHop_fixed (fun c => c ≠ (strategyOf s).toNat) s _ _ (natne hw.cdo.ne_strat)) hkx)
      (exitHop_fixed (fun c => c ≠ (strategyOf s).toNat) s q _ _ (natne hne))
  refine ⟨hplain (.slot 0) trivial,?_⟩
  unfold strategyInitializedWord
  rw [hs]
  exact ho _ (by simp [Fixed])

theorem tranche_versions_nonvacuous (isBB : Bool) : ∀ e ∈ EpochTrancheWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a tr : Address),
    DeploymentWiring s ∧ (tr = aaOf s ∨ tr = bbOf s) ∧ plainFrm.I (trancheEntryState s tr a) ∧
    Hoare plainFrm e.body ∧ e.body (trancheEntryState s tr a) = .success v q ∧
    (s.exitHop q s.thisAddress tr).readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord (s.exitHop q s.thisAddress tr) = strategyInitializedWord s := by
  intro e he
  obtain ⟨s,q,v,a,tr,hw,htr,hi,hf,h,hpost⟩ := EpochTrancheWitness.entries_nonvacuous isBB e he
  exact ⟨s,q,v,a,tr,hw,htr,trivial,hf,h,tranche_preserves_initialized_words e a tr hw htr h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
