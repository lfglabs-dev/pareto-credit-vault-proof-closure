import ParetoCreditVault.Audit.Verity.Source.InvariantRecoveryFrames
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem defaultAprState_phase_word {s : ContractState} {strat : Address} (n : Nat)
    (hne : s.thisAddress ≠ strat) (hn : n = 216 ∨ n = 224 ∨ n = 225) :
    (defaultAprState s strat).storageWords (.contractSlot strat.toNat n) =
      s.storageWords (.contractSlot strat.toNat n) := by
  have hs := natne hne
  rcases hn with rfl | rfl | rfl
  all_goals simp [defaultAprState,hopEffect,ContractState.exitHop,ContractState.enterHop,
    ContractState.switchSlotWorld,ContractState.withStorageWords,ContractState.writeSlot,
    StorageKey.isPlainNonSlot,IdleCreditVault.unscaledApr,IdleCreditVault.lastApr,hs,Ne.symm hs]

theorem forcedAccountingState_contractSlot (s : ContractState) (strat tok : Address) (c n : Nat) :
    (forcedAccountingState s strat tok).storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
  unfold forcedAccountingState updateAccountingState uaPostSplit uaFullSplitState uaNavState uaFeeState managementAccruedState sdEpoch
  dsimp only
  split_ifs <;> simp [ContractState.writeSlot,ContractState.withStorageWords]

theorem defaultAccountingSeed_contractSlot (s : ContractState) (strat : Address) (bb : Uint256) (c n : Nat) :
    (defaultAccountingSeed s strat bb).storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
  simp [defaultAccountingSeed,ContractState.writeSlot,ContractState.withStorageWords]

theorem defaultEpochTail_contractSlot (s : ContractState) (c n : Nat) :
    (defaultEpochTail s).storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
  simp [defaultEpochTail,ContractState.writeSlot,ContractState.withStorageWords]

theorem finalizeDefault_phase_words {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    t.storageWords (.contractSlot (strategyOf t).toNat 225) = 1 ∧
    t.storageWords (.contractSlot (strategyOf t).toNat 224) =
      t.storageWords (.contractSlot (strategyOf t).toNat 216) := by
  obtain ⟨a,d,z,bb,hA,hD,hR,hB,hT⟩ := finalizeDefault_success href
    (deployment_cdoFrm hw (fun _ => True)) hw.cdo h
  have hd : d.thisAddress = s.thisAddress := by
    rw [((AddrKeep.refl (skimState a (tokenOf s))).of_jrnl hD).this_eq,skimState_this]
    exact ((AddrKeep.refl s).of_jrnl hA).this_eq
  have hne : d.thisAddress ≠ strategyOf s := by rw [hd]; exact hw.cdo.ne_strat
  have htail (n : Nat) (hn : n = 216 ∨ n = 224 ∨ n = 225) :
      t.storageWords (.contractSlot (strategyOf s).toNat n) = z.readSlot n := by
    rw [hT.sw]
    rw [defaultAprState_phase_word n (by
      simp only [defaultEpochTail,ContractState.writeSlot,ContractState.withStorageWords,forcedAccountingState_this,
        defaultAccountingSeed,ContractState.exitHop]
      exact hne) hn]
    rw [defaultEpochTail_contractSlot,forcedAccountingState_contractSlot,defaultAccountingSeed_contractSlot]
    exact ClaimCore.exitHop_contractSlot_callee d z d.thisAddress (strategyOf s) (natne hne) n
  have hobs := recoveryFinalPost_accounting hR
  have hf : z.readSlot 225 = 1 := by
    change z.storageWords (.slot 225) = 1
    rw [hobs.2 _ (Or.inl rfl)]
    simp [finalRecoveryWords]
  have he : z.readSlot 224 = z.readSlot 216 := by
    change z.storageWords (.slot 224) = z.storageWords (.slot 216)
    rw [hobs.2 _ (Or.inl rfl),hobs.2 _ (Or.inl rfl)]
    simp [finalRecoveryWords,ContractState.readSlot,ContractState.storage]
  have hr := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hw FinalizeCdoKeep) h).1
  have hs : strategyOf t = strategyOf s := by unfold strategyOf; rw [hr.addr_eq]
  rw [hs]
  exact ⟨(htail 225 (Or.inr (Or.inr rfl))).trans hf,
    (htail 224 (Or.inr (Or.inl rfl))).trans (he.trans (htail 216 (Or.inl rfl)).symm)⟩

theorem finalizeDefault_preserves_DefaultPhase {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hw : DeploymentWiring s) (hi : DefaultPhase s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) : DefaultPhase t := by
  have hp := finalizeDefault_phase_words hw href h
  have hf : recoveryFinalized t := by unfold recoveryFinalized; rw [hp.1]; decide +kernel
  have hR := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hw FinalizeCdoKeep) h).1
  have hd : t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot :=
    hR.keep_eq _ (by unfold FinalizeCdoKeep; decide)
  have hr : t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = s.readSlot IdleCDOEpochVariant.isEpochRunning.slot :=
    hR.keep_eq _ (by unfold FinalizeCdoKeep; decide)
  have hdefault := finalizeDefault_requires_default hw href h
  exact ⟨fun _ => hp.2,fun _ => by simpa only [hd] using hdefault,
    fun _ => by rw [hr]; exact hi.defaulted_stopped hdefault,
    fun _ hn => False.elim (hn hf)⟩

namespace FinalizePhaseWitness
open Steps.Witness EpochStopWitness

theorem simultaneous_nonvacuous : ∃ s t,
    DeploymentWiring s ∧ DefaultPhase s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readSlot IdleCDOEpochVariant.defaulted.slot = 1 ∧ ¬ recoveryFinalized s ∧
    IdleCDOEpochVariant.finalizeDefault ctx 1000000 user s = .success () t ∧
    DefaultPhase t ∧ t.readSlot IdleCDOEpochVariant.defaulted.slot = 1 ∧ recoveryFinalized t := by
  have hc : finalizing.thisAddress = cdo := by decide +kernel
  have hs : strategyOf finalizing = strat := by decide +kernel
  have ht : tokenOf finalizing = tok := by decide +kernel
  have href : RefinesPareto ctx finalizing.thisAddress (strategyOf finalizing) (tokenOf finalizing) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  exact ⟨finalizing,finalized,finalizing_wiring,finalizing_DefaultPhase,href,by decide +kernel,
    by unfold recoveryFinalized; decide +kernel,finalize_success,
    finalizeDefault_preserves_DefaultPhase finalizing_wiring finalizing_DefaultPhase href finalize_success,
    by decide +kernel,by unfold recoveryFinalized; decide +kernel⟩

end FinalizePhaseWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
