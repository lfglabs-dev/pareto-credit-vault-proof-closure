import ParetoCreditVault.Audit.Verity.Source.Upgrade
namespace ParetoCreditVault.Audit.Verity.Source.Upgrade
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Invariant Strategy Cdo
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem legacy_strategyToken_exit_callerSlot {s t : ContractState}
    (hi : LegacyUpgradeState s)
    (hf : StrategyTokenFrame (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) t) (n : Nat) :
    (s.exitHop t s.thisAddress (strategyOf s)).readSlot n = s.readSlot n := by
  have he := hf.parked (.contractSlot s.thisAddress.toNat n)
    (by simpa only [Fixed, not_or] using
      And.intro (Steps.natne hi.deployment.cdo.ne_strat) (Steps.natne hi.deployment.cdo.ne_tok))
  change (s.exitHop t s.thisAddress (strategyOf s)).storageWords (.slot n) = s.storageWords (.slot n)
  simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords] at he ⊢
  rw [he]
  simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]

theorem legacy_deployState_of_strategyToken_exit {s t : ContractState}
    (hi : LegacyUpgradeState s)
    (hf : StrategyTokenFrame (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) t)
    (ht : StrategyTokenState s.thisAddress (strategyOf s) (tokenOf s) t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  let e := s.exitHop t s.thisAddress (strategyOf s)
  have hne := Steps.natne hi.deployment.cdo.ne_strat
  have huc := Steps.natne hi.deployment.cdo.ne_tok.symm
  have hus := Steps.natne hi.deployment.cdo.strat_ne_tok.symm
  have ha : Steps.AddrKeep s e := by
    have hh := Steps.AddrKeep.hop (f := fun _ => t) hne hf.addr
    exact ⟨rfl, rfl, hh.keys⟩
  have hst : strategyOf e = strategyOf s := congrArg wordToAddress (ha.keys (.addr 212) trivial)
  have htok : tokenOf e = tokenOf s := congrArg wordToAddress
    (ha.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  have hct (n : Nat) := exitHop_contractSlot_other_word s t s.thisAddress (strategyOf s) (tokenOf s).toNat n huc hus
  have hcb (k : StorageKey) := exitHop_scoped_other_word s t s.thisAddress (strategyOf s) (tokenOf s).toNat k huc hus
  refine ⟨deployment_of_keep hi.deployment ha (legacy_strategyToken_exit_callerSlot hi hf _), ?_, ?_, ?_, ?_⟩
  · rw [htok]
    constructor
    · have hb (u : Fin (2 ^ 160)) : e.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val))) = t.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val))) := hcb (.map 0 (Core.Address.ofNat u.val))
      change (∑ u : Fin (2 ^ 160), (e.storageWords (.scoped (tokenOf s).toNat
        (.map 0 (Core.Address.ofNat u.val)))).val) ≤ (e.storageWords (.contractSlot (tokenOf s).toNat 2)).val
      simp_rw [hb]
      rw [hct 2]
      exact ht.underlying.balances_le_supply
    · exact (e.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
  · rw [hst]; exact tokenConsistency_exitHop hne ht.active
  · unfold RecoveryInitialized
    rw [hst]
    change e.storageWords (.contractSlot (strategyOf s).toNat 231) ≠ 0
    rw [ClaimCore.exitHop_contractSlot_callee s t _ _ hne]
    exact ht.initialized
  · constructor
    · rw [htok, hst, ha.this_eq]
      change e.storageWords (.scoped (tokenOf s).toNat (.map2 1 s.thisAddress (strategyOf s))) = _
      rw [hcb]; exact ht.forward
    · rw [hst, ha.this_eq]
      change e.storageWords (.scoped (strategyOf s).toNat (.map2 102 s.thisAddress (strategyOf s))) = _
      rw [ClaimCore.exitHop_scoped_callee s t _ _ hne _ rfl]
      exact ht.shares
    · rw [htok, hst, ha.this_eq]
      change e.storageWords (.scoped (tokenOf s).toNat (.map2 1 (strategyOf s) s.thisAddress)) = _
      rw [hcb]; exact ht.reverse

/-- The initialization prefix establishes the full strategy-coordinate
token predicate, even though its input legacy flag is zero. -/
theorem migration_tokenState {s i : ContractState} {v : Unit}
    {ctx : Contracts.ExecutableCallContext} (hl : LegacyUpgradeState s)
    (h : IdleCreditVault._ensureDefaultRecoveryInitialized ctx
      (s.enterHop s.thisAddress (strategyOf s)) = .success v i) :
    StrategyTokenFrame (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) i ∧
    StrategyTokenState s.thisAddress (strategyOf s) (tokenOf s) i := by
  have hw := Steps._ensureDefaultRecoveryInitialized_success h
  have frame (k : StorageKey) (h231 : k ≠ .slot 231) (h214 : k ≠ .slot 214)
      (h211 : k ≠ .slot 211) (h218 : k ≠ .slot 218) :=
    migration_preserves_nonaggregate h k h231 h214 h211 h218
  have huc := Steps.natne hl.deployment.cdo.ne_tok.symm
  have hus := Steps.natne hl.deployment.cdo.strat_ne_tok.symm
  refine ⟨?_, ?_⟩
  · refine ⟨⟨hw.2.1, hw.2.2, ?_⟩, ?_, ?_⟩
    · intro k hk
      rw [hw.1]
      cases k <;> simp [Steps.IsAddrKey] at hk <;> simp [Steps.recoveryInitializedWords]
    · intro k hk
      cases k <;> simp [Fixed] at hk
      all_goals rw [hw.1]; simp [Steps.recoveryInitializedWords]
    · intro a b
      exact frame _ (by simp) (by simp) (by simp) (by simp)
  · refine ⟨?_, ?_, ?_, ?_, ?_, migration_initializes h, hw.2.1, hw.2.2,
      ?_, ?_, ?_, Steps.natne hl.deployment.cdo.strat_ne_tok⟩
    · apply activeTokenConsistency_of_storage (tokenConsistency_enterHop hl.strategy)
      · exact frame _ (by decide) (by decide) (by decide) (by decide)
      · intro a; exact frame _ (by simp) (by simp) (by simp) (by simp)
    · have hu := tokenConsistency_enterHop_other huc hus hl.underlying
      constructor
      · have hbal (u : Fin (2 ^ 160)) := frame
          (.scoped (tokenOf s).toNat (.map 0 (Core.Address.ofNat u.val)))
          (by simp) (by simp) (by simp) (by simp)
        change (∑ u : Fin (2 ^ 160), (i.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val)))).val) ≤ (i.storageWords (.contractSlot (tokenOf s).toNat 2)).val
        simp_rw [hbal]
        rw [frame (.contractSlot (tokenOf s).toNat 2) (by simp) (by simp) (by simp) (by simp)]
        exact hu.balances_le_supply
      · exact (i.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
    · rw [frame (.map2 102 s.thisAddress (strategyOf s)) (by simp) (by simp) (by simp) (by simp),
        ClaimCore.enterHop_plainNonSlot s s.thisAddress (strategyOf s)
          (.map2 102 s.thisAddress (strategyOf s)) rfl]
      exact hl.allowances.shares_to_strategy
    · change i.storageWords (.scoped (tokenOf s).toNat (.map2 1 s.thisAddress (strategyOf s))) = _
      rw [frame (.scoped (tokenOf s).toNat (.map2 1 s.thisAddress (strategyOf s)))
        (by simp) (by simp) (by simp) (by simp), enterHop_scoped_other s _ _ _ _ huc hus]
      exact hl.allowances.underlying_to_strategy
    · change i.storageWords (.scoped (tokenOf s).toNat (.map2 1 (strategyOf s) s.thisAddress)) = _
      rw [frame (.scoped (tokenOf s).toNat (.map2 1 (strategyOf s) s.thisAddress))
        (by simp) (by simp) (by simp) (by simp), enterHop_scoped_other s _ _ _ _ huc hus]
      exact hl.allowances.no_reverse_underlying
    · change wordToAddress (i.storageWords (.addr 205)) = _
      rw [frame (.addr 205) (by simp) (by simp) (by simp) (by simp)]
      exact hl.deployment.cdo.strat_cdo
    · change wordToAddress (i.storageWords (.addr 201)) = _
      rw [frame (.addr 201) (by simp) (by simp) (by simp) (by simp)]
      exact hl.deployment.strategy_token
    · change wordToAddress (i.storageWords (.addr 204)) = _
      rw [frame (.addr 204) (by simp) (by simp) (by simp) (by simp)]
      exact hl.deployment.cdo.strat_tok

/-- A complete successful first generated finalization establishes
DeployState; it need not start with initialized recovery accounting. -/
theorem first_finalizeDefaultRecovery_deployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {recovered : Uint256}
    {source : Address} {v : Uint256} (hl : LegacyUpgradeState s)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  simp only [IdleCreditVault.finalizeDefaultRecovery, bind_assoc_c, pure_bind_c] at h
  peel gate g hg
  obtain ⟨_, rfl⟩ := Steps._onlyIdleCDO_success hg
  peel init i hi
  obtain ⟨hm, hs⟩ := migration_tokenState hl hi
  have ht : StrategyTokenFrame (strategyOf s) (tokenOf s) i t ∧
      StrategyTokenState s.thisAddress (strategyOf s) (tokenOf s) t := by
    refine (show Hoare (strategyTokenFrm s.thisAddress (strategyOf s) (tokenOf s)) _ from ?_)
      _ _ _ hs h
    simp -zeta only [IdleCreditVault._cdoDefaulted, IdleCreditVault._cdoGetContractValue]
    repeat' (first
      | exact strategyTokenFrm_defaultPrefundedInstantReserve _ _ _
      | exact strategyTokenFrm_defaultActiveInterestBasis _ _ _ _ _
      | exact strategyTokenFrm_defaultBBBasis _ _ _ _ _ _ _
      | exact strategyTokenFrm_defaultPendingClaimBasis _ _ _
      | exact strategyTokenFrm_mint _ _ _ _ _
      | exact strategyTokenFrm_burn _ _ _ _ _
      | (apply strategyTokenFrm_safeTransferFrom_read; assumption)
      | apply_assumption | hoare_jp | hoare_step)
    all_goals first
      | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
      | exact strategyTokenFrm_withCallsRd _ _ _
  apply legacy_deployState_of_strategyToken_exit hl _ ht.2
  exact (strategyTokenFrm s.thisAddress (strategyOf s) (tokenOf s)).trans hm ht.1

end ParetoCreditVault.Audit.Verity.Source.Upgrade
