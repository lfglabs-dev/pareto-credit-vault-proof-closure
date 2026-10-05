import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStrategyScalar

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem strategy_requests_epoch_frame (x : Address) (ctx : Contracts.ExecutableCallContext)
    (amount principal : Uint256) (user : Address) (instant : Bool) :
    Hoare (stratFrm x) (if instant then IdleCreditVault.requestInstantWithdraw ctx amount user
      else IdleCreditVault.requestWithdraw ctx amount user principal) := by
  cases instant <;> simp -zeta only [Bool.false_eq_true,if_false,if_true,
    IdleCreditVault.requestInstantWithdraw,IdleCreditVault.requestWithdraw,
    IdleCreditVault._onlyIdleCDO,IdleCreditVault._ensureDefaultRecoveryInitialized,
    IdleCreditVault._cdoEpochEndDate,IdleCreditVault._cdoDefaulted,
    IdleCreditVault._burn,IdleCreditVault._mint,IdleCreditVault._beforeTokenTransfer,
    IdleCreditVault._afterTokenTransfer,IdleCreditVault._hasWithdrawRequest,
    IdleCreditVault._requestWithdrawApr0,IdleCreditVault._settleApr0,
    IdleCreditVault.structMember,IdleCreditVault.setStructMember]
  all_goals repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals first
    | exact stratFrm_writeSlot _ _ _
    | exact stratFrm_writeMapUint _ _ _ _
    | exact stratFrm_writeMap2 _ _ _ _ _
    | exact stratFrm_mapState _ _ _ _
    | exact stratFrm_writeMapChain _
    | exact stratFrm_withEvent _
    | exact stratFrm_withCallsRd _
    | exact strat_epoch_view _

inductive StrategyRequestEntry where
  | normal (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (user : Address) (principal : Uint256)
  | instant (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (user : Address)
  | claim (ctx : Contracts.ExecutableCallContext) (user : Address)
  | instantClaim (ctx : Contracts.ExecutableCallContext) (user : Address)
  | finalize (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (source : Address)

def StrategyRequestEntry.resultType : StrategyRequestEntry → Type
  | .claim _ _ | .finalize _ _ _ => Uint256
  | _ => Unit

def StrategyRequestEntry.body : (e : StrategyRequestEntry) → Contract e.resultType
  | .normal ctx amount user principal => IdleCreditVault.requestWithdraw ctx amount user principal
  | .instant ctx amount user => IdleCreditVault.requestInstantWithdraw ctx amount user
  | .claim ctx user => IdleCreditVault.claimWithdrawRequest ctx user
  | .instantClaim ctx user => IdleCreditVault.claimInstantWithdrawRequest ctx user
  | .finalize ctx amount source => IdleCreditVault.finalizeDefaultRecovery ctx amount source

theorem strategy_request_body_frame (e : StrategyRequestEntry) (x : Address) :
    Hoare (stratFrm x) e.body := by
  cases e
  · exact strategy_requests_epoch_frame _ _ _ _ _ false
  · exact strategy_requests_epoch_frame _ _ _ 0 _ true
  · exact claimWithdrawRequest_wiring_frame _ _ _
  · exact claimInstantWithdrawRequest_wiring_frame _ _ _
  · exact finalizeDefaultRecovery_wiring_frame _ _ _ _

theorem strategy_request_preserves_RunningEndDate (e : StrategyRequestEntry) (caller : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : e.body (strategyEntryState s caller) = .success v q) :
    RunningEndDate (s.exitHop q s.thisAddress (strategyOf s)) :=
  RunningEndDate.transport hi
    (strategy_entry_epoch_words caller (strategy_request_body_frame e _) hw h _)
    (strategy_entry_epoch_words caller (strategy_request_body_frame e _) hw h _)

namespace EpochStrategyRequestWitness
open Steps.Witness

def before : StrategyRequestEntry → ContractState
  | .normal _ _ _ _ | .instant _ _ _ => CdoRequestNonvacuity.before
  | .claim _ _ => EpochClaimWitness.before false
  | .instantClaim _ _ => EpochClaimWitness.before true
  | .finalize _ _ _ => EpochStopWitness.finalizing

def entries : List StrategyRequestEntry :=
  [.normal ctx 1 user 1,.instant ctx 1 user,.claim ctx user,.instantClaim ctx user,
   .finalize ctx 1000000 user]

theorem before_wiring (e : StrategyRequestEntry) : DeploymentWiring (before e) := by
  cases e
  · exact CdoRequestNonvacuity.before_deployState.deployment
  · exact CdoRequestNonvacuity.before_deployState.deployment
  · exact EpochClaimWitness.before_wiring false
  · exact EpochClaimWitness.before_wiring true
  · exact EpochStopWitness.finalizing_wiring

theorem before_clause (e : StrategyRequestEntry) : RunningEndDate (before e) := by
  cases e <;> dsimp only [before]
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact EpochClaimWitness.before_RunningEndDate false
  · exact EpochClaimWitness.before_RunningEndDate true
  · exact RunningEndDate.of_stopped (by decide +kernel)

theorem entries_nonvacuous : ∀ e ∈ entries, ∃ (s q : ContractState) (v : e.resultType) (a : Address),
    DeploymentWiring s ∧ RunningEndDate s ∧
    (stratFrm s.thisAddress).I (strategyEntryState s a) ∧
    Hoare (stratFrm s.thisAddress) e.body ∧
    e.body (strategyEntryState s a) = .success v q ∧
    RunningEndDate (s.exitHop q s.thisAddress (strategyOf s)) := by
  have hok : entries.all (fun e => okB (e.body.run (strategyEntryState (before e) cdo))) = true := by decide +kernel
  intro e he
  have heok := List.all_eq_true.mp hok e he
  obtain ⟨v,q,hr⟩ := ok_of_okB heok
  have h := run_success_iff.mp hr
  exact ⟨before e,q,v,cdo,before_wiring e,before_clause e,
    strategy_entry_scope cdo (before_wiring e),strategy_request_body_frame e _,h,
    strategy_request_preserves_RunningEndDate e cdo (before_wiring e) (before_clause e) h⟩

end EpochStrategyRequestWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
