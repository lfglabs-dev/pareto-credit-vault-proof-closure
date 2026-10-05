import ParetoCreditVault.Audit.Verity.Source.InvariantFinalizePhase
import ParetoCreditVault.Audit.Verity.Source.InvFinalizeAllowance
import ParetoCreditVault.Audit.Verity.Source.InvInterface
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStopBoundary

/-!
INV-1 track I-c, part (2a): the epoch-boundary and ledger clauses across the
full generated `finalizeDefault`. `RunningEndDate` is preserved from
`DefaultPhase`; `PendingLedger` is vacuous after finalization because the
generated strategy guard forces `defaulted ≠ 0` and the CDO frame keeps it.
-/

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsCdo StepsStrategy InvInterface
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Finalization keeps the CDO defaulted word, which the guard forces nonzero. -/
theorem finalizeDefault_post_defaulted {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : Cdo.IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    t.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot ≠ 0 := by
  have hR := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hw FinalizeCdoKeep) h).1
  have hd : t.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot =
      s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot :=
    hR.keep_eq _ (by unfold FinalizeCdoKeep; decide)
  rw [hd]; exact finalizeDefault_requires_default hw href h

/-- `PendingLedger` holds vacuously after any successful finalization. -/
theorem finalizeDefault_PendingLedger {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : Cdo.IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    PendingLedger t :=
  fun _ hz => absurd hz (finalizeDefault_post_defaulted hw href h)

/-- Epoch-boundary and ledger clauses after finalization, from ClosureInvD. -/
theorem finalizeDefault_boundary_clauses {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hi : ClosureInvD s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : Cdo.IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    RunningEndDate t ∧ PendingLedger t ∧ DefaultPhase t :=
  ⟨finalizeDefault_preserves_RunningEndDate (closureInvD_deployment hi)
      (closureInvD_default_phase hi) href h,
    finalizeDefault_PendingLedger (closureInvD_deployment hi) href h,
    finalizeDefault_preserves_DefaultPhase (closureInvD_deployment hi)
      (closureInvD_default_phase hi) href h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
