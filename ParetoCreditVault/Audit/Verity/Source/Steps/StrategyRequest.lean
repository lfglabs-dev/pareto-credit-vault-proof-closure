import ParetoCreditVault.Audit.Verity.Source.StepsStrategy
import ParetoCreditVault.Audit.Verity.Source.Steps.RequestNormalize
import Mathlib.Tactic.ClearExcept

/-!
Accounting summaries for the generated strategy request entry points.
The initialization helper can clear legacy pending withdrawals; its effects
must therefore be included even on the instant-withdrawal path.
-/
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace ParetoCreditVault.Audit.Verity.Source.Steps

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Strategy

/-- Exact storage effect of the generated lazy-initialization helper, for
any context. Static CDO observations affect only the call journal and return
buffer, and are not additional accounting assumptions. -/
theorem requestInitialized_success (ctx : Contracts.ExecutableCallContext)
    {s t : ContractState} {v : Unit}
    (h : IdleCreditVault._ensureDefaultRecoveryInitialized ctx s = .success v t) :
    Frame (requestInitializedState s) t := by
  simp only [IdleCreditVault._ensureDefaultRecoveryInitialized,
    IdleCreditVault._cdoEpochEndDate, IdleCreditVault._cdoDefaulted,
    bind_assoc_c, pure_bind_c] at h
  vrun
  all_goals try
    obtain ⟨c1, r1, rfl⟩ := staticCall_frame (α := Uint256) _ _ _ _ _ _ _ _ _ (by assumption)
    obtain ⟨c2, r2, rfl⟩ := staticCall_frame (α := Bool) _ _ _ _ _ _ _ _ _ (by assumption)
  all_goals apply request_frame_of_eq
  all_goals simp_all [requestInitializedState, IdleCreditVault.defaultRecoveryInitialized,
    IdleCreditVault.pendingInstantWithdraws, IdleCreditVault.pendingWithdraws,
    IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.canTransfer,
    withCallsRd, ContractState.readSlot]
  all_goals try rfl

/-- The complete successful state, with only journal fields abstracted.
The generated model's tracked-address sets are included in the explicit
post-state, as are all storage channels. -/
theorem requestInstantWithdraw_success (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (user : Address) {s t : ContractState} {v : Unit}
    (h : (IdleCreditVault.requestInstantWithdraw ctx amount user).run s = .success v t) :
    t = { instantRequestState s amount user with
      events := t.events, calls := t.calls, returndata := t.returndata } := by
  rw [run_success_iff] at h
  simp only [IdleCreditVault.requestInstantWithdraw, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._burn, IdleCreditVault._mint, IdleCreditVault._beforeTokenTransfer,
    IdleCreditVault._afterTokenTransfer, Contracts.emit,
    bind_assoc_c, pure_bind_c, ite_bind_c] at h
  request_run
  all_goals obtain ⟨cs, rd, rfl⟩ := requestInitialized_success ctx (by assumption)
  all_goals clear * -
  all_goals
    simp only [IdleCreditVault._balances, IdleCreditVault._totalSupply,
      IdleCreditVault.instantWithdrawsRequests, IdleCreditVault.epochNumber,
      IdleCreditVault.instantWithdrawsRequestsByEpoch,
      IdleCreditVault.instantWithdrawClaimsByEpoch, IdleCreditVault.pendingInstantWithdraws]
  all_goals simp [instantRequestState, Contracts.MappingKeyWord.words,
    ContractState.readSlot_writeSlot_same]
  all_goals simp [withEvent, withCallsRd]

/-- Every storage channel outside the explicit write set is unchanged.
In particular all parked CDO and tranche storage, strategy total supply,
normal withdrawal requests and unrelated users/epochs are framed. The
success theorem additionally fixes every non-journal state component. -/
theorem requestInstantWithdraw_frame (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (user : Address) {s t : ContractState} {v : Unit}
    (h : (IdleCreditVault.requestInstantWithdraw ctx amount user).run s = .success v t) :
    ∀ k, ¬ InstantRequestWrites s user k → t.storageWords k = s.storageWords k := by
  intro k hk
  rw [requestInstantWithdraw_success ctx amount user h]
  exact instantRequestState_frame s amount user k hk

end ParetoCreditVault.Audit.Verity.Source.Steps
