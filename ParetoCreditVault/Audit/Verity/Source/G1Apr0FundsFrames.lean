import ParetoCreditVault.Audit.Verity.Source.G1Apr0StartFrame

import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStartDefaultStopped

namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Invariant Apr0Full Cdo Strategy Steps StepsCdo
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

inductive Apr0FundsEntry where
  | send (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
  | get (ctx : Contracts.ExecutableCallContext) (amount : Uint256)

def Apr0FundsEntry.body : Apr0FundsEntry → Contract Unit
  | .send ctx amount => IdleCDOEpochVariant.sendFundsToBorrower ctx amount
  | .get ctx amount => IdleCDOEpochVariant.getFundsFromBorrower ctx amount

theorem public_funds_apr0_frame (strat tok aa : Address) (entry : Apr0FundsEntry) :
    Hoare (apr0StartFrm strat tok aa) entry.body := by
  cases entry <;> simp only [Apr0FundsEntry.body]
  all_goals
    repeat' (first
      | apr0_start_scope_write_leaf
      | apr0_start_scope_token_leaf
      | address_versions_cdo_helper
      | exact apr0_start_view
      | exact apr0_start_calls
      | exact apr0_start_event
      | epoch_zeta_scalar
      | epoch_guarded_jp
      | apr0_start_scope_structural
      | apply_assumption
      | hoare_step)

theorem public_funds_default_frame (strat tok : Address) (entry : Apr0FundsEntry) :
    Hoare (cdoFrm strat tok (fun n => n = IdleCDOEpochVariant.defaulted.slot)) entry.body := by
  cases entry <;> simp only [Apr0FundsEntry.body]
  all_goals
    simp -zeta only [IdleCDOEpochVariant.sendFundsToBorrower, IdleCDOEpochVariant.getFundsFromBorrower,
      IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._borrower,
      IdleCDOEpochVariant._strategyBorrower, IdleCDOEpochVariant._transferUnderlyingsFrom,
      IdleCDOEpochVariant._safeTransferFrom, IdleCDOEpochVariant._transferUnderlyings,
      IdleCDOEpochVariant._safeTransfer]
    repeat' (first
      | epoch_zeta_scalar
      | epoch_guarded_jp
      | funds_structural
      | cdo_epoch_token_hop
      | exact cdo_viewRet
      | exact cdo_withCallsRd
      | apply_assumption
      | hoare_step)

theorem public_funds_apr0_frames {s t : ContractState} (entry : Apr0FundsEntry)
    (hi : InvInterface.InvFacts s) (h : entry.body s = .success () t) :
    (∀ e, (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
    (∀ (u : Address) (offset : Nat), (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset) ∧
    epoch (strategyView t) = epoch (strategyView s) ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
  have hr := (public_funds_apr0_frame (strategyOf s) (tokenOf s) (aaOf s) entry
    s () t (deployment_stopInv hi.deployment) h).1
  have hs : strategyOf t = strategyOf s := by
    unfold strategyOf
    exact congrArg wordToAddress (hr.1.1.addr.keys (.addr strategySlot) trivial)
  have hn := natne hi.deployment.cdo.ne_strat.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    simp only [strategyView, ContractState.enterHop_readMapUint, hs]
    exact hr.2.1.foreignPrice _ hn e
  · intro u offset
    simp only [strategyView, ContractState.enterHop_readMapChain, hs]
    exact hr.2.2.foreignReceipt _ hn u offset
  · simp only [epoch, strategyView, ContractState.enterHop_readSlot, hs]
    exact hr.2.1.foreignCounter _ hn
  · exact (public_funds_default_frame (strategyOf s) (tokenOf s) entry _ _ _
      (deployment_cdoFrm hi.deployment _) h).1.keep_eq _ (Or.inl rfl)

theorem public_funds_preserves_Apr0RateFresh {s t : ContractState} (entry : Apr0FundsEntry)
    (hi : InvInterface.InvFacts s) (hf : Apr0RateFresh s)
    (h : entry.body s = .success () t) : Apr0RateFresh t := by
  have hr := public_funds_apr0_frames entry hi h
  intro hn e he
  rw [hr.2.2.1] at he
  rw [hr.1 e]
  exact hf (hr.2.2.2.symm.trans hn) e he

theorem public_instant_funds_apr0_frame (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (apr0StartFrm strat tok aa) (IdleCDOEpochVariant.getInstantWithdrawFunds ctx) := by
  repeat' (first
    | apr0_start_scope_write_leaf
    | apr0_start_scope_token_leaf
    | apr0_start_scope_callee_leaf
    | address_versions_cdo_helper
    | exact apr0_start_view
    | exact apr0_start_calls
    | exact apr0_start_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | apr0_start_scope_structural
    | apply_assumption
    | hoare_step)

theorem public_instant_funds_apr0_frames {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} (hi : InvInterface.InvFacts s)
    (h : IdleCDOEpochVariant.getInstantWithdrawFunds ctx s = .success () t) :
    (∀ e, (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
    (∀ (u : Address) (offset : Nat), (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset) ∧
    epoch (strategyView t) = epoch (strategyView s) := by
  have hr := (public_instant_funds_apr0_frame (strategyOf s) (tokenOf s) (aaOf s) ctx
    s () t (deployment_stopInv hi.deployment) h).1
  have hs : strategyOf t = strategyOf s := by
    unfold strategyOf
    exact congrArg wordToAddress (hr.1.1.addr.keys (.addr strategySlot) trivial)
  have hn := natne hi.deployment.cdo.ne_strat.symm
  refine ⟨?_, ?_, ?_⟩
  · intro e
    simp only [strategyView, ContractState.enterHop_readMapUint, hs]
    exact hr.2.1.foreignPrice _ hn e
  · intro u offset
    simp only [strategyView, ContractState.enterHop_readMapChain, hs]
    exact hr.2.2.foreignReceipt _ hn u offset
  · simp only [epoch, strategyView, ContractState.enterHop_readSlot, hs]
    exact hr.2.1.foreignCounter _ hn

theorem public_instant_funds_preserves_Apr0RateFresh {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} (hi : InvInterface.InvFacts s) (hf : Apr0RateFresh s)
    (h : IdleCDOEpochVariant.getInstantWithdrawFunds ctx s = .success () t) : Apr0RateFresh t := by
  have hz : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
    by_contra hn
    exact getInstantWithdrawFunds_requires_running h (hi.default_phase.defaulted_stopped hn)
  have hr := public_instant_funds_apr0_frames hi h
  intro _ e he
  rw [hr.2.2] at he
  rw [hr.1 e]
  exact hf hz e he

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
