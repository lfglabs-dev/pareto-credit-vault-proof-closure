import ParetoCreditVault.Audit.Verity.Source.InvariantEpochFunds

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

elab "funds_post_attempt" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``StopPost do throwError "not StopPost"
  let c := target.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.tryWith do throwError "not tryWith"
  evalTactic (← `(tactic| refine StopPost.attempt ?_ (fun _ => ?_) (fun _ => ?_)))

/-- An entry invariant carrying the lifecycle clause through framed prefixes. -/
def lifecycleFrm (strat tok : Address) : Frm where
  R := CdoRel strat lifecycleKeep
  I := fun s => CdoInv strat tok s ∧ RunningEndDate s
  refl := (cdoFrm strat tok lifecycleKeep).refl
  trans := (cdoFrm strat tok lifecycleKeep).trans

theorem lifecycle_step {strat tok : Address} {s t : ContractState}
    (hi : (lifecycleFrm strat tok).I s) (hr : CdoRel strat lifecycleKeep s t) :
    (lifecycleFrm strat tok).R s t ∧ (lifecycleFrm strat tok).I t :=
  ⟨hr,inv_of_rel hi.1 hr,RunningEndDate.transport hi.2
    (hr.keep_eq _ (Or.inl (Or.inl rfl))) (hr.keep_eq _ (Or.inl (Or.inr rfl)))⟩

theorem lifecycle_lift {strat tok : Address} {α : Type} {c : Contract α}
    (hf : Hoare (cdoFrm strat tok lifecycleKeep) c) : Hoare (lifecycleFrm strat tok) c := by
  intro s v t hi h
  exact lifecycle_step hi (hf s v t hi.1 h).1

theorem lifecycle_selfCall {strat tok : Address} {α : Type} {c : Contract α}
    (hf : Hoare (lifecycleFrm strat tok) c) : Hoare (lifecycleFrm strat tok) (Contract.selfCall c) := by
  refine Hoare.selfCall' hf ?_ ?_
  · intro s hi
    exact (lifecycle_step (t := {s with sender := s.thisAddress,msgValue := 0,returndata := []}) hi ⟨fun _ _ => rfl,fun _ => rfl,rfl,rfl,rfl⟩).symm
  · intro s t hi hr hit
    have hback : CdoRel strat lifecycleKeep t
        {t with sender := s.sender,thisAddress := s.thisAddress,msgValue := s.msgValue} :=
      ⟨fun _ _ => rfl,fun _ => rfl,hr.this_eq.symm,rfl,rfl⟩
    exact lifecycle_step hi ((lifecycleFrm strat tok).trans hr hback)

theorem lifecycle_collect_instant {strat tok : Address} (ctx : Contracts.ExecutableCallContext)
    (a : Address) (amount : Uint256)
    (ha : ∃ s, (lifecycleFrm strat tok).I s ∧ a = s.readAddrSlot strategySlot) :
    Hoare (lifecycleFrm strat tok) (IdleCDOEpochVariant._strategyCollectInstantWithdrawFunds ctx a amount) := by
  apply lifecycle_lift
  obtain ⟨s,hi,he⟩ := ha
  rw [he,hi.1.strat_eq]
  simp -zeta only [IdleCDOEpochVariant._strategyCollectInstantWithdrawFunds]
  exact cdo_hop_strategy (fun x => StepsStrategy.collectInstantWithdrawFunds_frame x ctx amount)

theorem lifecycle_setStorage {strat tok : Address} (f : StorageSlot Uint256) (v : Uint256)
    (hk : ¬ lifecycleKeep f.slot) (hpb : f.slot ≠ pbSlot) :
    Hoare (lifecycleFrm strat tok) (setStorage f v) :=
  lifecycle_lift (Hoare.setStorage' _ _ (cdo_writeSlot _ _ hk hpb))

theorem lifecycle_post {strat tok : Address} {α : Type} {c : Contract α}
    (hf : Hoare (lifecycleFrm strat tok) c) : StopPost (lifecycleFrm strat tok) RunningEndDate c :=
  fun s v t hi h => (hf s v t hi h).2.2

theorem lifecycle_default_post {strat tok : Address} (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : StopPost (lifecycleFrm strat tok) RunningEndDate
      (IdleCDOEpochVariant._handleBorrowerDefault ctx amount) := by
  intro s v t hi h
  cases v
  exact RunningEndDate.of_stopped (handleBorrowerDefault_stopped h)

theorem lifecycle_pending_frame {strat tok : Address} :
    Hoare (lifecycleFrm strat tok) IdleCDOEpochVariant._pendingInstant := by
  apply lifecycle_lift
  simp -zeta only [IdleCDOEpochVariant._pendingInstant,IdleCDOEpochVariant._strategyPendingInstantWithdraws]
  repeat' (first | exact cdo_viewRet | hoare_step)

theorem lifecycle_notallowed_frame {strat tok : Address} (b : Bool) :
    Hoare (lifecycleFrm strat tok) (IdleCDOEpochVariant._checkNotAllowed b) := by
  apply lifecycle_lift
  simp -zeta only [IdleCDOEpochVariant._checkNotAllowed]
  repeat' hoare_step

elab "funds_named_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  let isHoare := target.getAppFn.isConstOf ``Hoare
  let isPost := target.getAppFn.isConstOf ``StopPost
  unless isHoare || isPost do throwError "not a program goal"
  let c := target.getAppArgs.back!.consumeMData
  let head := c.getAppFn
  unless head.isConst do throwError "not a named body"
  if isHoare && head.isConstOf ``Contract.selfCall then
    evalTactic (← `(tactic| exact lifecycle_selfCall (lifecycle_lift (cdo_funds_get_frame _ _ _ _))))
  else if isHoare && head.isConstOf ``IdleCDOEpochVariant._checkOnlyOwnerOrManager then
    evalTactic (← `(tactic| exact lifecycle_lift (_checkOnlyOwnerOrManager_frame _ _ _)))
  else if isHoare && head.isConstOf ``IdleCDOEpochVariant._strategyCollectInstantWithdrawFunds then
    evalTactic (← `(tactic| exact lifecycle_collect_instant _ _ _ (by assumption)))
  else if isHoare && head.isConstOf ``IdleCDOEpochVariant._pendingInstant then
    evalTactic (← `(tactic| exact lifecycle_pending_frame))
  else if isHoare && head.isConstOf ``IdleCDOEpochVariant._checkNotAllowed then
    evalTactic (← `(tactic| exact lifecycle_notallowed_frame _))
  else if isPost && head.isConstOf ``IdleCDOEpochVariant._handleBorrowerDefault then
    evalTactic (← `(tactic| exact lifecycle_default_post _ _))
  else if isPost && head.isConstOf ``Verity.setStorage then
    evalTactic (← `(tactic| exact lifecycle_post (lifecycle_setStorage _ _ (by unfold lifecycleKeep; decide) (by decide))))
  else if isPost && (head.isConstOf ``Pure.pure || head.isConstOf ``Verity.pure) then
    evalTactic (← `(tactic| exact lifecycle_post (Hoare.pure' _)))
  else throwError "no lifecycle leaf for this body"

/-- The complete instant-funding transaction keeps the clause normally and
establishes stopped on borrower failure. No pre-end-date assumption is added. -/
theorem getInstantWithdrawFunds_preserves_RunningEndDate (ctx : Contracts.ExecutableCallContext)
    {s t : ContractState} (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.getInstantWithdrawFunds ctx s = .success () t) : RunningEndDate t := by
  have hp : StopPost (lifecycleFrm (strategyOf s) (tokenOf s)) RunningEndDate
      (IdleCDOEpochVariant.getInstantWithdrawFunds ctx) := by
    simp -zeta only [IdleCDOEpochVariant.getInstantWithdrawFunds,
      IdleCDOEpochVariant._collectInstantWithdrawFunds]
    repeat' (first
      | post_zeta_scalar
      | post_guarded_jp
      | post_structural
      | funds_post_attempt
      | funds_named_leaf
      | epoch_zeta_scalar
      | epoch_guarded_jp
      | assumption
      | hoare_step)
  exact hp s () t ⟨deployment_cdoFrm hw lifecycleKeep,hi⟩ h

namespace EpochInstantFundsWitness
open Steps.Witness

def normalBefore : ContractState :=
  (Interest1Stop.tickState EpochEndWitness.started 20000 user).writeContractSlot strat.toNat 212 1

def defaultBefore : ContractState :=
  FundingNonvacuity.before.writeAddrSlot IdleCDOEpochVariant._owner.slot user

def after (s : ContractState) := Interest1Stop.Episode.runPost (IdleCDOEpochVariant.getInstantWithdrawFunds ctx) s

theorem normal_wiring : DeploymentWiring normalBefore := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem default_wiring : DeploymentWiring defaultBefore := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem normal_success : IdleCDOEpochVariant.getInstantWithdrawFunds ctx normalBefore =
    .success () (after normalBefore) := by
  obtain ⟨v,h⟩ := Interest1Stop.Episode.runPost_success
    (IdleCDOEpochVariant.getInstantWithdrawFunds ctx) normalBefore (by decide +kernel)
  cases v
  exact h

theorem default_success : IdleCDOEpochVariant.getInstantWithdrawFunds ctx defaultBefore =
    .success () (after defaultBefore) := by
  obtain ⟨v,h⟩ := Interest1Stop.Episode.runPost_success
    (IdleCDOEpochVariant.getInstantWithdrawFunds ctx) defaultBefore (by decide +kernel)
  cases v
  exact h

theorem normal_nonvacuous : ∃ s t, DeploymentWiring s ∧ RunningEndDate s ∧
    IdleCDOEpochVariant.getInstantWithdrawFunds ctx s = .success () t ∧ RunningEndDate t := by
  have hi : RunningEndDate normalBefore := by intro _; decide +kernel
  exact ⟨normalBefore,after normalBefore,normal_wiring,hi,normal_success,
    getInstantWithdrawFunds_preserves_RunningEndDate ctx normal_wiring hi normal_success⟩

theorem default_nonvacuous : ∃ s t, DeploymentWiring s ∧ RunningEndDate s ∧
    IdleCDOEpochVariant.getInstantWithdrawFunds ctx s = .success () t ∧ RunningEndDate t := by
  have hi : RunningEndDate defaultBefore := by intro _; decide +kernel
  exact ⟨defaultBefore,after defaultBefore,default_wiring,hi,default_success,
    getInstantWithdrawFunds_preserves_RunningEndDate ctx default_wiring hi default_success⟩

theorem branch_effects :
    normalBefore.storageWords (.contractSlot strat.toNat 212) = 1 ∧
    (after normalBefore).readSlot IdleCDOEpochVariant.defaulted.slot = 0 ∧
    (after normalBefore).readSlot IdleCDOEpochVariant.allowInstantWithdraw.slot = 1 ∧
    defaultBefore.storageWords (.contractSlot strat.toNat 212) = 1 ∧
    (after defaultBefore).readSlot IdleCDOEpochVariant.defaulted.slot = 1 ∧
    (after defaultBefore).readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 := by
  decide +kernel
end EpochInstantFundsWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
