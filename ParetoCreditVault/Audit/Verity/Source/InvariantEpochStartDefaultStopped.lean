import ParetoCreditVault.Audit.Verity.Source.InvariantEpochDefaultZeroFrame
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStartDefaultGuard

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem defaultZero_post {strat tok aa : Address} {α : Type} {body : Contract α}
    (hf : Hoare (defaultZeroFrm strat tok aa) body) :
    StopPost (defaultZeroFrm strat tok aa) DefaultStopped body := by
  intro s v t hi h hd
  exact False.elim (hd (hf _ _ _ hi h).2.2)

theorem defaultZero_handler_post {strat tok aa : Address} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    StopPost (defaultZeroFrm strat tok aa) DefaultStopped (IdleCDOEpochVariant._handleBorrowerDefault ctx amount) :=
  fun _ _ _ _ h => handleBorrowerDefault_establishes_DefaultStopped h

theorem defaultZero_post_pb0 {strat tok aa : Address} {β : Type} {k : Uint256 → Contract β}
    (hk : StopPost (defaultZeroFrm strat tok aa) DefaultStopped (k 0)) :
    StopPost (defaultZeroFrm strat tok aa) DefaultStopped (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>= k) := by
  intro s v t hi h
  obtain ⟨a,s1,h1,h2⟩ := bindM_success.mp h
  obtain ⟨hv,he⟩ := getStorage_inv h1
  rw [he,hv,hi.1.base.pb0] at h2
  exact hk _ _ _ hi h2

elab "default_post_helper" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``StopPost do throwError "not post"
  let head := target.getAppArgs.back!.consumeMData.getAppFn
  if head.isConstOf ``IdleCDOEpochVariant._handleBorrowerDefault then
    evalTactic (← `(tactic| exact defaultZero_handler_post _ _))
  else if head.isConst && head.constName!.toString.startsWith "ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant." then
    evalTactic (← `(tactic| unfold $(mkIdent head.constName!)))
  else throwError "not CDO"

elab "default_post_structural" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``StopPost do throwError "not post"
  let c := target.getAppArgs.back!.consumeMData
  let head := c.getAppFn
  if head.isConstOf ``Bind.bind || head.isConstOf ``Verity.bind then
    let bound := c.getAppArgs[c.getAppArgs.size - 2]!.consumeMData
    if bound.getAppFn.isConstOf ``getStorage then
      if ← isDefEq bound.getAppArgs.back! (← elabTerm (← `(IdleCDOEpochVariant.isProgrammableBorrower)) none) then
        evalTactic (← `(tactic| refine defaultZero_post_pb0 ?_; simp -zeta only [bne_self_eq_false,Bool.false_eq_true,Bool.and_false,Bool.false_and,Bool.and_true,Bool.true_and,↓reduceIte]))
      else evalTactic (← `(tactic| post_structural))
    else evalTactic (← `(tactic| post_structural))
  else if head.isConstOf ``Contract.tryWith then
    evalTactic (← `(tactic| refine StopPost.attempt ?_ (fun _ => ?_) (fun _ => ?_)))
  else if head.isConstOf ``ite then
    evalTactic (← `(tactic| post_structural))
  else if head.isConst then
    evalTactic (← `(tactic| refine defaultZero_post ?_))
  else throwError "not structural"

theorem startEpoch_defaultZero_post (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) :
    StopPost (defaultZeroFrm strat tok aa) DefaultStopped (IdleCDOEpochVariant.startEpoch ctx) := by
  repeat' (first
    | default_post_helper
    | default_zero_write_leaf
    | default_zero_token_leaf
    | default_zero_callee_leaf
    | address_versions_cdo_helper
    | exact defaultZero_view
    | exact defaultZero_calls
    | exact defaultZero_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | post_zeta_scalar
    | post_guarded_jp
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | default_post_structural
    | default_zero_structural
    | apply_assumption
    | hoare_step)

theorem startEpoch_establishes_DefaultStopped (ctx : Contracts.ExecutableCallContext)
    {s t : ContractState} (hw : DeploymentWiring s)
    (h : IdleCDOEpochVariant.startEpoch ctx s = .success () t) : DefaultStopped t :=
  startEpoch_defaultZero_post _ _ _ ctx _ _ _
    ⟨deployment_stopInv hw,startEpoch_requires_defaulted_zero h⟩ h


theorem getInstantWithdrawFunds_requires_running {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {v : Unit}
    (h : IdleCDOEpochVariant.getInstantWithdrawFunds ctx s = .success v t) :
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
  simp only [IdleCDOEpochVariant.getInstantWithdrawFunds] at h
  peel u a hA
  have hprefix := (Interest1Start.checkOnlyOwnerOrManager_eq _ _ _ trivial hA).1.1
  peel pb b hB
  obtain ⟨hvB,hsB⟩ := getStorage_inv hB
  rw [hsB,hvB] at h
  peel running c hC
  obtain ⟨hvC,hsC⟩ := getStorage_inv hC
  rw [hsC,hvC] at h
  peel now d hD
  obtain ⟨hvD,hsD⟩ := blockTimestamp_inv hD
  rw [hsD,hvD] at h
  peel deadline e hE
  obtain ⟨hvE,hsE⟩ := getStorage_inv hE
  rw [hsE,hvE] at h
  peel u f hF
  obtain ⟨hna,-⟩ := Interest1Start.checkNotAllowed_inv hF
  intro hz
  have hr : a.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 := by
    change a.storageWords (.slot _) = 0
    rw [hprefix]
    exact hz
  simp only [hr,beq_self_eq_true,Bool.or_true,Bool.true_or] at hna
  cases hna

theorem instantFunds_defaultZero_post (strat tok aa : Address) (ctx : Contracts.ExecutableCallContext) :
    StopPost (defaultZeroFrm strat tok aa) DefaultStopped (IdleCDOEpochVariant.getInstantWithdrawFunds ctx) := by
  repeat' (first
    | default_post_helper
    | default_zero_write_leaf
    | default_zero_token_leaf
    | default_zero_callee_leaf
    | address_versions_cdo_helper
    | exact defaultZero_view
    | exact defaultZero_calls
    | exact defaultZero_event
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | post_zeta_scalar
    | post_guarded_jp
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | default_post_structural
    | default_zero_structural
    | apply_assumption
    | hoare_step)


theorem getInstantWithdrawFunds_preserves_DefaultStopped (ctx : Contracts.ExecutableCallContext)
    {s t : ContractState} (hw : DeploymentWiring s) (hi : DefaultStopped s)
    (h : IdleCDOEpochVariant.getInstantWithdrawFunds ctx s = .success () t) : DefaultStopped t := by
  have hz : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
    by_contra hd
    exact getInstantWithdrawFunds_requires_running h (hi hd)
  exact instantFunds_defaultZero_post _ _ _ ctx _ _ _ ⟨deployment_stopInv hw,hz⟩ h

namespace StartDefaultStoppedWitness
open Steps.Witness

def before (caught : Bool) : ContractState := if caught then
    let s := Links.writeScopedAddr EpochEndWitness.before strat IdleCreditVault.borrower.slot zeroAddress
    let s := s.writeContractSlot strat.toNat IdleCreditVault.totEpochDeposits.slot 1
    Links.writeKey s (.scoped tok.toNat (.map Tokens.ERC20._balances.slot strat)) 1
  else EpochEndWitness.before

def after (caught : Bool) : ContractState := Interest1Stop.Episode.runPost (IdleCDOEpochVariant.startEpoch ctx) (before caught)

theorem branches_nonvacuous : ∀ caught : Bool, ∃ s t,
    DeploymentWiring s ∧ s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 ∧
    (defaultZeroFrm (strategyOf s) (tokenOf s) (aaOf s)).I s ∧
    StopPost (defaultZeroFrm (strategyOf s) (tokenOf s) (aaOf s)) DefaultStopped (IdleCDOEpochVariant.startEpoch ctx) ∧
    (lifecycleScopeFrm (strategyOf s) (tokenOf s) (aaOf s)).I s ∧
    Hoare (lifecycleScopeFrm (strategyOf s) (tokenOf s) (aaOf s)) (IdleCDOEpochVariant.startEpoch ctx) ∧
    IdleCDOEpochVariant.startEpoch ctx s = .success () t ∧
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = (if caught then 1 else 0) := by
  intro caught
  have hw : DeploymentWiring (before caught) := by
    cases caught
    · exact EpochEndWitness.before_wiring
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · constructor <;> decide +kernel
      all_goals decide +kernel
  have hd : (before caught).readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by cases caught <;> decide +kernel
  have hok : okB ((IdleCDOEpochVariant.startEpoch ctx).run (before caught)) = true := by cases caught <;> decide +kernel
  obtain ⟨v,hs⟩ := Interest1Stop.Episode.runPost_success (IdleCDOEpochVariant.startEpoch ctx) (before caught) hok
  cases v
  have hp := lifecycleScope_preserves_wiring_versions (cdo_start_lifecycleScope _ _ _ _) hw hs
  have hflag : (after caught).readSlot IdleCDOEpochVariant.defaulted.slot = (if caught then 1 else 0) := by cases caught <;> decide +kernel
  exact ⟨before caught,after caught,hw,hd,⟨deployment_stopInv hw,hd⟩,startEpoch_defaultZero_post _ _ _ _,
    deployment_lifecycleScope hw,cdo_start_lifecycleScope _ _ _ _,hs,hp.1,
    startEpoch_preserves_RunningEndDate hw hs,startEpoch_establishes_DefaultStopped ctx hw hs,hp.2.1,hp.2.2,hflag⟩

end StartDefaultStoppedWitness

namespace InstantDefaultStoppedWitness
open Steps.Witness

def before (caught : Bool) : ContractState := if caught then EpochInstantFundsWitness.defaultBefore else EpochInstantFundsWitness.normalBefore

theorem branches_nonvacuous : ∀ caught : Bool, ∃ s t,
    DeploymentWiring s ∧ DefaultStopped s ∧ s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 ∧
    (defaultZeroFrm (strategyOf s) (tokenOf s) (aaOf s)).I s ∧
    StopPost (defaultZeroFrm (strategyOf s) (tokenOf s) (aaOf s)) DefaultStopped (IdleCDOEpochVariant.getInstantWithdrawFunds ctx) ∧
    IdleCDOEpochVariant.getInstantWithdrawFunds ctx s = .success () t ∧
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 ∧ DefaultStopped t ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = (if caught then 1 else 0) := by
  intro caught
  have hw : DeploymentWiring (before caught) := by cases caught; exact EpochInstantFundsWitness.normal_wiring; exact EpochInstantFundsWitness.default_wiring
  have hd : (before caught).readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by cases caught <;> decide +kernel
  have hi : DefaultStopped (before caught) := fun h => False.elim (h hd)
  have hs : IdleCDOEpochVariant.getInstantWithdrawFunds ctx (before caught) = .success () (EpochInstantFundsWitness.after (before caught)) := by
    cases caught
    · exact EpochInstantFundsWitness.normal_success
    · exact EpochInstantFundsWitness.default_success
  have hflag : (EpochInstantFundsWitness.after (before caught)).readSlot IdleCDOEpochVariant.defaulted.slot = (if caught then 1 else 0) := by cases caught <;> decide +kernel
  exact ⟨before caught,EpochInstantFundsWitness.after (before caught),hw,hi,hd,⟨deployment_stopInv hw,hd⟩,
    instantFunds_defaultZero_post _ _ _ _,hs,getInstantWithdrawFunds_requires_running hs,
    getInstantWithdrawFunds_preserves_DefaultStopped ctx hw hi hs,hflag⟩

end InstantDefaultStoppedWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
