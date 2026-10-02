import ParetoCreditVault.Audit.Verity.Source.InvariantLossStopScope
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem lossStop_strategy_address {cdo strat tok aa : Address} {strict running : Bool} {a : Address}
    (ha : ∃ s, (lossStopFrm cdo strat tok aa strict running).I s ∧ a = s.readAddrSlot strategySlot) : a = strat := by
  obtain ⟨s,hi,ha⟩ := ha
  exact ha.trans hi.scope.base.strat_eq

theorem ParkedLoss.relaxed {strat : Address} {s : ContractState} (hi : ParkedLoss true strat s) : ParkedLoss false strat s := by
  intro e hn
  exact Nat.le_of_lt (hi e hn)

theorem ParkedLoss.enter_relaxed {strat : Address} {s : ContractState} (hi : ParkedLoss false strat s) :
    ActiveLossPriceEpochsRelaxed (s.enterHop s.thisAddress strat) := by
  intro e hn
  have hm := ClaimCore.enterHop_plainNonSlot s s.thisAddress strat (.mapUint 230 e) rfl
  have hs := ClaimCore.enterHop_slot s s.thisAddress strat 216
  simpa only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readSlot,ContractState.storage,hm,hs,Bool.false_eq_true,if_false]
    using hi e (by simpa only [ContractState.readMapUint,ContractState.storageMapUint,hm] using hn)

theorem ParkedLoss.exit_relaxed {strat : Address} {s q : ContractState}
    (hne : s.thisAddress ≠ strat) (hi : ActiveLossPriceEpochsRelaxed q) :
    ParkedLoss false strat (s.exitHop q s.thisAddress strat) := by
  intro e hn
  rw [ClaimCore.exitHop_scoped_callee s q s.thisAddress strat (natne hne) _ rfl] at hn
  rw [ClaimCore.exitHop_contractSlot_callee s q s.thisAddress strat (natne hne) 216]
  exact hi e hn

theorem ParkedLoss.exit_strict {strat : Address} {s q : ContractState}
    (hne : s.thisAddress ≠ strat) (hi : ActiveLossPriceEpochs q) :
    ParkedLoss true strat (s.exitHop q s.thisAddress strat) := by
  intro e hn
  rw [ClaimCore.exitHop_scoped_callee s q s.thisAddress strat (natne hne) _ rfl] at hn
  rw [ClaimCore.exitHop_contractSlot_callee s q s.thisAddress strat (natne hne) 216]
  exact hi e hn

/-- A complete generated collection changes strict boundary input into the
relaxed running-phase clause. No intermediate post-invariant is assumed. -/
theorem lossStop_collect {cdo strat tok aa : Address} (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    {s t : ContractState} (hi : (lossStopFrm cdo strat tok aa true true).I s)
    (h : IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx strat amount s = .success () t) :
    (lossStopFrm cdo strat tok aa false true).I t := by
  change Contract.hopCall strat (IdleCreditVault.collectWithdrawFunds ctx amount) s = .success () t at h
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.scope.base.this_ne_strat).mp h
  have hu : (s.enterHop s.thisAddress strat).thisAddress ≠ (s.enterHop s.thisAddress strat).readAddrSlot 204 := by
    rw [enterHop_readAddrSlot]
    change strat ≠ stratTok s strat 204
    rw [hi.underlying]
    exact hi.scope.base.tok_ne_strat.symm
  have hp := lossCollect_preserves_relaxed ctx amount hu hi.price.relaxed.enter_relaxed hq
  have hs := (lifecycleScope_hop strat (strategy_financial_addressVersions (.collect ctx amount))
    (strategy_financial_wordScope (.collect ctx amount)) _ _ _ hi.scope
    (hopCall_success hi.scope.base.this_ne_strat |>.mpr ⟨q,hq,rfl⟩)).1
  have hr := (stop_hop_strategy (keep := runningKeep) ⟨s,hi.scope,hi.scope.base.strat_eq.symm⟩
    (fun x => collectWithdrawFunds_frame x ctx amount) _ _ _ hi.scope
    (hopCall_success hi.scope.base.this_ne_strat |>.mpr ⟨q,hq,rfl⟩)).1
  have hil : (lossStopFrm cdo strat tok aa false true).I s :=
    ⟨hi.scope,hi.root,hi.strategyCdo,hi.underlying,hi.price.relaxed,hi.running⟩
  exact (lossStop_step hil hs (ParkedLoss.exit_relaxed hi.scope.base.this_ne_strat hp)
    (fun hr' => by rw [hr.keep_eq 286 (Or.inl rfl)]; exact hi.running hr')).2

/-- Complete generated deposit restores strictness before the stop clears running. -/
theorem lossStop_deposit {ctx : Contracts.ExecutableCallContext} {cdo strat tok aa : Address}
    (href : RefinesPareto ctx cdo strat tok) (amount : Uint256) {s t : ContractState} {v : Uint256}
    (hi : (lossStopFrm cdo strat tok aa false true).I s)
    (h : IdleCDOEpochVariant._strategyDeposit ctx strat amount s = .success v t) :
    (lossStopFrm cdo strat tok aa true false).I t := by
  simp only [IdleCDOEpochVariant._strategyDeposit] at h
  obtain ⟨v',u,hCall,hPure⟩ := bindM_success.mp h
  obtain ⟨rfl,rfl⟩ := pure_success.mp hPure
  clear h
  have h := hCall
  change Contract.hopCall strat (IdleCreditVault.deposit ctx amount) s = .success _ _ at h
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.scope.base.this_ne_strat).mp h
  have hcdo : (s.enterHop s.thisAddress strat).readAddrSlot 205 = cdo := by
    rw [enterHop_readAddrSlot]
    exact hi.strategyCdo
  have hne : (s.enterHop s.thisAddress strat).thisAddress ≠ cdo := by
    change strat ≠ cdo
    rw [← hi.root]
    exact hi.scope.base.this_ne_strat.symm
  have hut : (s.enterHop s.thisAddress strat).thisAddress ≠ (s.enterHop s.thisAddress strat).readAddrSlot 204 := by
    rw [enterHop_readAddrSlot]
    change strat ≠ stratTok s strat 204
    rw [hi.underlying]
    exact hi.scope.base.tok_ne_strat.symm
  have hrun : (s.enterHop s.thisAddress strat).storageWords (.contractSlot cdo.toNat 286) ≠ 0 := by
    rw [← hi.root,enterHop_callerSlot]
    exact hi.running rfl
  have hp := deposit_running_restores_strict href hcdo hne hut hrun hi.price.enter_relaxed hq
  have hs := (lifecycleScope_hop strat (strategy_financial_addressVersions (.deposit ctx amount))
    (strategy_financial_wordScope (.deposit ctx amount)) _ _ _ hi.scope
    (hopCall_success hi.scope.base.this_ne_strat |>.mpr ⟨q,hq,rfl⟩)).1
  have htScope := (lifecycleScope_step hi.scope hs).2
  refine ⟨htScope,hs.1.addr.this_eq.trans hi.root,?_,?_,ParkedLoss.exit_strict hi.scope.base.this_ne_strat hp,?_⟩
  · unfold stratTok
    rw [hs.1.addr.keys (.scoped strat.toNat (.addr 205)) (natne hi.scope.base.this_ne_strat.symm)]
    exact hi.strategyCdo
  · unfold stratTok
    rw [hs.1.addr.keys (.scoped strat.toNat (.addr 204)) (natne hi.scope.base.this_ne_strat.symm)]
    exact hi.underlying
  · intro h; cases h

theorem lossStop_handler_post {cdo strat tok aa : Address} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    StopPost (lossStopFrm cdo strat tok aa true true) (ParkedLoss true strat)
      (IdleCDOEpochVariant._handleBorrowerDefault ctx amount) := by
  intro s v t hi h
  cases v
  have hw := handleBorrowerDefault_world_frame hi.scope.base.pb0 h
  exact hi.price.transport (fun e => hw (.scoped strat.toNat (.mapUint 230 e)) (by simp))
    (hw (.contractSlot strat.toNat 216) (by simp))

namespace LossStopTransitionsWitness
open Steps.StopWitness Steps.StopFundedWitness

def before := Links.writeKey LossStopScopeWitness.before (.scoped tokAddr.toNat (.map 0 cdoAddr)) 1000
def collected := Interest1Stop.Episode.runPost (IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx stratAddr 19) before
def deposited := Interest1Stop.Episode.runPost (IdleCDOEpochVariant._strategyDeposit ctx stratAddr 0) collected

theorem before_inv : LossStopInv cdoAddr stratAddr tokAddr aaAddr true true before := by
  refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel,?_,fun _ => by decide +kernel⟩
  · constructor
    · constructor
      all_goals first | exact ⟨by decide +kernel,by decide +kernel⟩ | decide +kernel
    all_goals decide +kernel
  · intro e hn
    have hm : before.storageWords (.scoped stratAddr.toNat (.mapUint 230 e)) =
        LossStopScopeWitness.before.storageWords (.scoped stratAddr.toNat (.mapUint 230 e)) := rfl
    have he : before.storageWords (.contractSlot stratAddr.toNat 216) =
        LossStopScopeWitness.before.storageWords (.contractSlot stratAddr.toNat 216) := rfl
    rw [he]
    exact (LossStopScopeWitness.before_inv true true).price e (by simpa only [hm] using hn)

theorem simultaneous_nonvacuous : ∃ s u t v,
    RefinesPareto ctx cdoAddr stratAddr tokAddr ∧
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr true true).I s ∧
    IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx stratAddr 19 s = .success () u ∧
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr false true).I u ∧
    u.storageWords (.scoped stratAddr.toNat (.mapUint 230 0)) ≠ 0 ∧
    IdleCDOEpochVariant._strategyDeposit ctx stratAddr 0 u = .success v t ∧
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr true false).I t := by
  have hc : Steps.Witness.okB ((IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx stratAddr 19).run before) = true := by decide +kernel
  have hd : Steps.Witness.okB ((IdleCDOEpochVariant._strategyDeposit ctx stratAddr 0).run collected) = true := by decide +kernel
  obtain ⟨x,hc⟩ := Interest1Stop.Episode.runPost_success _ _ hc
  cases x
  obtain ⟨v,hd⟩ := Interest1Stop.Episode.runPost_success _ _ hd
  have href : RefinesPareto ctx cdoAddr stratAddr tokAddr := pareto_refines _ _ _
  have hu := lossStop_collect ctx 19 before_inv hc
  exact ⟨before,collected,deposited,v,href,before_inv,hc,hu,by decide +kernel,hd,
    lossStop_deposit href 0 hu hd⟩

theorem handler_nonvacuous : ∃ s t,
    (lossStopFrm cdoAddr stratAddr tokAddr aaAddr true true).I s ∧
    IdleCDOEpochVariant._handleBorrowerDefault ctx 10 s = .success () t ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = 1 ∧ ParkedLoss true stratAddr t := by
  have hok : Steps.Witness.okB ((IdleCDOEpochVariant._handleBorrowerDefault ctx 10).run before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  cases v
  have h := run_success_iff.mp h
  exact ⟨before,t,before_inv,h,handleBorrowerDefault_defaulted before_inv.scope.base.pb0 h,
    lossStop_handler_post ctx 10 _ _ _ before_inv h⟩
end LossStopTransitionsWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant

