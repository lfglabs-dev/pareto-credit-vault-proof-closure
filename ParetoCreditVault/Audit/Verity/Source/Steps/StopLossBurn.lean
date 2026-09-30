import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossPreview
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def strategyBurn (u : ContractState) (a : Address) (amount : Uint256) : ContractState :=
  let u1 := mapState u 101 a (EVM.Uint256.sub (u.readMap 101 a) amount)
  u1.writeSlot 103 (EVM.Uint256.sub (u1.readSlot 103) amount)

set_option maxHeartbeats 1500000 in
theorem strategy_burnStrategyTokens_success {amount : Uint256} {u t : ContractState} {x : Unit}
    (h : IdleCreditVault.burnStrategyTokens amount u = .success x t) :
    u.sender = u.readAddrSlot 205 ∧ Jrnl (strategyBurn u u.sender amount) t := by
  simp only [IdleCreditVault.burnStrategyTokens, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._burn, IdleCreditVault._beforeTokenTransfer, IdleCreditVault._afterTokenTransfer,
    Contracts.emit, bind_assoc_c, pure_bind_c, ite_bind_c] at h
  request_run
  all_goals refine ⟨?_, ?_⟩
  all_goals simp_all [strategyBurn, IdleCreditVault._totalSupply, IdleCreditVault._balances, IdleCreditVault.idleCDO]
  all_goals simp [Jrnl, withEvent]

def stopLossBurnState (s : ContractState) (strat : Address) (loss : Uint256) : ContractState :=
  hopEffect s strat (fun u => strategyBurn u u.sender loss)

theorem stopLossBurn_success {ctx : Contracts.ExecutableCallContext}
    {strat : Address} {loss : Uint256} {s t : ContractState}
    (hne : s.thisAddress ≠ strat)
    (h : IdleCDOEpochVariant._strategyBurnStrategyTokens ctx strat loss s = .success () t) :
    Jrnl (stopLossBurnState s strat loss) t := by
  unfold IdleCDOEpochVariant._strategyBurnStrategyTokens at h
  exact hopCall_effect' hne (fun u v hb => (strategy_burnStrategyTokens_success hb).2) h

theorem strategyBurn_withJ (s : ContractState) e c r (a : Address) (amount : Uint256) :
    strategyBurn (withJ s e c r) a amount = withJ (strategyBurn s a amount) e c r := rfl

theorem stopLossBurnState_withJ (s : ContractState) e c r (strat : Address) (loss : Uint256) :
    stopLossBurnState (withJ s e c r) strat loss = withJ (stopLossBurnState s strat loss) e c r := by
  unfold stopLossBurnState
  exact hopEffect_withJ (fun X e c r => strategyBurn_withJ X e c r _ _) s e c r strat

end ParetoCreditVault.Audit.Verity.Source.Steps
