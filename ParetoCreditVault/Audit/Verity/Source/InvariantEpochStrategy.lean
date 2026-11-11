import ParetoCreditVault.Audit.Verity.Source.InvariantEpochInstantFunds

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def strategyEntryState (s : ContractState) (caller : Address) : ContractState :=
  {s.enterHop s.thisAddress (strategyOf s) with sender := caller}

theorem strategy_entry_scope {s : ContractState} (caller : Address) (hw : DeploymentWiring s) :
    (stratFrm s.thisAddress).I (strategyEntryState s caller) := by
  have hi := deployment_cdoFrm hw lifecycleKeep
  exact ⟨fun e => hi.this_ne_strat (Verity.Core.Address.toNat_injective _ _ e).symm,
    hi.wired.1,hi.wired.2⟩

theorem strategy_entry_epoch_words {α : Type} {body : Contract α}
    {s q : ContractState} {v : α} (caller : Address)
    (hf : Hoare (stratFrm s.thisAddress) body) (hw : DeploymentWiring s)
    (h : body (strategyEntryState s caller) = .success v q) (n : Nat) :
    (s.exitHop q s.thisAddress (strategyOf s)).readSlot n = s.readSlot n := by
  have hk := (hf _ _ _ (strategy_entry_scope caller hw) h).1.1
  change KeyAgree (fun c => c ≠ s.thisAddress.toNat) (s.enterHop s.thisAddress (strategyOf s)) q at hk
  exact hopCall_plain (A := fun c => c ≠ s.thisAddress.toNat) (fun e => e rfl) hk (.slot n) trivial

inductive StrategyEpochEntry where
  | send (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
  | instant (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
  | collect (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
  | reserve (amount : Uint256)
  | mint (amount : Uint256)
  | burn (amount : Uint256)
  | deposit (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
  | apr (ctx : Contracts.ExecutableCallContext) (apr duration buffer : Uint256)
  | prepare (ctx : Contracts.ExecutableCallContext) (interest : Uint256)

def StrategyEpochEntry.resultType : StrategyEpochEntry → Type
  | .deposit _ _ => Uint256
  | .prepare _ _ => Uint256 × Uint256
  | _ => Unit

def StrategyEpochEntry.body : (e : StrategyEpochEntry) → Contract e.resultType
  | .send ctx a => IdleCreditVault.sendInterestAndDeposits ctx a
  | .instant ctx a => IdleCreditVault.collectInstantWithdrawFunds ctx a
  | .collect ctx a => IdleCreditVault.collectWithdrawFunds ctx a
  | .reserve a => IdleCreditVault.reserveDefaultRecovery a
  | .mint a => IdleCreditVault.mintStrategyTokens a
  | .burn a => IdleCreditVault.burnStrategyTokens a
  | .deposit ctx a => IdleCreditVault.deposit ctx a
  | .apr ctx a d b => IdleCreditVault.setAprsWithBuffer ctx a d b
  | .prepare ctx a => IdleCreditVault.prepareStopEpochWithApr0 ctx a

theorem strategy_epoch_body_frame (e : StrategyEpochEntry) (x : Address) :
    Hoare (stratFrm x) e.body := by
  cases e
  · exact sendInterestAndDeposits_frame _ _ _
  · exact collectInstantWithdrawFunds_frame _ _ _
  · exact collectWithdrawFunds_frame _ _ _
  · exact reserveDefaultRecovery_frame _ _
  · exact mintStrategyTokens_frame _ _
  · exact burnStrategyTokens_frame _ _
  · exact StepsStrategy.deposit_frame _ _ _
  · exact setAprsWithBuffer_frame _ _ _ _ _
  · exact prepareStopEpochWithApr0_frame _ _ _

theorem strategy_epoch_preserves_RunningEndDate (e : StrategyEpochEntry) (caller : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : e.body (strategyEntryState s caller) = .success v q) :
    RunningEndDate (s.exitHop q s.thisAddress (strategyOf s)) :=
  RunningEndDate.transport hi
    (strategy_entry_epoch_words caller (strategy_epoch_body_frame e _) hw h _)
    (strategy_entry_epoch_words caller (strategy_epoch_body_frame e _) hw h _)

namespace EpochStrategyWitness
open Steps.Witness

def before := EpochEndWitness.before

def entries : List StrategyEpochEntry :=
  [.send ctx 0,.instant ctx 0,.collect ctx 0,.reserve 1,.mint 1,.burn 1,
   .deposit ctx 0,.apr ctx 1 1 0,.prepare ctx 0]

theorem entries_nonvacuous : ∀ e ∈ entries, ∃ (s q : ContractState) (v : e.resultType) (caller : Address),
    DeploymentWiring s ∧ RunningEndDate s ∧
    (stratFrm s.thisAddress).I (strategyEntryState s caller) ∧
    Hoare (stratFrm s.thisAddress) e.body ∧
    e.body (strategyEntryState s caller) = .success v q ∧
    RunningEndDate (s.exitHop q s.thisAddress (strategyOf s)) := by
  have hok : entries.all (fun e => okB (e.body.run (strategyEntryState before cdo))) = true := by decide +kernel
  intro e he
  have heok := List.all_eq_true.mp hok e he
  obtain ⟨v,q,hr⟩ := ok_of_okB heok
  have h := run_success_iff.mp hr
  have hw : DeploymentWiring before := EpochEndWitness.before_wiring
  have hi : RunningEndDate before := RunningEndDate.of_stopped (by decide +kernel)
  exact ⟨before,q,v,cdo,hw,hi,strategy_entry_scope cdo hw,strategy_epoch_body_frame e _,h,
    strategy_epoch_preserves_RunningEndDate e cdo hw hi h⟩

end EpochStrategyWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
