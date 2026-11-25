import ParetoCreditVault.Audit.Verity.Source.InvariantEpochLegacyScope
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStrategySupply
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochScalarAuxiliary
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochKeyringAuxiliary
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochKeyringScope
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochCdoScalarVersions

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

/-- Simultaneous supporting clauses for item 3, not an adoption of InvD. -/
structure EpochTraceInv (s : ContractState) : Prop where
  wiring : DeploymentWiring s
  running : RunningEndDate s
  auxiliary : DefaultStopped s

/-- A4 excludes owner/guardian changes; the non-programmable deployment
scope excludes enabling programmable borrowing. Other scalar parameters
remain arbitrary. -/
def EpochScalarEntry.EpisodeScope (e : EpochScalarEntry) : Prop :=
  match e with
  | .guardian _ | .transferOwner _ | .renounce => False
  | .programmable b => b = false
  | _ => True

/-- A4 excludes manager, borrower, owner, and whitelisted-CDO changes. -/
def StrategyScalarEntry.EpisodeScope (e : StrategyScalarEntry) : Prop :=
  match e with
  | .manager _ | .borrower _ | .whitelist _ | .transferOwner _ | .renounce => False
  | _ => True

theorem EpochScalarEntry.episode_wiring (e : EpochScalarEntry) (policy : e.EpisodeScope) : e.WiringScope := by
  cases e <;> simp_all [EpochScalarEntry.EpisodeScope,EpochScalarEntry.WiringScope]

theorem StrategyScalarEntry.episode_cdo (e : StrategyScalarEntry) (root : Address)
    (policy : e.EpisodeScope) : e.CdoScope root := by
  cases e <;> simp_all [StrategyScalarEntry.EpisodeScope,StrategyScalarEntry.CdoScope]

/-- Successful public transaction boundaries in both original and KR2 generated source
planes, under A2 executable-context refinement and A4 episode policy.
No invariant clause is a premise of a step. Owner rescue/upgrade/role
changes have no constructor; repeat initialization is handled separately
by the stored initializer-version exclusion laws. -/
inductive EpochPublicStep : ContractState → ContractState → Prop where
  | scalar {s t} (e : EpochScalarEntry) (v : e.resultType)
      (policy : e.EpisodeScope)
      (success : e.body s = .success v t) : EpochPublicStep s t
  | control {s t} (e : EpochControlEntry)
      (success : e.body s = .success () t) : EpochPublicStep s t
  | start {s t} (ctx : Contracts.ExecutableCallContext)
      (success : IdleCDOEpochVariant.startEpoch ctx s = .success () t) : EpochPublicStep s t
  | stop {s t} (ctx : Contracts.ExecutableCallContext) (apr interest : Uint256)
      (success : IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success () t) : EpochPublicStep s t
  | duration {s t} (ctx : Contracts.ExecutableCallContext) (apr interest duration loss : Uint256)
      (success : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) : EpochPublicStep s t
  | instant {s t} (ctx : Contracts.ExecutableCallContext)
      (success : IdleCDOEpochVariant.getInstantWithdrawFunds ctx s = .success () t) : EpochPublicStep s t
  | finalize {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (source : Address)
      (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (success : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) : EpochPublicStep s t
  | writeOff {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address)
      (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (success : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) : EpochPublicStep s t
  | getFunds {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
      (success : IdleCDOEpochVariant.getFundsFromBorrower ctx amount s = .success () t) : EpochPublicStep s t
  | sendFunds {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
      (success : IdleCDOEpochVariant.sendFundsToBorrower ctx amount s = .success () t) : EpochPublicStep s t
  | accounting {s t} (ctx : Contracts.ExecutableCallContext)
      (success : IdleCDOEpochVariant.updateAccounting ctx s = .success () t) : EpochPublicStep s t
  | claim {s t} (ctx : Contracts.ExecutableCallContext)
      (success : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t) : EpochPublicStep s t
  | instantClaim {s t} (ctx : Contracts.ExecutableCallContext)
      (success : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () t) : EpochPublicStep s t
  | aa {s t} (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
      (amount : Uint256) (v : Uint256)
      (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (success : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : EpochPublicStep s t
  | bb {s t} (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
      (amount : Uint256) (v : Uint256)
      (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (success : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : EpochPublicStep s t
  | during {s t} (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
      (amount : Uint256) (tr : Address) (v : Uint256)
      (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (success : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) : EpochPublicStep s t
  | request {s t} (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
      (amount : Uint256) (tr : Address) (v : Uint256)
      (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (success : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : EpochPublicStep s t
  | legacyAA {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (v : Uint256)
      (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (success : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : EpochPublicStep s t
  | legacyBB {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (v : Uint256)
      (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (success : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : EpochPublicStep s t
  | legacyDuring {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address) (v : Uint256)
      (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (success : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : EpochPublicStep s t
  | legacyRequest {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address) (v : Uint256)
      (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (success : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : EpochPublicStep s t
  | strategyFinancial {s q} (e : StrategyEpochEntry) (caller : Address) (v : e.resultType)
      (success : e.body (strategyEntryState s caller) = .success v q) :
      EpochPublicStep s (s.exitHop q s.thisAddress (strategyOf s))
  | strategyScalar {s q} (e : StrategyScalarEntry) (caller : Address) (v : e.resultType)
      (policy : e.EpisodeScope)
      (success : e.body (strategyEntryState s caller) = .success v q) :
      EpochPublicStep s (s.exitHop q s.thisAddress (strategyOf s))
  | strategyRequest {s q} (e : StrategyRequestEntry) (caller : Address) (v : e.resultType)
      (success : e.body (strategyEntryState s caller) = .success v q) :
      EpochPublicStep s (s.exitHop q s.thisAddress (strategyOf s))
  | strategySupply {s q} (caller : Address) (v : Uint256)
      (success : IdleCreditVault.totalSupply (strategyEntryState s caller) = .success v q) :
      EpochPublicStep s (s.exitHop q s.thisAddress (strategyOf s))
  | tranche {s q} (e : TrancheEpochEntry) (caller tr : Address) (v : e.resultType)
      (target : tr = aaOf s ∨ tr = bbOf s)
      (success : e.body (trancheEntryState s tr caller) = .success v q) :
      EpochPublicStep s (s.exitHop q s.thisAddress tr)

/-- A transaction certificate carries all clauses and both version words
at the same original generated-body boundary. -/
theorem EpochPublicStep.certificate {s t : ContractState} (step : EpochPublicStep s t)
    (hi : EpochTraceInv s) : EpochTraceInv t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s := by
  cases step with
  | scalar e v policy h =>
      have scope := e.episode_wiring policy
      have hs := scalarEpoch_preserves_epoch_scope e scope hi.wiring hi.running h
      exact ⟨⟨hs.1,hs.2.1,scalar_preserves_DefaultStopped e hi.auxiliary h⟩,
        scalarEpoch_preserves_initialized_words e scope hi.wiring h⟩
  | control e h =>
      have hs := epoch_control_preserves_scope e hi.wiring hi.running h
      exact ⟨⟨hs.1,hs.2.1,control_preserves_DefaultStopped e hi.auxiliary h⟩,hs.2.2⟩
  | start ctx h =>
      have hs := lifecycleScope_preserves_wiring_versions (cdo_start_lifecycleScope _ _ _ ctx) hi.wiring h
      exact ⟨⟨hs.1,startEpoch_preserves_RunningEndDate hi.wiring h,
        startEpoch_establishes_DefaultStopped ctx hi.wiring h⟩,hs.2⟩
  | stop ctx apr interest h =>
      have hs := lifecycleScope_preserves_wiring_versions (cdo_stop_lifecycleScope _ _ _ ctx apr interest) hi.wiring h
      exact ⟨⟨hs.1,stopEpoch_preserves_RunningEndDate ctx apr interest (deployment_stopInv hi.wiring) h,
        stopEpoch_establishes_DefaultStopped ctx apr interest hi.wiring h⟩,hs.2⟩
  | duration ctx apr interest duration loss h =>
      have hs := lifecycleScope_preserves_wiring_versions (cdo_duration_lifecycleScope _ _ _ ctx apr interest duration loss) hi.wiring h
      exact ⟨⟨hs.1,stopEpochWithDuration_preserves_RunningEndDate ctx apr interest duration loss (deployment_stopInv hi.wiring) h,
        stopEpochWithDuration_establishes_DefaultStopped ctx apr interest duration loss hi.wiring h⟩,hs.2⟩
  | instant ctx h =>
      have hs := lifecycleScope_preserves_wiring_versions (cdo_instant_lifecycleScope _ _ _ ctx) hi.wiring h
      exact ⟨⟨hs.1,getInstantWithdrawFunds_preserves_RunningEndDate ctx hi.wiring hi.running h,
        getInstantWithdrawFunds_preserves_DefaultStopped ctx hi.wiring hi.auxiliary h⟩,hs.2⟩
  | finalize ctx amount source href h =>
      have hs := finalizeDefault_preserves_epoch_aux hi.wiring hi.auxiliary href h
      exact ⟨⟨hs.1,hs.2.1,hs.2.2.1⟩,hs.2.2.2⟩
  | writeOff ctx amount tr href h =>
      have hs := lifecycleScope_preserves_wiring_versions (cdo_writeOff_lifecycleScope _ _ _ ctx amount tr) hi.wiring h
      exact ⟨⟨hs.1,writeOffDeposit_preserves_RunningEndDate hi.running href hi.wiring.cdo h,
        writeOff_preserves_DefaultStopped ctx amount tr hi.wiring hi.auxiliary href h⟩,hs.2⟩
  | getFunds ctx amount h =>
      have hs := getFundsFromBorrower_preserves_epoch_scope ctx amount hi.wiring hi.running h
      exact ⟨⟨hs.1,hs.2.1,getFunds_preserves_DefaultStopped ctx amount hi.wiring hi.auxiliary h⟩,hs.2.2⟩
  | sendFunds ctx amount h =>
      have hs := sendFundsToBorrower_preserves_epoch_scope ctx amount hi.wiring hi.running h
      exact ⟨⟨hs.1,hs.2.1,sendFunds_preserves_DefaultStopped ctx amount hi.wiring hi.auxiliary h⟩,hs.2.2⟩
  | accounting ctx h =>
      have hs := EpochAccountingScope.part_preserves_epoch_scope ctx .entry hi.wiring hi.running h
      exact ⟨⟨hs.1,hs.2.1,accounting_preserves_DefaultStopped ctx .entry hi.wiring hi.auxiliary h⟩,hs.2.2⟩
  | claim ctx h =>
      have hs := cdo_normal_claim_preserves_epoch_scope ctx hi.wiring hi.running h
      exact ⟨⟨hs.1,hs.2.1,normalClaim_preserves_DefaultStopped ctx hi.wiring hi.auxiliary h⟩,hs.2.2⟩
  | instantClaim ctx h =>
      have hs := cdo_instant_claim_preserves_epoch_scope ctx hi.wiring hi.running h
      exact ⟨⟨hs.1,hs.2.1,instantClaim_preserves_DefaultStopped ctx hi.wiring hi.auxiliary h⟩,hs.2.2⟩
  | aa ctx allowed fails amount v href h =>
      have hs := EpochKeyring.depositAA_preserves_epoch_scope ctx allowed fails amount hi.wiring href hi.running h
      exact ⟨⟨hs.1,hs.2.1,EpochKeyring.depositAA_preserves_DefaultStopped ctx allowed fails amount hi.wiring href hi.auxiliary h⟩,hs.2.2⟩
  | bb ctx allowed fails amount v href h =>
      have hs := EpochKeyring.depositBB_preserves_epoch_scope ctx allowed fails amount hi.wiring href hi.running h
      exact ⟨⟨hs.1,hs.2.1,EpochKeyring.depositBB_preserves_DefaultStopped ctx allowed fails amount hi.wiring href hi.auxiliary h⟩,hs.2.2⟩
  | during ctx allowed fails amount tr v href h =>
      have hs := EpochKeyring.depositDuringEpoch_preserves_epoch_scope ctx allowed fails amount tr hi.wiring href hi.running h
      exact ⟨⟨hs.1,hs.2.1,EpochKeyring.depositDuringEpoch_preserves_DefaultStopped ctx allowed fails amount tr hi.wiring href hi.auxiliary h⟩,hs.2.2⟩
  | request ctx allowed fails amount tr v href h =>
      have hs := EpochKeyring.requestWithdraw_preserves_epoch_scope ctx allowed fails amount tr hi.wiring href hi.running h
      exact ⟨⟨hs.1,hs.2.1,EpochKeyring.requestWithdraw_preserves_DefaultStopped ctx allowed fails amount tr hi.wiring href hi.auxiliary h⟩,hs.2.2⟩
  | legacyAA ctx amount v href h =>
      have hs := LegacyFinancial.depositAA_scope_aux ctx amount hi.wiring href hi.running hi.auxiliary h
      exact ⟨⟨hs.1,hs.2.1,hs.2.2.1⟩,hs.2.2.2⟩
  | legacyBB ctx amount v href h =>
      have hs := LegacyFinancial.depositBB_scope_aux ctx amount hi.wiring href hi.running hi.auxiliary h
      exact ⟨⟨hs.1,hs.2.1,hs.2.2.1⟩,hs.2.2.2⟩
  | legacyDuring ctx amount tr v href h =>
      have hs := LegacyFinancial.depositDuringEpoch_scope_aux ctx amount tr hi.wiring href hi.running hi.auxiliary h
      exact ⟨⟨hs.1,hs.2.1,hs.2.2.1⟩,hs.2.2.2⟩
  | legacyRequest ctx amount tr v href h =>
      have hs := LegacyFinancial.requestWithdraw_scope_aux ctx amount tr hi.wiring href hi.running hi.auxiliary h
      exact ⟨⟨hs.1,hs.2.1,hs.2.2.1⟩,hs.2.2.2⟩
  | strategyFinancial e caller v h =>
      have hw := strategy_exit_preserves_deployment caller (strategy_epoch_body_frame e) (strategy_financial_cdo_frame e s.thisAddress) hi.wiring h
      exact ⟨⟨hw,strategy_epoch_preserves_RunningEndDate e caller hi.wiring hi.running h,
        strategy_financial_preserves_DefaultStopped e caller hi.wiring hi.auxiliary h⟩,strategy_financial_preserves_initialized_words e caller hi.wiring h⟩
  | strategyScalar e caller v policy h =>
      have scope := e.episode_cdo s.thisAddress policy
      have hw := strategy_exit_preserves_deployment caller (strategy_scalar_body_frame e) (strategy_scalar_cdo_frame e s.thisAddress scope) hi.wiring h
      exact ⟨⟨hw,strategy_scalar_preserves_RunningEndDate e caller hi.wiring hi.running h,
        strategy_scalar_preserves_DefaultStopped e caller hi.wiring hi.auxiliary h⟩,strategy_scalar_preserves_initialized_words e caller hi.wiring h⟩
  | strategyRequest e caller v h =>
      have hw := strategy_exit_preserves_deployment caller (strategy_request_body_frame e) (strategy_request_cdo_frame e s.thisAddress) hi.wiring h
      exact ⟨⟨hw,strategy_request_preserves_RunningEndDate e caller hi.wiring hi.running h,
        strategy_request_preserves_DefaultStopped e caller hi.wiring hi.auxiliary h⟩,strategy_request_preserves_initialized_words e caller hi.wiring h⟩
  | strategySupply caller v h =>
      have hs := strategy_totalSupply_preserves_epoch_scope caller hi.wiring hi.running hi.auxiliary h
      exact ⟨⟨hs.1,hs.2.1,hs.2.2.1⟩,hs.2.2.2⟩
  | tranche e caller tr v target h =>
      have hs := tranche_preserves_epoch_scope e caller tr hi.wiring target hi.running h
      exact ⟨⟨hs.1,hs.2,tranche_preserves_DefaultStopped e caller tr hi.wiring hi.auxiliary target h⟩,
        tranche_preserves_initialized_words e caller tr hi.wiring target h⟩

/-- Environment changes between transactions preserve the same root storage
and address. External callers, block numbers, and timestamps are arbitrary. -/
def epochCallState (s : ContractState) (caller : Address) (time block : Uint256) : ContractState :=
  {s with sender := caller, txOrigin := caller, msgValue := 0, blockTimestamp := time, blockNumber := block, returndata := [], calldata := []}

theorem EpochTraceInv.callState {s : ContractState} (hi : EpochTraceInv s)
    (caller : Address) (time block : Uint256) : EpochTraceInv (epochCallState s caller time block) :=
  by
    have hw : DeploymentWiring (epochCallState s caller time block) := by
      rcases hi.wiring with ⟨hc,hst,haa,hbb,hpb,hfresh⟩
      rcases hc with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
      exact ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩,hst,haa,hbb,hpb,hfresh⟩
    exact ⟨hw,hi.running,hi.auxiliary⟩

/-- Root after actual successful fresh generated deployment. This starts a
fresh-deployment theorem, not a theorem about arbitrary live upgrades. -/
theorem epoch_fresh_trace_inv : EpochTraceInv Deployment.Witness.after ∧
    Deployment.Witness.after.readSlot 0 = 1 ∧ strategyInitializedWord Deployment.Witness.after = 1 := by
  exact ⟨⟨Deployment.Witness.after_wiring,RunningEndDate.of_stopped (by decide +kernel),
    DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)⟩,
    EpochInitializationScopeWitness.deployment_versions.1,by decide +kernel⟩

inductive EpochEpisode : ContractState → Prop where
  | fresh : EpochEpisode Deployment.Witness.after
  | context {s} (previous : EpochEpisode s) (caller : Address) (time block : Uint256) :
      EpochEpisode (epochCallState s caller time block)
  | call {s t} (previous : EpochEpisode s) (execution : EpochPublicStep s t) : EpochEpisode t

/-- Simultaneous induction: wiring and the auxiliary are derived at every
step, and both initializer versions are retained from generated deployment. -/
theorem EpochEpisode.invariant {s : ContractState} (trace : EpochEpisode s) :
    EpochTraceInv s ∧ s.readSlot 0 = 1 ∧ strategyInitializedWord s = 1 := by
  induction trace with
  | fresh => exact epoch_fresh_trace_inv
  | context previous caller time block ih =>
      exact ⟨ih.1.callState caller time block,ih.2⟩
  | call previous execution ih =>
      have hs := execution.certificate ih.1
      exact ⟨hs.1,hs.2.1.trans ih.2.1,hs.2.2.trans ih.2.2⟩

/-- The salvaged running/zero-end prestate is excluded on this actual
fresh-deployment, A2/A4-scoped generated-source trace. -/
theorem EpochEpisode.excludes_running_zero_end {s : ContractState} (trace : EpochEpisode s)
    (running : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0) :
    s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 := trace.invariant.1.running running

theorem EpochEpisode.excludes_cdo_reinitialization {s : ContractState} (trace : EpochEpisode s)
    (ctx : Contracts.ExecutableCallContext) (limit : Uint256) (token fund owner unused strategy : Address)
    (split : Uint256) (t : ContractState) :
    IdleCDOEpochVariant.«initialize» ctx limit token fund owner unused strategy split s ≠ .success () t :=
  cdo_initialized_excludes_initialize ctx limit token fund owner unused strategy split
    (by rw [trace.invariant.2.1]; decide)

theorem EpochEpisode.excludes_strategy_reinitialization {s : ContractState} (trace : EpochEpisode s)
    (caller : Address) (ctx : Contracts.ExecutableCallContext) (token owner manager borrower : Address)
    (name : String) (apr : Uint256) (t : ContractState) :
    IdleCreditVault.«initialize» ctx token owner manager borrower name apr (strategyEntryState s caller) ≠ .success () t := by
  apply strategy_initialized_excludes_initialize ctx token owner manager borrower name apr
  change strategyInitializedWord s ≠ 0
  rw [trace.invariant.2.2]
  decide

theorem epoch_context_nonvacuous : ∃ s t,
    EpochEpisode s ∧ EpochTraceInv s ∧
    t = epochCallState s Initialization.Witness.owner 1000001 1 ∧
    EpochEpisode t ∧ EpochTraceInv t ∧ t.readSlot 0 = 1 ∧ strategyInitializedWord t = 1 := by
  let s := Deployment.Witness.after
  let t := epochCallState s Initialization.Witness.owner 1000001 1
  have trace : EpochEpisode t := .context .fresh _ _ _
  exact ⟨s,t,.fresh,epoch_fresh_trace_inv.1,rfl,trace,trace.invariant⟩

namespace EpochTraceWitness
open Initialization.Witness

theorem step_and_induction_nonvacuous : ∃ s t,
    Deployment.Witness.program Deployment.Witness.fresh = .success () Deployment.Witness.driverAfter ∧
    EpochEpisode s ∧ EpochTraceInv s ∧ EpochPublicStep s t ∧
    IdleCDOEpochVariant.pause s = .success () t ∧ EpochEpisode t ∧
    EpochTraceInv t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s ∧
    t.readSlot 0 = 1 ∧ strategyInitializedWord t = 1 := by
  let s := Deployment.Witness.after
  let t := ControlWitness.paused
  have hi := epoch_fresh_trace_inv.1
  have step : EpochPublicStep s t := .control .pause ControlWitness.pause_success
  have trace : EpochEpisode t := .call .fresh step
  have hs := step.certificate hi
  have ht := trace.invariant
  exact ⟨s,t,EpochInitializationScopeWitness.deployment_initialize_exclusions.1,
    .fresh,hi,step,ControlWitness.pause_success,trace,hs.1,hs.2.1,hs.2.2,ht.2⟩

end EpochTraceWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
