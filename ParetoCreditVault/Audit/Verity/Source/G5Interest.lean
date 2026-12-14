import ParetoCreditVault.Audit.Verity.Source.Interest1Stop
import ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochFreshRunning

/-!
# G-5 / INTEREST-1-EPISODE (under A-INV-FACTS, A-M5-1, A-M3b2, Pending.FeeFloor*)

Named variant of INTEREST-1 over a start → stop episode of generated public
steps, with every start-side premise of the merged composition
(`Interest1Stop.start_trace_correctEpochInterest`: address separation,
`isProgrammableBorrower = 0`, strategy token wiring) DERIVED from `InvFacts`
(field 1 `deployment`), instead of assumed, and with `WriteoffMath` removed
from `InterestStep.writeoff` via `FeeFloorInv` and the explicit per-function
`Pending.FeeFloor*` hypotheses.

Main theorems.
* `interest1_episode_commitment` (A-INV-FACTS + Pending.FeeFloor*): from an
  InvFacts state, a successful generated `startEpoch` followed by any
  `InterestTrace` (ticks, `depositDuringEpoch` with A-M5-1 `DepositMath` bounds,
  `requestWithdraw`, `writeOffDeposit` without `WriteoffMath`,
  `restoreOperations`, and `feeFloorFrame`-preserving entries) reaches a
  stopping commitment equal to `Spec.startEpochExpectedInterest` at the actual
  generated NAV plus the independently specified deltas, clears the adjustment
  (`Spec.CorrectEpochInterest` start clause), and preserves `FeeFloorInv`.
* Stop side: the merged `Interest1Stop` branch theorems (normal cash/minted,
  APR0 cash/minted, registered loss, override interest identity) apply to the
  stopping state unchanged, under their exact premises (A-REFINES-PARETO,
  `StopInv`, A-M3b2 borrower readiness); `interest1_episode_default_reset`
  records epoch-ending borrower default (`Pending.FeeFloorDefault`).

EXCLUSIONS (explicit premises, findings unchanged):
* G28 — generated `requestWithdraw` uses unsigned checked addition for the signed
  `interestForOverUnderPerformance` adjustment (fixed upstream in Verity PR #2469,
  not pinned). Every theorem here observes a `requestWithdraw` step only through
  its SUCCESSFUL generated run (`InterestStep.request`); executions the Solidity
  source accepts but the pinned generated body reverts are not covered until repin.
* CE-INTEREST-2 — `Interest1Stop.interest2_override_refuted`: on a multi-tranche
  vault (`isBBDepositEnabled = 1`) with `_newApr = currentApr`, a cash override
  below `expectedEpochInterest` still credits below the commitment (single-tranche
  fixed-rate or `_newApr ≠ currentApr` now reverts under `4b5b4a5b90`, see
  `Interest1Stop.interest2_single_tranche_reverts`). The override branch is
  therefore stated only as its exact interest identity (`stop_branch_override_cash`),
  never as `CorrectEpochSettlement`; the CE stays
  `Interest1Stop.interest2_override_refuted` (axioms re-checked in AxiomsTrack/G5).
* Combined loss + APR0 principal and loss + override stops are NOT covered by a
  settlement identity here (merged G-2 covers their loss allocation only).

Joint witness `interest1_joint_witness`: the actual fresh generated deployment
`Deployment.Witness.after` (InvFacts proved by `InvFactsDeploy.Witness.after_InvFacts`),
with the owner as caller, runs the complete generated `startEpoch`; the
start commitment theorem is applied with every concrete premise discharged.
-/

namespace ParetoCreditVault.Audit.Verity.Source.G5Interest
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.StepsCdo
open ParetoCreditVault.Audit.Verity.Source.Interest1Stop
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.InvInterface
set_option maxRecDepth 20000

/-- Start-side premises of the merged composition, from InvFacts field 1. -/
structure StartPremises (s : ContractState) : Prop where
  ne_s : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot
  ne_t : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot
  ts : s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot
  pb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0
  wired : StepsStrategy.StratWired s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot)

theorem startPremises_of_facts {s : ContractState} (hi : InvFacts s) : StartPremises s := by
  have hc := hi.deployment.cdo
  have hst := hi.deployment.strategy_token
  have hs : s.readAddrSlot IdleCDOEpochVariant.strategy.slot = strategyOf s := rfl
  have ht : s.readAddrSlot IdleCDOEpochVariant.token.slot = tokenOf s := rfl
  have h212 : strategyOf s = s.readAddrSlot 212 := rfl
  have h207 : tokenOf s = s.readAddrSlot 207 := rfl
  refine ⟨?_, ?_, ?_, hi.deployment.programmable_zero, ?_⟩
  · rw [hs, h212, hc.strat_eq]; exact hc.ne_strat
  · rw [ht, h207, hc.tok_eq]; exact hc.ne_tok
  · rw [ht, hs, h207, h212, hc.tok_eq, hc.strat_eq]; exact hc.strat_ne_tok.symm
  · rw [hs]
    constructor
    · have e : parkedAddr s (strategyOf s) IdleCreditVault.token.slot = tokenOf s := hst
      unfold parkedAddr at e
      rw [e, h207, hc.tok_eq]
      intro heq
      exact hc.ne_tok (Core.Address.ext_iff.mpr heq.symm |> fun h => by
        exact (by simpa using congrArg id h))
    · change (wordToAddress (s.storageWords (.scoped (strategyOf s).toNat (.addr 204)))).toNat ≠ _
      rw [hc.strat_tok, h207, hc.tok_eq]
      intro heq
      exact hc.ne_tok (Core.Address.ext_iff.mpr heq.symm)


/-- Stop-side wiring premises of the merged settlement composition, derived from InvFacts field 1. -/
structure StopPremises (s : ContractState) : Prop where
  stopInv : StopInv (strategyOf s) (tokenOf s) (aaOf s) s
  st_eq : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strategyOf s
  cdo_eq : stratTok s (strategyOf s) IdleCreditVault.idleCDO.slot = s.thisAddress
  ut_ne : strategyOf s ≠ stratTok s (strategyOf s) IdleCreditVault.underlyingToken.slot

theorem stopPremises_of_facts {s : ContractState} (hi : InvFacts s) : StopPremises s := by
  have hc := hi.deployment.cdo
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hc.aa_eq,
      hc.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  refine ⟨hI, hc.stratTok_eq, hc.strat_cdo, ?_⟩
  change strategyOf s ≠ wordToAddress (s.storageWords (.scoped (strategyOf s).toNat (.addr 204)))
  rw [hc.strat_tok]
  exact hc.strat_ne_tok

/-- INTEREST-1-EPISODE (under A-INV-FACTS): start-side
commitment of the merged composition with every start premise derived from
`InvFacts` and no `WriteoffMath` premise on write-off steps. -/
theorem interest1_episode_commitment
    {startCtx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s started stopping : ContractState} {delta : Int}
    (hi : InvFacts s)
    (hrefS : RefinesPareto startCtx s.thisAddress (strategyOf s) (tokenOf s))
    (hstart : IdleCDOEpochVariant.startEpoch startCtx s = .success () started)
    (htrace : InterestTrace strat tok aa bb started stopping delta) :
    ∃ u nav u', Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue startCtx u = .success nav u' ∧
      ((stopping.readSlot Steps.expectedEpochInterestSlot).val : Int) =
        (Spec.startEpochExpectedInterest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
          nav.val (Interest1.strategyApr s).val (s.readSlot Steps.epochDurationSlot).val (Interest1.adjustmentOf s) : Int) + delta ∧
      Interest1.adjustmentOf started = 0 ∧
      FeeFloorInv stopping := by
  have hp := startPremises_of_facts hi
  exact start_trace_correctEpochInterest
    hp.ne_s hp.ne_t hp.ts hp.pb hp.wired hrefS hi.deployment.cdo hstart htrace

/-- INTEREST-1-EPISODE cash settlement (under A-INV-FACTS, A-REFINES-PARETO, A-M3b2):
full start → trace → normal cash `_stopEpoch` settlement
with both start-side and stop-side wiring premises derived from `InvFacts` and
no `WriteoffMath` premise. -/
theorem interest1_episode_cash_settlement
    {startCtx stopCtx : Contracts.ExecutableCallContext}
    {bb : Address} {s started stopping settled : ContractState} {delta : Int} {apr : Uint256}
    (hiStart : InvFacts s) (hiStop : InvFacts stopping)
    (hrefS : RefinesPareto startCtx s.thisAddress (strategyOf s) (tokenOf s))
    (hstart : IdleCDOEpochVariant.startEpoch startCtx s = .success () started)
    (htrace : InterestTrace (strategyOf stopping) (tokenOf stopping) (aaOf stopping) bb started stopping delta)
    (href : RefinesPareto stopCtx stopping.thisAddress (strategyOf stopping) (tokenOf stopping))
    (hP : stopping.storageWords (.contractSlot (strategyOf stopping).toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : stopping.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopNormalCashPullReady stopCtx stopping (strategyOf stopping) (tokenOf stopping))
    (hstop : IdleCDOEpochVariant._stopEpoch stopCtx apr 0 0 stopping = .success () settled) :
    ∃ u nav u', Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue startCtx u = .success nav u' ∧
      Interest1StopSpec.CorrectEpochSettlement
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val (Interest1.strategyApr s).val
        (s.readSlot Steps.epochDurationSlot).val (Interest1.adjustmentOf s)
        (started.readSlot Steps.expectedEpochInterestSlot).val
        (settled.readSlot IdleCDOEpochVariant.lastEpochInterest.slot).val
        (Interest1.adjustmentOf started) delta
        (cashChargedFees (stopPullState (stopNormalCashPrefixState stopping (strategyOf stopping) (tokenOf stopping))
          (strategyOf stopping) (EVM.Uint256.add (stopping.readSlot Steps.expectedEpochInterestSlot)
            (stopping.storageWords (.contractSlot (strategyOf stopping).toNat IdleCreditVault.pendingWithdraws.slot))))
          (strategyOf stopping) (tokenOf stopping) (stopping.readSlot Steps.expectedEpochInterestSlot)
          (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) ∧
      FeeFloorInv settled := by
  have hp := startPremises_of_facts hiStart
  have hq := stopPremises_of_facts hiStop
  exact start_trace_cash_settlement
    hp.ne_s hp.ne_t hp.ts hp.pb hp.wired hrefS hiStart.deployment.cdo hstart htrace
    href hq.stopInv hq.st_eq hq.cdo_eq hq.ut_ne hP hM hReady hstop

/-- INTEREST-1-EPISODE minted settlement (under A-INV-FACTS, A-REFINES-PARETO, A-M3b2):
full start → trace → normal minted `_stopEpoch` settlement
with both start-side and stop-side wiring premises derived from `InvFacts` and
no `WriteoffMath` premise. -/
theorem interest1_episode_minted_settlement
    {startCtx stopCtx : Contracts.ExecutableCallContext}
    {bb : Address} {s started stopping settled : ContractState} {delta : Int} {apr : Uint256}
    (hiStart : InvFacts s) (hiStop : InvFacts stopping)
    (hrefS : RefinesPareto startCtx s.thisAddress (strategyOf s) (tokenOf s))
    (hstart : IdleCDOEpochVariant.startEpoch startCtx s = .success () started)
    (htrace : InterestTrace (strategyOf stopping) (tokenOf stopping) (aaOf stopping) bb started stopping delta)
    (href : RefinesPareto stopCtx stopping.thisAddress (strategyOf stopping) (tokenOf stopping))
    (hP : stopping.storageWords (.contractSlot (strategyOf stopping).toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : stopping.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopNormalMintPullReady stopCtx stopping (strategyOf stopping) (tokenOf stopping))
    (hstop : IdleCDOEpochVariant._stopEpoch stopCtx apr 0 0 stopping = .success () settled) :
    ∃ u nav u', Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue startCtx u = .success nav u' ∧
      Interest1StopSpec.CorrectEpochSettlement
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val (Interest1.strategyApr s).val
        (s.readSlot Steps.epochDurationSlot).val (Interest1.adjustmentOf s)
        (started.readSlot Steps.expectedEpochInterestSlot).val
        (settled.readSlot IdleCDOEpochVariant.lastEpochInterest.slot).val
        (Interest1.adjustmentOf started) delta
        (mintChargedFees (stopPullState (stopNormalCashPrefixState stopping (strategyOf stopping) (tokenOf stopping))
          (strategyOf stopping) (EVM.Uint256.add 0
            (stopping.storageWords (.contractSlot (strategyOf stopping).toNat IdleCreditVault.pendingWithdraws.slot))))
          (strategyOf stopping) (tokenOf stopping) (stopping.readSlot Steps.expectedEpochInterestSlot)
          (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) ∧
      FeeFloorInv settled := by
  have hp := startPremises_of_facts hiStart
  have hq := stopPremises_of_facts hiStop
  exact start_trace_minted_settlement
    hp.ne_s hp.ne_t hp.ts hp.pb hp.wired hrefS hiStart.deployment.cdo hstart htrace
    href hq.stopInv hq.st_eq hq.cdo_eq hq.ut_ne hP hM hReady hstop

/-- Epoch-ending borrower default (`_handleBorrowerDefault`) re-establishes
`FeeFloorInv` at the defaulted state. -/
theorem interest1_episode_default_reset
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {s defaulted : ContractState}
    (h : IdleCDOEpochVariant._handleBorrowerDefault ctx amount s = .success () defaulted) :
    FeeFloorInv defaulted :=
  feeFloorDefault_proved h

theorem after_refines : RefinesPareto Steps.Witness.ctx Deployment.Witness.after.thisAddress
    (strategyOf Deployment.Witness.after) (tokenOf Deployment.Witness.after) := by
  have h1 : Deployment.Witness.after.thisAddress = Steps.Witness.cdo := by decide +kernel
  have h2 : strategyOf Deployment.Witness.after = Steps.Witness.strat := by decide +kernel
  have h3 : tokenOf Deployment.Witness.after = Steps.Witness.tok := by decide +kernel
  rw [h1, h2, h3]
  exact pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok

/-- Joint witness: actual fresh generated deployment (InvFacts proved), actual
generated `startEpoch`; every concrete hypothesis discharged. -/
theorem interest1_joint_witness : ∃ (s started : ContractState),
    InvFacts s ∧
    IdleCDOEpochVariant.startEpoch Steps.Witness.ctx s = .success () started ∧
    ∃ u nav u', Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue Steps.Witness.ctx u = .success nav u' ∧
      ((started.readSlot Steps.expectedEpochInterestSlot).val : Int) =
        (Spec.startEpochExpectedInterest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
          nav.val (Interest1.strategyApr s).val (s.readSlot Steps.epochDurationSlot).val (Interest1.adjustmentOf s) : Int) + 0 ∧
      Interest1.adjustmentOf started = 0 := by
  obtain ⟨u, nav, u', hu, hv, hs, hadj, _⟩ := interest1_episode_commitment
    InvFactsDeploy.Witness.after_InvFacts after_refines EpochFreshRunningWitness.start_success
    (InterestTrace.nil (strat := strategyOf Deployment.Witness.after) (tok := tokenOf Deployment.Witness.after)
      (aa := aaOf Deployment.Witness.after) (bb := Deployment.Witness.after.readAddrSlot IdleCDOEpochVariant.BBTranche.slot) _)
  exact ⟨_, _, InvFactsDeploy.Witness.after_InvFacts, EpochFreshRunningWitness.start_success,
    u, nav, u', hu, hv, hs, hadj⟩

end ParetoCreditVault.Audit.Verity.Source.G5Interest
