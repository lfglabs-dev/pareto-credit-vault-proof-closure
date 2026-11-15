import ParetoCreditVault.Audit.Verity.Source.InvariantEpochEnd

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsCdo Interest1Stop
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The ordinary complete cash-stop summary clears running after deposit. -/
theorem stopCashFlags_stopped (s : ContractState) :
    (stopCashFlagsState s).readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 := by
  unfold stopCashFlagsState
  dsimp only
  split <;> simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
    IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.expectedEpochInterest,
    IdleCDOEpochVariant.pendingWithdrawFees,IdleCDOEpochVariant.allowInstantWithdraw,
    IdleCDOEpochVariant.allowBBWithdrawRequest,IdleCDOEpochVariant.allowAAWithdrawRequest,
    IdleCDOEpochVariant._paused]

/-- A scoped, successful full public normal-cash stop establishes the new
clause. Borrower readiness selects this branch; default/close/loss are separate. -/
theorem normal_cash_stop_RunningEndDate {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopNormalCashPullReady ctx s strat tok)
    (h : IdleCDOEpochVariant.stopEpoch ctx apr 0 s = .success () t) :
    RunningEndDate t := by
  have hj := stopEpoch_normal_cash_success href hI hST hC hUT hP hM hReady
    (by simpa only [IdleCDOEpochVariant.stopEpoch] using h)
  apply RunningEndDate.of_stopped
  rw [stopJrnl_readSlot hj]
  unfold stopNormalCashState stopPulledCashState stopCashTailState stopCashFinishState
  exact stopCashFlags_stopped _

namespace EpochStopWitness
open Steps.Witness
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- All normal-cash stop hypotheses are checked simultaneously on an actual
start/deposit/stop episode. The stopped conclusion is not an assumed premise. -/
theorem normal_cash_nonvacuous : ∃ s t,
    RefinesPareto ctx s.thisAddress strat tok ∧ StopInv strat tok aa s ∧
    s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat ∧
    stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress ∧
    strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot ∧
    s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 ∧
    StopNormalCashPullReady ctx s strat tok ∧
    IdleCDOEpochVariant.stopEpoch ctx 0 0 s = .success () t ∧
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 ∧
    RunningEndDate s ∧ RunningEndDate t := by
  have href : RefinesPareto ctx Episode.stopping.thisAddress strat tok := by
    rw [Episode.stopping_this]; exact pareto_refines cdo strat tok
  have hst : Episode.stopping.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by decide +kernel
  have hc : stratTok Episode.stopping strat IdleCreditVault.idleCDO.slot = Episode.stopping.thisAddress := by decide +kernel
  have hut : strat ≠ stratTok Episode.stopping strat IdleCreditVault.underlyingToken.slot := by decide +kernel
  have hp : Episode.stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 := by decide +kernel
  have hm : Episode.stopping.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 := by decide +kernel
  have hi : RunningEndDate Episode.stopping := by intro _; decide +kernel
  exact ⟨Episode.stopping,Episode.settled,href,Episode.stop_inv,hst,hc,hut,hp,hm,
    Episode.pull_ready,Episode.public_stop_success,by decide +kernel,hi,
    normal_cash_stop_RunningEndDate href Episode.stop_inv hst hc hut hp hm
      Episode.pull_ready Episode.public_stop_success⟩
end EpochStopWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The generated default handler itself always clears running before return,
including either prior pause branch and the programmable callback branch. -/
theorem handleBorrowerDefault_stopped {ctx : Contracts.ExecutableCallContext}
    {funds : Uint256} {s t : ContractState}
    (h : IdleCDOEpochVariant._handleBorrowerDefault ctx funds s = .success () t) :
    t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 := by
  simp only [IdleCDOEpochVariant._handleBorrowerDefault] at h
  vrun
  all_goals simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
    withEvent,withCallsRd,mapState]
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsCdo Deployment
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Finalization protects running. Under the source default-phase guard the
prestate is already stopped, so resetting the end date preserves the clause.
The nonzero default flag is an explicit precondition, not a postcondition. -/
theorem finalizeDefault_RunningEndDate {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address} {v : Unit}
    (hi : DeploymentWiring s) (hp : DefaultPhase s)
    (hd : s.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success v t) :
    RunningEndDate t := by
  have hf := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s v t (deployment_cdoFrm hi FinalizeCdoKeep) h).1
  apply RunningEndDate.of_stopped
  rw [hf.keep_eq _ (Or.inl (by unfold FinalizeCdoKeep; decide +kernel))]
  exact hp.defaulted_stopped hd

namespace EpochStopWitness
open Steps.Witness
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- A default-handler call witnesses the full success-only stopped law. -/
theorem handler_nonvacuous : ∃ s t,
    IdleCDOEpochVariant._handleBorrowerDefault ctx 10 s = .success () t ∧
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 ∧
    t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 := by
  have hok : okB ((IdleCDOEpochVariant._handleBorrowerDefault ctx 10).run EpochEndWitness.started) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  cases v
  have hr := run_success_iff.mp h
  refine ⟨EpochEndWitness.started,t,hr,by decide +kernel,?_,handleBorrowerDefault_stopped hr⟩
  have ht : t = resultState (IdleCDOEpochVariant._handleBorrowerDefault ctx 10) EpochEndWitness.started := by
    simp [resultState,hr]
  rw [ht]
  decide +kernel

/-- A stopped unfinalized default state, with actual recovery cash available. -/
def finalizing : ContractState :=
  FinalizationNonvacuity.before.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0

def finalized : ContractState := resultState (IdleCDOEpochVariant.finalizeDefault ctx 1000000 user) finalizing

theorem finalizing_wiring : DeploymentWiring finalizing := by
  apply deployment_of_keep FinalizationNonvacuity.before_deployState.deployment (AddrKeep.writeSlot _ _ _)
  simp [finalizing,ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
    IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.isProgrammableBorrower]

theorem finalizing_DefaultPhase : DefaultPhase finalizing := by
  have hf : ¬ recoveryFinalized finalizing := by unfold recoveryFinalized; decide +kernel
  exact ⟨fun h => False.elim (hf h),fun h => False.elim (hf h),
    fun _ => by decide +kernel,fun _ _ => by decide +kernel⟩

theorem finalize_success : IdleCDOEpochVariant.finalizeDefault ctx 1000000 user finalizing = .success () finalized := by
  have hok : okB ((IdleCDOEpochVariant.finalizeDefault ctx 1000000 user).run finalizing) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  cases v
  have hr := run_success_iff.mp h
  have ht : finalized = t := by simp [finalized,resultState,hr]
  simpa only [ht] using hr

theorem finalized_DefaultPhase : DefaultPhase finalized := by
  have hf : recoveryFinalized finalized := by unfold recoveryFinalized; decide +kernel
  exact ⟨fun _ => by decide +kernel,fun _ => by decide +kernel,
    fun _ => by decide +kernel,fun _ hn => False.elim (hn hf)⟩

/-- Every finalization-clause hypothesis has one simultaneous kernel witness,
with defaulted=1 both before and after, and the two recovery phases inhabited. -/
theorem finalize_nonvacuous : ∃ s t,
    DeploymentWiring s ∧ DefaultPhase s ∧
    s.readSlot IdleCDOEpochVariant.defaulted.slot = 1 ∧ ¬ recoveryFinalized s ∧
    IdleCDOEpochVariant.finalizeDefault ctx 1000000 user s = .success () t ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = 1 ∧ recoveryFinalized t ∧
    DefaultPhase t ∧ RunningEndDate t := by
  exact ⟨finalizing,finalized,finalizing_wiring,finalizing_DefaultPhase,by decide +kernel,
    by unfold recoveryFinalized; decide +kernel,finalize_success,by decide +kernel,
    by unfold recoveryFinalized; decide +kernel,finalized_DefaultPhase,
    finalizeDefault_RunningEndDate finalizing_wiring finalizing_DefaultPhase
      (by decide +kernel) finalize_success⟩
end EpochStopWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsCdo StepsStrategy Interest1Start
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The generated write-off protects both epoch-boundary words. -/
theorem writeOffDeposit_epochWord_frame {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState}
    (n : Nat) (hn : n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) :
    t.readSlot n = s.readSlot n := by
  unfold IdleCDOEpochVariant.writeOffDeposit at h
  peel b s1 hb
  have hj1 := (borrower_value hw.ne_strat hw.strat_eq hb).2
  have hk1 := (AddrKeep.refl s).of_jrnl hj1
  have hw1 := hw.of_keep hk1
  peel snd s2 hsnd
  obtain ⟨rfl, es⟩ := msgSender_inv hsnd; subst s2
  peel running s3 hr
  obtain ⟨rfl, er⟩ := getStorage_inv hr; subst s3
  peel a s4 ha
  obtain ⟨-, ea⟩ := checkNotAllowed_success ha; subst s4
  peel a s5 htrCall
  obtain ⟨htrAllowed, etr⟩ := checkTranche_success htrCall; subst s5
  have hneTr1 : s1.thisAddress ≠ tr := by
    rcases htrAllowed with htr | htr
    · rw [htr, hw1.aa_eq]; exact hw1.ne_aa
    · rw [htr, hw1.bb_eq]; exact hw1.ne_bb
  peel a S hskim
  have hjS := skim_success (href_of_keep href hk1) hw1 hskim
  have hskimobs : Jrnl (skimState s tok) S := by
    obtain ⟨e, c, r, he⟩ := hj1.exists'
    rw [he, skimState_withJ] at hjS
    exact hjS.of_withJ
  have hkS : AddrKeep s1 S := (keep_underlyingsTo s1 _ _ (by
    change s1.thisAddress.toNat ≠ (s1.readAddrSlot 207).toNat
    rw [hw1.tok_eq]; exact natne hw1.ne_tok)).of_jrnl hjS
  have hwS := hw1.of_keep hkS
  peel acc U hacc
  obtain ⟨-, -, hjU⟩ := epochUpdateAccounting_success
    (href_of_keep href (hk1.trans hkS)) hwS.ne_strat hwS.ne_tok
    hwS.strat_ne_tok hwS.stratTok_eq hwS.tok_eq hacc
  have hobs : Jrnl (epochPrelude s strat tok) U := by
    obtain ⟨e, c, r, he⟩ := hskimobs.exists'
    rw [he, updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hjU
    exact hjU.of_withJ
  have hkU : AddrKeep S U := (keep_updateAccounting sdEpoch keep_sdEpoch S strat tok).of_jrnl hjU
  have hwU := hwS.of_keep hkU
  peel und u hconv
  have hjconv := frame_jrnl (trancheToUnderlyings_value hconv).2
  have hku := (AddrKeep.refl U).of_jrnl hjconv
  have hwu := hwU.of_keep hku
  have huslots : u.readSlot n = s.readSlot n := by
    rw [stopJrnl_readSlot hjconv, stopJrnl_readSlot hobs, readSlot_eq_sw]
    exact prelude_frame hw (.slot n) (by simp [OwnAlias]) trivial
      (by rcases hn with rfl | rfl <;> simp [AccW, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate] <;> decide)
      (by simp [SkimW])
  have hneTru : u.thisAddress ≠ tr := by
    rw [hku.this_eq, hkU.this_eq, hkS.this_eq]; exact hneTr1
  peel expected s6 hexpected
  obtain ⟨ee, es6⟩ := getStorage_inv hexpected
  subst s6; subst expected
  peel floor s7 hfloor
  obtain ⟨ef, es7⟩ := getStorage_inv hfloor
  subst s7; subst floor
  dsimp only at h
  split at h
  on_goal 1 =>
    rename_i hz
    peelu
  on_goal 2 =>
    rename_i hcond
    peel active z1 hactive
    obtain ⟨-, ez1⟩ := subU_success.mp hactive; subst z1
    peel prod z2 hprod
    obtain ⟨-, ez2⟩ := mulU_success.mp hprod; subst z2
    peel navA z3 hnavA
    obtain ⟨-, ez3⟩ := getStorage_inv hnavA; subst z3
    peel navB z4 hnavB
    obtain ⟨-, ez4⟩ := getStorage_inv hnavB; subst z4
    peel sum z5 hsum
    obtain ⟨-, ez5⟩ := addU_success.mp hsum; subst z5
    peel fees z6 hfees
    obtain ⟨-, ez6⟩ := getStorage_inv hfees; subst z6
    peel total z7 htotal
    obtain ⟨-, ez7⟩ := addU_success.mp htotal; subst z7
    peel opening z8 hopening
    obtain ⟨-, ez8⟩ := getStorage_inv hopening; subst z8
    peel base z9 hbase
    obtain ⟨-, ez9⟩ := subU_success.mp hbase; subst z9
    peel off z10 hi
    obtain ⟨-, ez10⟩ := divU_success.mp hi; subst z10
    peelu
  all_goals
    peel a w hops
    have hjw := withdrawOps_success hneTru hops
    have hwslot : w.readSlot n = u.readSlot n := by
      rw [stopJrnl_readSlot hjw]
      apply withdrawOps_frame
      · simp [OwnAlias]
      · trivial
      · rcases hn with rfl | rfl <;>
          simp [lastNAVAASlot,lastNAVBBSlot,trancheAPRSplitRatioSlot,
            IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate] <;> decide +kernel
    have hwnestrat : w.thisAddress ≠ strat := by
      rw [((AddrKeep.refl (withdrawOpsState u tr amount und)).of_jrnl hjw).this_eq]
      simp only [withdrawOpsState, burnSharesState, updateSplitState]
      split <;> split <;> exact hwu.ne_strat
    peel st w1 hst
    obtain ⟨est, ew1⟩ := getStorageAddr_inv hst; subst w1
    have hstval : st = strat := by
      rw [est]
      have ha := withdrawOps_frame u tr amount und (.addr IdleCDOEpochVariant.strategy.slot)
        (by simp [OwnAlias]) trivial (by simp)
      change wordToAddress _ = strat
      rw [((AddrKeep.refl (withdrawOpsState u tr amount und)).of_jrnl hjw).keys (.addr _) trivial, ha]
      exact hwu.strat_eq
    rw [hstval] at h
    peel a z hburn
    cases a
    have hjz := stopLossBurn_success hwnestrat hburn
    have hzslot : z.readSlot n = w.readSlot n := by
      rw [stopJrnl_readSlot hjz]
      unfold stopLossBurnState
      apply hopEffect_readSlot (natne hwnestrat)
      exact ClaimCore.ownWorld_trans (ownWorld_mapState _ _ _ _) (ownWorld_writeSlot _ _ _)
    split at h
    · obtain rfl := setStorage_inv h
      rw [ContractState.readSlot_writeSlot_other _ (by
        rcases hn with rfl | rfl <;> decide +kernel), hzslot, hwslot, huslots]
    · peel rem z1 hrem
      obtain ⟨-, ez1⟩ := subU_success.mp hrem; subst z1
      split at h
      · obtain rfl := setStorage_inv h
        rw [ContractState.readSlot_writeSlot_other _ (by
          rcases hn with rfl | rfl <;> decide +kernel), hzslot, hwslot, huslots]
      · peel next z2 hnext
        obtain ⟨-, ez2⟩ := subU_success.mp hnext; subst z2
        obtain rfl := setStorage_inv h
        rw [ContractState.readSlot_writeSlot_other _ (by
          rcases hn with rfl | rfl <;> decide +kernel), hzslot, hwslot, huslots]

/-- Full public write-off preserves the clause without default assumptions. -/
theorem writeOffDeposit_preserves_RunningEndDate {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState}
    (hi : RunningEndDate s) (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) : RunningEndDate t :=
  hi.transport (writeOffDeposit_epochWord_frame _ (Or.inl rfl) href hw h)
    (writeOffDeposit_epochWord_frame _ (Or.inr rfl) href hw h)
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.EpochStopWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsCdo Interest1Stop Deployment
open Steps.Witness
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def writingOff : ContractState :=
  let s := Links.writeScopedAddr DepositNonvacuity.before strat IdleCreditVault.borrower.slot user
  ((s.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 1).writeSlot
    IdleCDOEpochVariant.epochEndDate.slot 1).writeSlot IdleCDOEpochVariant.epochDuration.slot 1
def writtenOff : ContractState := resultState (IdleCDOEpochVariant.writeOffDeposit ctx 1 aa) writingOff

theorem writeoff_success : IdleCDOEpochVariant.writeOffDeposit ctx 1 aa writingOff = .success () writtenOff := by
  have hok : okB ((IdleCDOEpochVariant.writeOffDeposit ctx 1 aa).run writingOff) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  cases v
  have hr := run_success_iff.mp h
  have ht : writtenOff = t := by simp [writtenOff,resultState,hr]
  simpa only [ht] using hr

/-- Every write-off preservation/frame hypothesis has a simultaneous actual
nonzero generated-entry witness, in the running phase. -/
theorem writeoff_nonvacuous : ∃ s t,
    RunningEndDate s ∧ RefinesPareto ctx s.thisAddress strat tok ∧
    CdoWired strat tok aa bb s ∧
    IdleCDOEpochVariant.writeOffDeposit ctx 1 aa s = .success () t ∧
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 ∧
    t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ∧
    t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot ∧
    RunningEndDate t := by
  have hi : RunningEndDate writingOff := by intro _; decide +kernel
  have hc : writingOff.thisAddress = cdo := by decide +kernel
  have href : RefinesPareto ctx writingOff.thisAddress strat tok := by
    rw [hc]; exact pareto_refines cdo strat tok
  have hw : CdoWired strat tok aa bb writingOff := by constructor <;> decide +kernel
  exact ⟨writingOff,writtenOff,hi,href,hw,writeoff_success,by decide +kernel,
    writeOffDeposit_epochWord_frame _ (Or.inl rfl) href hw writeoff_success,
    writeOffDeposit_epochWord_frame _ (Or.inr rfl) href hw writeoff_success,
    writeOffDeposit_preserves_RunningEndDate hi href hw writeoff_success⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.EpochStopWitness

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsCdo
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The faithful full CDO finalization summary derives its source default
precondition from the actual strategy guard, rather than assuming it. -/
theorem finalizeDefault_requires_default {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address} {v : Unit}
    (hi : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success v t) :
    s.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 := by
  obtain ⟨a,d,z,bb,hA,hD,hR,hB,hT⟩ := finalizeDefault_success href
    (deployment_cdoFrm hi (fun _ => True)) hi.cdo h
  have ha : a.thisAddress = s.thisAddress := ((AddrKeep.refl s).of_jrnl hA).this_eq
  have hd : d.thisAddress = a.thisAddress := by rw [hD]; exact skimState_this _ _
  have hk : d.storageWords (.scoped (strategyOf s).toNat (.addr 205)) =
      a.storageWords (.scoped (strategyOf s).toNat (.addr 205)) := by
    rw [hD.sw]
    unfold skimState
    apply underlyingsTo_frame
    · simpa only [OwnAlias,ha] using natne hi.cdo.ne_strat.symm
    · simp [WfKey,StorageKey.isPlainNonSlot]
    · simp
  have hc : stratTok d (strategyOf s) 205 = d.thisAddress := by
    unfold stratTok
    rw [hk,hA.sw,hd,ha]
    exact hi.cdo.strat_cdo
  have he : (d.enterHop d.thisAddress (strategyOf s)).readAddrSlot 205 = d.thisAddress := by
    unfold ContractState.readAddrSlot ContractState.storageAddr
    rw [ClaimCore.enterHop_plainNonSlot d d.thisAddress (strategyOf s) (.addr 205) rfl]
    exact hc
  have hg := hR.2.2.1
  change (d.enterHop d.thisAddress (strategyOf s)).storageWords
    (.contractSlot ((d.enterHop d.thisAddress (strategyOf s)).readAddrSlot 205).toNat
      IdleCDOEpochVariant.defaulted.slot) ≠ 0 at hg
  rw [he,enterHop_callerSlot] at hg
  have hs : d.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
    rw [stopJrnl_readSlot hD]
    change (skimState a (tokenOf s)).storageWords (.slot IdleCDOEpochVariant.defaulted.slot) =
      s.storageWords (.slot IdleCDOEpochVariant.defaulted.slot)
    unfold skimState
    rw [underlyingsTo_slot,hA.sw]
  change d.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 at hg
  simpa only [hs] using hg

/-- Full generated finalization preserves the epoch-boundary clause from
DefaultPhase, deriving the default guard with faithful linked execution. -/
theorem finalizeDefault_preserves_RunningEndDate {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address} {v : Unit}
    (hi : DeploymentWiring s) (hp : DefaultPhase s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success v t) :
    RunningEndDate t :=
  finalizeDefault_RunningEndDate hi hp (finalizeDefault_requires_default hi href h) h

namespace EpochStopWitness
open Steps.Witness
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- Every guard-derived finalization preservation hypothesis is checked on
the same actual nonzero recovery transition. -/
theorem finalize_guard_nonvacuous : ∃ s t,
    DeploymentWiring s ∧ DefaultPhase s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    IdleCDOEpochVariant.finalizeDefault ctx 1000000 user s = .success () t ∧
    s.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 ∧ RunningEndDate t := by
  have hc : finalizing.thisAddress = cdo := by decide +kernel
  have hs : strategyOf finalizing = strat := by decide +kernel
  have ht : tokenOf finalizing = tok := by decide +kernel
  have href : RefinesPareto ctx finalizing.thisAddress (strategyOf finalizing) (tokenOf finalizing) := by
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  exact ⟨finalizing,finalized,finalizing_wiring,finalizing_DefaultPhase,href,finalize_success,
    finalizeDefault_requires_default finalizing_wiring href finalize_success,
    finalizeDefault_preserves_RunningEndDate finalizing_wiring finalizing_DefaultPhase href finalize_success⟩
end EpochStopWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsCdo
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The nonprogrammable source handler preserves the already-written end date.
This is the common default arm used by start's catch and stop's catch. -/
theorem handleBorrowerDefault_endDate_frame {ctx : Contracts.ExecutableCallContext}
    {funds : Uint256} {s t : ContractState}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (h : IdleCDOEpochVariant._handleBorrowerDefault ctx funds s = .success () t) :
    t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot := by
  simp only [IdleCDOEpochVariant._handleBorrowerDefault] at h
  peel u q1 h1
  have hq1 := setStorage_inv h1
  subst q1
  peel pb q2 h2
  obtain ⟨rfl,rfl⟩ := getStorage_inv h2
  have hp : (s.writeSlot IdleCDOEpochVariant.defaulted.slot 1).readSlot
      IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by
    rw [ContractState.readSlot_writeSlot_other _ (by decide +kernel)]
    exact hpb
  rw [hp] at h
  simp only [bne_self_eq_false,Bool.false_eq_true,if_false,pure_bind_c,
    IdleCDOEpochVariant.paused,IdleCDOEpochVariant._pause,IdleCDOEpochVariant._msgSender] at h
  vrun
  all_goals try have hwPause := (Interest1Start.pause_inv hs).1
  all_goals simp_all [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
    withEvent,withCallsRd,mapState,IdleCDOEpochVariant.epochEndDate,
    IdleCDOEpochVariant.defaulted,IdleCDOEpochVariant.isEpochRunning,
    IdleCDOEpochVariant.allowAAWithdrawRequest,IdleCDOEpochVariant.allowBBWithdrawRequest,
    IdleCDOEpochVariant._paused]

namespace EpochStopWitness
open Steps.Witness Deployment
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- Every handler end-date frame premise is inhabited by an actual nonzero
call after a successful generated start. -/
theorem handler_endDate_nonvacuous : ∃ s t,
    s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 ∧
    s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 ∧
    IdleCDOEpochVariant._handleBorrowerDefault ctx 10 s = .success () t ∧
    t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot ∧
    RunningEndDate t := by
  have hok : okB ((IdleCDOEpochVariant._handleBorrowerDefault ctx 10).run EpochEndWitness.started) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  cases v
  have hr := run_success_iff.mp h
  have hp : EpochEndWitness.started.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel
  exact ⟨EpochEndWitness.started,t,hp,by decide +kernel,hr,
    handleBorrowerDefault_endDate_frame hp hr,RunningEndDate.of_stopped (handleBorrowerDefault_stopped hr)⟩
end EpochStopWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsCdo
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- In the scoped default handler only five root words can change. -/
theorem handleBorrowerDefault_world_frame {ctx : Contracts.ExecutableCallContext}
    {funds : Uint256} {s t : ContractState}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (h : IdleCDOEpochVariant._handleBorrowerDefault ctx funds s = .success () t)
    (k : StorageKey)
    (hk : k ≠ .slot IdleCDOEpochVariant.defaulted.slot ∧ k ≠ .slot IdleCDOEpochVariant._paused.slot ∧
      k ≠ .slot IdleCDOEpochVariant.isEpochRunning.slot ∧
      k ≠ .slot IdleCDOEpochVariant.allowAAWithdrawRequest.slot ∧
      k ≠ .slot IdleCDOEpochVariant.allowBBWithdrawRequest.slot) :
    t.storageWords k = s.storageWords k := by
  simp only [IdleCDOEpochVariant._handleBorrowerDefault] at h
  peel u q1 h1
  have hq1 := setStorage_inv h1
  subst q1
  peel pb q2 h2
  obtain ⟨rfl,rfl⟩ := getStorage_inv h2
  have hp : (s.writeSlot IdleCDOEpochVariant.defaulted.slot 1).readSlot
      IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by
    rw [ContractState.readSlot_writeSlot_other _ (by decide +kernel)]
    exact hpb
  rw [hp] at h
  simp only [bne_self_eq_false,Bool.false_eq_true,if_false,pure_bind_c,
    IdleCDOEpochVariant.paused,IdleCDOEpochVariant._pause,IdleCDOEpochVariant._msgSender] at h
  vrun
  all_goals try have hwPause := (Interest1Start.pause_inv hs).1
  all_goals simp_all [ContractState.writeSlot,withEvent,withCallsRd,mapState,
    hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1,hk.2.2.2.2]

/-- The generated scoped handler records the true default flag. -/
theorem handleBorrowerDefault_defaulted {ctx : Contracts.ExecutableCallContext}
    {funds : Uint256} {s t : ContractState}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (h : IdleCDOEpochVariant._handleBorrowerDefault ctx funds s = .success () t) :
    t.readSlot IdleCDOEpochVariant.defaulted.slot = 1 := by
  simp only [IdleCDOEpochVariant._handleBorrowerDefault] at h
  peel u q1 h1
  have hq1 := setStorage_inv h1
  subst q1
  peel pb q2 h2
  obtain ⟨rfl,rfl⟩ := getStorage_inv h2
  have hp : (s.writeSlot IdleCDOEpochVariant.defaulted.slot 1).readSlot
      IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by
    rw [ContractState.readSlot_writeSlot_other _ (by decide +kernel)]
    exact hpb
  rw [hp] at h
  simp only [bne_self_eq_false,Bool.false_eq_true,if_false,pure_bind_c,
    IdleCDOEpochVariant.paused,IdleCDOEpochVariant._pause,IdleCDOEpochVariant._msgSender] at h
  vrun
  all_goals try have hwPause := (Interest1Start.pause_inv hs).1
  all_goals simp_all [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
    withEvent,withCallsRd,mapState,IdleCDOEpochVariant.defaulted,
    IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.allowAAWithdrawRequest,
    IdleCDOEpochVariant.allowBBWithdrawRequest,IdleCDOEpochVariant._paused]

/-- DefaultPhase is preserved by the actual default arm once start/stop has
established a nonzero end date. No desired post-invariant is a premise. -/
theorem handleBorrowerDefault_preserves_DefaultPhase {ctx : Contracts.ExecutableCallContext}
    {funds : Uint256} {s t : ContractState} (hi : DefaultPhase s)
    (he : s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (h : IdleCDOEpochVariant._handleBorrowerDefault ctx funds s = .success () t) :
    DefaultPhase t := by
  have hw := handleBorrowerDefault_world_frame hpb h
  have hs : strategyOf t = strategyOf s := by
    change wordToAddress _ = wordToAddress _
    rw [hw (.addr IdleCDOEpochVariant.strategy.slot) (by simp)]
  have hf : recoveryFinalized t ↔ recoveryFinalized s := by
    simp only [recoveryFinalized,hs,hw (.contractSlot (strategyOf s).toNat 225) (by simp)]
  have hd : t.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 := by
    rw [handleBorrowerDefault_defaulted hpb h]; decide +kernel
  constructor
  · intro hn
    rw [hs,hw (.contractSlot (strategyOf s).toNat 224) (by simp),
      hw (.contractSlot (strategyOf s).toNat 216) (by simp)]
    exact hi.finalized_epoch (hf.mp hn)
  · intro _; exact hd
  · intro _; exact handleBorrowerDefault_stopped h
  · intro _ _; rw [handleBorrowerDefault_endDate_frame hpb h]; exact he
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.EpochStopWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsCdo Deployment
open Steps.Witness
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- Every phase/default-word/world-frame hypothesis is inhabited on the same
actual default-handler call after start, with a protected strategy key. -/
theorem handler_phase_nonvacuous : ∃ s t k,
    DefaultPhase s ∧ s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 ∧
    s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 ∧
    IdleCDOEpochVariant._handleBorrowerDefault ctx 10 s = .success () t ∧
    (k ≠ .slot IdleCDOEpochVariant.defaulted.slot ∧ k ≠ .slot IdleCDOEpochVariant._paused.slot ∧
      k ≠ .slot IdleCDOEpochVariant.isEpochRunning.slot ∧
      k ≠ .slot IdleCDOEpochVariant.allowAAWithdrawRequest.slot ∧
      k ≠ .slot IdleCDOEpochVariant.allowBBWithdrawRequest.slot) ∧
    t.storageWords k = s.storageWords k ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = 1 ∧ DefaultPhase t := by
  have hf : ¬ recoveryFinalized EpochEndWitness.started := by unfold recoveryFinalized; decide +kernel
  have hd : EpochEndWitness.started.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
  have hi : DefaultPhase EpochEndWitness.started :=
    ⟨fun h => False.elim (hf h),fun h => False.elim (hf h),
      fun h => False.elim (h hd),fun h _ => False.elim (h hd)⟩
  have he : EpochEndWitness.started.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 := by decide +kernel
  have hp : EpochEndWitness.started.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel
  have hok : okB ((IdleCDOEpochVariant._handleBorrowerDefault ctx 10).run EpochEndWitness.started) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  cases v
  have hr := run_success_iff.mp h
  exact ⟨EpochEndWitness.started,t,.contractSlot strat.toNat 225,hi,he,hp,hr,by simp,
    handleBorrowerDefault_world_frame hp hr _ (by simp),handleBorrowerDefault_defaulted hp hr,
    handleBorrowerDefault_preserves_DefaultPhase hi he hp hr⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.EpochStopWitness
