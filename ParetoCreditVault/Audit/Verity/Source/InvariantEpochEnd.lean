import ParetoCreditVault.Audit.Verity.Source.InvariantTrancheUser
import ParetoCreditVault.Audit.Verity.Source.Interest1Start
import ParetoCreditVault.Audit.Verity.Source.Interest1Stop
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsStrategy StepsCdo Interest1Start
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The source start writes a checked positive duration before borrower try/catch. -/
theorem startEpoch_nonzero_endDate {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    (hi : DeploymentWiring s)
    (h : IdleCDOEpochVariant.startEpoch ctx s = .success () t) :
    t.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 := by
  have hne_s := hi.cdo.ne_strat
  have hne_t := hi.cdo.ne_tok
  have hts := hi.cdo.strat_ne_tok.symm
  have hpb := hi.programmable_zero
  have hw := (deployment_cdoFrm hi (fun _ => False)).wired
  simp only [IdleCDOEpochVariant.startEpoch] at h
  peel u1 s1 h1
  obtain ⟨⟨e1w, e1t⟩, -⟩ := Hoare.apply' checkOnlyOwnerOrManager_eq trivial h1
  peel ed s2 h2
  obtain ⟨rfl, e⟩ := getStorage_inv h2; subst s2
  peel df s3 h3
  obtain ⟨rfl, e⟩ := getStorage_inv h3; subst s3
  split at h
  · peel u s4 h4
    exact absurd h4 revertCustomError_not_success
  peel now s4 h4
  obtain ⟨rfl, e⟩ := blockTimestamp_inv h4; subst s4
  peel ee s5 h5
  obtain ⟨rfl, e⟩ := getStorage_inv h5; subst s5
  peel bp s6 h6
  obtain ⟨rfl, e⟩ := getStorage_inv h6; subst s6
  peel be s7 h7
  obtain ⟨hbe, e⟩ := addU_success.mp h7; subst s7
  peel u2 s8 h8
  obtain ⟨hna, e⟩ := checkNotAllowed_inv h8; subst s8
  have hduration : s1.readSlot IdleCDOEpochVariant.epochDuration.slot ≠ 0 := by
    intro he
    simp only [he,beq_self_eq_true,Bool.or_true] at hna
    cases hna
  peel u3 s9 h9
  obtain ⟨⟨e9w, e9t⟩, -⟩ := Hoare.apply' checkProgrammableBorrowerMode_eq trivial h9
  have ea : ∀ n, s9.readAddrSlot n = s.readAddrSlot n := fun n => by
    show wordToAddress _ = wordToAddress _; rw [e9w, e1w]
  have et9 : s9.thisAddress = s.thisAddress := e9t.trans e1t
  peel u4 s10 h10
  have hsk := skim_rel ctx (by rw [ea, et9]; exact hne_t) (by rw [ea, ea]; exact hts)
    (by rw [ea, et9]; exact hne_s) h10
  rw [ea] at hsk
  peel openingFees so0 ho0
  obtain ⟨hopening, ho0state⟩ := getStorage_inv ho0
  subst so0
  peel openingWrite so1 ho1
  have ho1state := setStorage_inv ho1
  subst so1
  peel u5 s11 h11
  have e11 := setStorage_inv h11; subst s11
  peel u6 s12 h12
  obtain ⟨e12w, e12t⟩ := pause_inv h12
  peel u7 s13 h13
  have e13 := setStorage_inv h13; subst s13
  peel u8 s14 h14
  have e14 := setStorage_inv h14; subst s14
  peel st s15 h15
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h15; subst s15
  peel cv s16 h16
  have h16' := h16
  obtain ⟨⟨e16w, e16t⟩, -⟩ := Hoare.apply' (getContractValue_eq ctx) trivial h16
  have w16 : ∀ k, k ≠ .slot IdleCDOEpochVariant.isEpochRunning.slot → k ≠ .slot IdleCDOEpochVariant._paused.slot → k ≠ .slot IdleCDOEpochVariant.allowAAWithdrawRequest.slot → k ≠ .slot IdleCDOEpochVariant.allowBBWithdrawRequest.slot → k ≠ .slot IdleCDOEpochVariant.openingUnclaimedFees.slot →
      Plain k ∨ (∃ n, k = .contractSlot (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat n) ∨
        (∃ k', k = .scoped (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat k') →
      s16.storageWords k = s.storageWords k := by
    intro k k1 k2 k3 k4 k5 hk
    rw [e16w]
    simp only [ContractState.writeSlot]
    rw [if_neg (by simpa using k4), if_neg (by simpa using k3), e12w]
    simp only [ContractState.writeSlot]
    rw [if_neg (by simpa using k2), if_neg (by simpa using k1), if_neg (by simpa using k5)]
    rcases hk with hk | ⟨n, rfl⟩ | ⟨k', rfl⟩
    · rw [hsk.1 k hk, e9w, e1w]
    · rw [hsk.2.2 _ (by simp [Fixed]), e9w, e1w]
    · rw [hsk.2.2 _ (by simp [Fixed]), e9w, e1w]
  have a16 : ∀ n, s16.readAddrSlot n = s.readAddrSlot n := fun n => by
    show wordToAddress _ = wordToAddress _
    rw [w16 (.addr n) (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inl rfl)]
  have t16 : s16.thisAddress = s.thisAddress := by
    rw [e16t]; show s12.thisAddress = _; rw [e12t]; exact hsk.2.1.trans et9
  clear h2 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14 h15
  peel ai s17 h17
  obtain ⟨e17, hai, hbound⟩ := calcInterest_inv (by rw [a16, t16]; exact hne_s) h17
  subst s17
  have apr16 : Interest1.strategyApr s16 = Interest1.strategyApr s := by
    unfold Interest1.strategyApr Interest1.strategySlot
    rw [a16, w16 _ (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inl ⟨_, rfl⟩))]
  have r16 : ∀ n, n ≠ IdleCDOEpochVariant.isEpochRunning.slot → n ≠ IdleCDOEpochVariant._paused.slot →
      n ≠ IdleCDOEpochVariant.allowAAWithdrawRequest.slot → n ≠ IdleCDOEpochVariant.allowBBWithdrawRequest.slot →
      n ≠ IdleCDOEpochVariant.openingUnclaimedFees.slot →
      s16.readSlot n = s.readSlot n := fun n n1 n2 n3 n4 n5 =>
    w16 (.slot n) (by simpa using n1) (by simpa using n2) (by simpa using n3) (by simpa using n4) (by simpa using n5) (Or.inl trivial)
  rw [apr16, r16 _ (by decide) (by decide) (by decide) (by decide) (by decide)] at hai hbound
  peel adjw s18 h18
  obtain ⟨rfl, e⟩ := getStorage_inv h18; subst s18
  peel adj s18b h18b
  obtain ⟨rfl, rfl⟩ := pure_success.mp h18b
  peel adjd s19 h19
  obtain ⟨hadj, e⟩ := addI_success.mp h19; subst s19
  split at h
  all_goals
    rename_i hlt
    peelu
    peel pf s20 h20
    obtain ⟨rfl, e⟩ := getStorage_inv h20; subst s20
    peel ex s21 h21
    obtain ⟨hex, e⟩ := addU_success.mp h21; subst s21
    peel u9 s22 h22
    have e22 := setStorage_inv h22; subst s22
    peel u10 s23 h23
    have e23 := setStorage_inv h23; subst s23
    have a12 : ∀ n, s12.readAddrSlot n = s.readAddrSlot n := fun n => by
      have := a16 n; rw [readAddrSlot_of_words e16w] at this; simpa [readAddrSlot_writeSlot] using this
    simp only [readAddrSlot_writeSlot, a12] at h
    peel now2 s24 h24
    obtain ⟨rfl,rfl⟩ := blockTimestamp_inv h24
    peel endDate s25 h25
    obtain ⟨hend,rfl⟩ := addU_success.mp h25
    have hendnz : endDate ≠ 0 := by
      intro hz
      have hv := (safeAddU_some hend).1
      have hdv : (s1.readSlot IdleCDOEpochVariant.epochDuration.slot).val ≠ 0 := by
        intro he; exact hduration (Core.Uint256.ext he)
      rw [hz] at hv
      change 0 = _ at hv
      omega
    peel u11 s26 h26
    have e26 := setStorage_inv h26
    subst s26
    refine (fun hA => ?_) (Hoare.apply' (F := cdoFrm (s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
      (s.readAddrSlot IdleCDOEpochVariant.token.slot) (fun n => n = 290)) ?_ ?_ h)
    on_goal 3 =>
      show CdoInv _ _ _
      have ws : ∀ k', s16.storageWords (.scoped (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat k') =
          s.storageWords (.scoped (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat k') := fun k' =>
        w16 _ (by simp) (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inr ⟨_, rfl⟩))
      exact {
        strat_eq := by simp only [readAddrSlot_writeSlot]; exact a16 _
        tok_eq := by simp only [readAddrSlot_writeSlot]; exact a16 _
        this_ne_strat := by show s16.thisAddress ≠ _; rw [t16]; exact hne_s
        this_ne_tok := by show s16.thisAddress ≠ _; rw [t16]; exact hne_t
        tok_ne_strat := hts
        wired := by
          unfold StratWired
          simp only [ContractState.writeSlot, StorageKey.scoped_ne_slot, beq_iff_eq, if_false]
          show (wordToAddress (s16.storageWords _)).toNat ≠ s16.thisAddress.toNat ∧
            (wordToAddress (s16.storageWords _)).toNat ≠ s16.thisAddress.toNat
          rw [ws, ws, t16]; exact hw
        pb0 := by
          rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide)]
          show s16.readSlot _ = 0
          rw [r16 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hpb }
    on_goal 2 =>
      simp only [IdleCDOEpochVariant._strategyTotEpochDeposits, IdleCDOEpochVariant._strategySendInterestAndDeposits,
        IdleCDOEpochVariant._pendingInstant, IdleCDOEpochVariant._strategyPendingInstantWithdraws,
        IdleCDOEpochVariant._contractTokenBalance, IdleCDOEpochVariant._strategyPendingWithdraws,
        IdleCDOEpochVariant._strategyCollectInstantWithdrawFunds, IdleCDOEpochVariant._transferUnderlyings,
        IdleCDOEpochVariant._safeTransfer, IdleCDOEpochVariant._strategyReserveDefaultRecovery,
        IdleCDOEpochVariant.sendFundsToBorrower, IdleCDOEpochVariant._borrower,
        IdleCDOEpochVariant._strategyBorrower, IdleCDOEpochVariant._checkNotAllowed,
        IdleCDOEpochVariant._handleBorrowerDefault, IdleCDOEpochVariant.paused, IdleCDOEpochVariant._pause,
        IdleCDOEpochVariant._msgSender, IdleCDOEpochVariant._startEpochProgrammableBorrower]
      repeat' (first
        | exact cdo_hop_strategy (fun x => sendInterestAndDeposits_frame x _ _)
        | exact cdo_hop_strategy (fun x => collectInstantWithdrawFunds_frame x _ _)
        | exact cdo_hop_strategy (fun x => reserveDefaultRecovery_frame x _)
        | exact cdo_hop_token (erc20_transfer_mapOnly _ _) ‹_›
        | (refine bind_pb0 ?_; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
        | refine Hoare.tryWith' ?_ (fun _ => ?_) (fun _ => ?_)
        | refine cdo_selfCall ?_
        | exact cdo_writeSlot _ _ (by decide) (by decide)
        | exact cdo_withEvent
        | exact cdo_withCallsRd
        | exact cdo_viewRet
        | hoare_step)
    obtain ⟨hR,-⟩ := hA
    have he := hR.keep_eq IdleCDOEpochVariant.epochEndDate.slot (Or.inl rfl)
    rw [he,ContractState.readSlot_writeSlot_same]
    exact hendnz
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsStrategy StepsCdo
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Source epoch-boundary clause; this strengthens, rather than relaxes,
the current closure candidate. Global public-entry adoption remains separate. -/
def RunningEndDate (s : ContractState) : Prop :=
  s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 →
    s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0

def EpochClosureInvD (s : ContractState) : Prop := ClosureInvD s ∧ RunningEndDate s

theorem RunningEndDate.of_stopped {s : ContractState}
    (h : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0) : RunningEndDate s :=
  fun hn => False.elim (hn h)

theorem RunningEndDate.transport {s t : ContractState} (hi : RunningEndDate s)
    (hr : t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = s.readSlot IdleCDOEpochVariant.isEpochRunning.slot)
    (he : t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot) : RunningEndDate t := by
  intro hn
  rw [he]
  exact hi (by simpa only [hr] using hn)

theorem startEpoch_preserves_RunningEndDate {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    (hi : DeploymentWiring s)
    (h : IdleCDOEpochVariant.startEpoch ctx s = .success () t) : RunningEndDate t :=
  fun _ => startEpoch_nonzero_endDate hi h

/-- Tranche external entries protect the new clause at the same boundary. -/
theorem tranche_user_preserves_EpochClosureInvD {α : Type} {s q : ContractState}
    {tr caller : Address} {body : Contract α} {v : α}
    (hi : EpochClosureInvD s) (htr : tr = aaOf s ∨ tr = bbOf s)
    (hframe : Hoare trancheUserLocalFrm body)
    (hbudget : ∀ w z r, ActiveTokenConsistency w 0 2 → body w = .success r z → ActiveTokenConsistency z 0 2)
    (h : body (trancheEntryState s tr caller) = .success v q) :
    EpochClosureInvD (s.exitHop q s.thisAddress tr) := by
  have hf := (hframe _ v q trivial h).1
  have ho := tranche_user_exit_frame hi.1.1.1.1.1.deployment htr hf
  exact ⟨tranche_user_preserves_ClosureInvD hi.1 htr hframe hbudget h,
    hi.2.transport (ho.scalar _) (ho.scalar _)⟩

/-- All public control paths keep running and end date. -/
theorem controlFrame_preserves_RunningEndDate {s t : ContractState}
    (hi : RunningEndDate s) (hf : ControlFrame s t) : RunningEndDate t :=
  hi.transport (hf.scalar _ (by decide +kernel)) (hf.scalar _ (by decide +kernel))
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant InvariantDefaultPhaseZero
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem run_RunningEndDate (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    RunningEndDate (t.enterHop owner cdo) := by
  have hi : InitializationScalarFrame.ScalarsZero s :=
    ⟨fun n hn => hfresh _,fun c n hn => hfresh _⟩
  have hz := (run_scalars cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t hi h).2
  have ha := InitializationScalarFrame.scalar_enter t owner cdo hz
  apply RunningEndDate.of_stopped
  exact ha.1 _ (by simp [InitializationScalarFrame.Protected,Cdo.IdleCDOEpochVariant.isEpochRunning])

theorem run_initialEpochClosureInvD
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hcstr : cdo ≠ strategy) (hctok : cdo ≠ token)
    (hcaa : cdo ≠ aa) (hcbb : cdo ≠ bb) (hstok : strategy ≠ token)
    (haaowner : aa ≠ owner) (hbbowner : bb ≠ owner)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress) (hto : token ≠ owner)
    (htranches : aa ≠ bb)
    (hfaddr : aa ≠ token ∧ aa ≠ strategy ∧ bb ≠ token ∧ bb ≠ strategy)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.EpochClosureInvD (t.enterHop owner cdo) := by
  exact ⟨run_initialClosureInvD cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh howner hocdo hcstr hctok hcaa hcbb hstok
    haaowner hbbowner hc0 hs0 hto htranches hfaddr h,
    run_RunningEndDate cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name hfresh h⟩

end ParetoCreditVault.Audit.Verity.Source.Deployment

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.EpochEndWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- The existing generated start episode, with strategy token wiring made
explicit. This is an all-hypothesis support state, not a reachability claim. -/
def before := Links.writeScopedAddr Interest1Stop.Episode.initial strat IdleCreditVault.token.slot tok

theorem before_wiring : DeploymentWiring before := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> decide +kernel
  all_goals decide +kernel

def started := match IdleCDOEpochVariant.startEpoch ctx before with
  | .success _ t => t | .revert _ _ => before

theorem start_success : IdleCDOEpochVariant.startEpoch ctx before = .success () started := by
  have hok : okB ((IdleCDOEpochVariant.startEpoch ctx).run before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  have ht : started = t := by simp [started,hr]
  cases v
  simpa only [ht] using hr

theorem start_nonvacuous : ∃ s t, DeploymentWiring s ∧ RunningEndDate s ∧
    IdleCDOEpochVariant.startEpoch ctx s = .success () t ∧
    t.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 ∧ RunningEndDate t :=
  ⟨before,started,before_wiring,RunningEndDate.of_stopped (by decide +kernel),
    start_success,startEpoch_nonzero_endDate before_wiring start_success,
    startEpoch_preserves_RunningEndDate before_wiring start_success⟩

theorem transport_nonvacuous : ∃ s t, RunningEndDate s ∧
    t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ∧
    t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot ∧
    RunningEndDate t :=
  ⟨started,started,startEpoch_preserves_RunningEndDate before_wiring start_success,rfl,rfl,
    startEpoch_preserves_RunningEndDate before_wiring start_success⟩

/-- Full fresh generated deployment witnesses every premise of establishment. -/
theorem deployment_nonvacuous : ∃ s t,
    Deployment.Fresh s ∧ Deployment.Witness.program s = .success () t ∧ RunningEndDate (t.enterHop Initialization.Witness.owner Initialization.Witness.cdo) := by
  have hok : okB (Deployment.Witness.program.run Deployment.Witness.fresh) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  cases v
  exact ⟨Deployment.Witness.fresh,t,fun _ => rfl,hr,
    Deployment.run_RunningEndDate _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) hr⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.EpochEndWitness

namespace ParetoCreditVault.Audit.Verity.Source.Deployment.Witness
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Initialization.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem deployment_epoch_nonvacuous : ∃ s t,
    Fresh s ∧ owner ≠ strategy ∧ owner ≠ cdo ∧ cdo ≠ strategy ∧
    cdo ≠ underlying ∧ cdo ≠ aa ∧ cdo ≠ bb ∧ strategy ≠ underlying ∧
    aa ≠ owner ∧ bb ≠ owner ∧ cdo ≠ zeroAddress ∧ strategy ≠ zeroAddress ∧
    underlying ≠ owner ∧ aa ≠ bb ∧
    (aa ≠ underlying ∧ aa ≠ strategy ∧ bb ≠ underlying ∧ bb ≠ strategy) ∧
    program s = .success () t ∧ Invariant.EpochClosureInvD (t.enterHop owner cdo) := by
  have hok : Steps.Witness.okB (program.run fresh) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp h
  cases v
  have hi := run_initialEpochClosureInvD cdo strategy underlying aa bb owner manager borrower fund
    6 0 0 100000 "Borrower" (fun _ => rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hr
  refine ⟨fresh,t,fun _ => rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hr,hi⟩ <;> decide +kernel
end ParetoCreditVault.Audit.Verity.Source.Deployment.Witness

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.EpochEndWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- A real running start result witnesses the control-frame transport. -/
theorem control_nonvacuous : ∃ s t v,
    RunningEndDate s ∧ s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 ∧
    IdleCDOEpochVariant.emergencyShutdown s = .success v t ∧ ControlFrame s t ∧ RunningEndDate t := by
  have hi := startEpoch_preserves_RunningEndDate before_wiring start_success
  have hok : okB (IdleCDOEpochVariant.emergencyShutdown.run started) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  have hf := (epoch_emergencyShutdown_controlFrame _ v t trivial hr).1
  exact ⟨started,t,v,hi,by decide +kernel,hr,hf,controlFrame_preserves_RunningEndDate hi hf⟩

/-- Every premise of extended-candidate tranche transport has an actual
nonzero public approval witness, with the external user as sender. -/
theorem tranche_nonvacuous : ∃ s q,
    EpochClosureInvD s ∧ aa = aaOf s ∧ user ≠ s.thisAddress ∧
    Hoare trancheUserLocalFrm (Tokens.IdleCDOTranche.approve TrancheUserWitness.spender 1) ∧
    (∀ w z r, ActiveTokenConsistency w 0 2 → Tokens.IdleCDOTranche.approve TrancheUserWitness.spender 1 w = .success r z → ActiveTokenConsistency z 0 2) ∧
    Tokens.IdleCDOTranche.approve TrancheUserWitness.spender 1 (trancheEntryState s aa user) = .success true q ∧
    EpochClosureInvD (s.exitHop q s.thisAddress aa) := by
  have hi : EpochClosureInvD TrancheUserWitness.before :=
    ⟨DefaultPhaseWitness.ordinary_ClosureInvD,RunningEndDate.of_stopped (by decide +kernel)⟩
  have htr : aa = aaOf TrancheUserWitness.before ∨ aa = bbOf TrancheUserWitness.before := Or.inl (by decide +kernel)
  exact ⟨TrancheUserWitness.before,TrancheUserWitness.approvedActive,hi,by decide +kernel,
    by decide +kernel,tranche_approve_userLocalFrame _ 1,
    fun _ _ _ hp hs => tranche_approve_preserves_activeTokenConsistency hp hs,
    TrancheUserWitness.approve_success,
    tranche_user_preserves_EpochClosureInvD hi htr (tranche_approve_userLocalFrame _ 1)
      (fun _ _ _ hp hs => tranche_approve_preserves_activeTokenConsistency hp hs)
      TrancheUserWitness.approve_success⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.EpochEndWitness

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Steps

theorem epochClosureInvD_of_controlFrame {s t : ContractState}
    (hi : EpochClosureInvD s) (hf : ControlFrame s t) (hr : RunningPaused t) :
    EpochClosureInvD t :=
  ⟨closureInvD_of_controlFrame hi.1 hf hr,controlFrame_preserves_RunningEndDate hi.2 hf⟩

namespace EpochEndWitness
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- Every premise of full extended-candidate control transport is witnessed
by the actual generated public pause after fresh deployment. -/
theorem control_epoch_nonvacuous : ∃ s t,
    EpochClosureInvD s ∧ IdleCDOEpochVariant.pause s = .success () t ∧
    ControlFrame s t ∧ RunningPaused t ∧ EpochClosureInvD t := by
  have hi : EpochClosureInvD ControlWitness.before :=
    ⟨Deployment.Witness.after_ClosureInvD,RunningEndDate.of_stopped (by decide +kernel)⟩
  have hf := (epoch_pause_controlFrame _ () _ trivial ControlWitness.pause_success).1
  have hr := epoch_publicPause_runningPaused ControlWitness.pause_success
  exact ⟨ControlWitness.before,ControlWitness.paused,hi,
    ControlWitness.pause_success,hf,hr,epochClosureInvD_of_controlFrame hi hf hr⟩
end EpochEndWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
