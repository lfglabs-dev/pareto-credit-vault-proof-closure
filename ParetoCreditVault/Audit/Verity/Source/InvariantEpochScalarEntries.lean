import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStopFull

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Steps
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The two epoch lifecycle scalars. This frame does not require wiring or
place conditions on authorization, so it applies to every successful setter. -/
def EpochWordsKeep (n : Nat) : Prop :=
  n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot

def epochWordsFrm : Frm where
  R := fun s t => ∀ n, EpochWordsKeep n → t.readSlot n = s.readSlot n
  I := fun _ => True
  refl := fun _ _ _ => rfl
  trans := fun h1 h2 n hn => (h2 n hn).trans (h1 n hn)

theorem epochWords_writeSlot (n : Nat) (v : Uint256) (hn : ¬ EpochWordsKeep n) :
    ∀ s, epochWordsFrm.I s → epochWordsFrm.R s (s.writeSlot n v) ∧
      epochWordsFrm.I (s.writeSlot n v) := by
  intro s _
  refine ⟨?_, trivial⟩
  intro k hk
  have hne : k ≠ n := by intro he; subst k; exact hn hk
  simp [ContractState.readSlot, ContractState.storage, ContractState.writeSlot,hne]

theorem epochWords_writeAddr (n : Nat) (v : Address) :
    ∀ s, epochWordsFrm.I s → epochWordsFrm.R s (s.writeAddrSlot n v) ∧
      epochWordsFrm.I (s.writeAddrSlot n v) := by
  intro s _
  exact ⟨fun _ _ => rfl, trivial⟩

theorem epochWords_setStorageAddr (f : StorageSlot Address) (v : Address) :
    Hoare epochWordsFrm (setStorageAddr f v) := by
  intro s u t hi h
  obtain rfl := setStorageAddr_inv h
  exact epochWords_writeAddr f.slot v s hi

theorem epochWords_event : ∀ s e, epochWordsFrm.I s →
    epochWordsFrm.R s (withEvent s e) ∧ epochWordsFrm.I (withEvent s e) :=
  fun _ _ _ => ⟨fun _ _ => rfl, trivial⟩

theorem epochWords_view : ∀ s t, epochWordsFrm.I s →
    epochWordsFrm.R s (viewRet s t) ∧ epochWordsFrm.I (viewRet s t) :=
  fun _ _ _ => ⟨fun _ _ => rfl, trivial⟩

theorem epochWords_withCallsRd : ∀ s c rd, epochWordsFrm.I s →
    epochWordsFrm.R s (withCallsRd s c rd) ∧ epochWordsFrm.I (withCallsRd s c rd) :=
  fun _ _ _ _ => ⟨fun _ _ => rfl, trivial⟩

theorem epochWords_preserves_RunningEndDate {α : Type} {c : Contract α}
    {s t : ContractState} {v : α} (hf : Hoare epochWordsFrm c)
    (hi : RunningEndDate s) (h : c s = .success v t) : RunningEndDate t := by
  have hr := (hf s v t trivial h).1
  exact RunningEndDate.transport hi (hr _ (Or.inl rfl)) (hr _ (Or.inr rfl))

/-- An index into unchanged generated public bodies. Unit wrappers only
forget returned values; no state transition is replaced. -/
inductive EpochScalarEntry where
  | limit (v : Uint256)
  | epochParams (duration buffer : Uint256)
  | instantParams (delay delta : Uint256) (disabled : Bool)
  | keyring (a : Address) (policy : Uint256)
  | depositDisabled (b : Bool)
  | interestMinted (b : Bool)
  | programmable (b : Bool)
  | bbEnabled (b : Bool)
  | aysActive (b : Bool)
  | guardian (a : Address)
  | minAprSplit (v : Uint256)
  | transferOwner (a : Address)
  | renounce
  | owner
  | paused

  | virtualPrice (ctx : Contracts.ExecutableCallContext) (a : Address)
  | maxWithdrawable (ctx : Contracts.ExecutableCallContext) (u a : Address)
  | tranchePrice (a : Address)
  | contractValue (ctx : Contracts.ExecutableCallContext)
  | walletAllowed (a : Address)
  | fees (ctx : Contracts.ExecutableCallContext) (a : Address) (fee split management : Uint256)
  | currentRatio (ctx : Contracts.ExecutableCallContext)
  | apr (ctx : Contracts.ExecutableCallContext) (a : Address)

def EpochScalarEntry.run : EpochScalarEntry → Contract Unit
  | .limit v => do
      let _ ← IdleCDOEpochVariant._setLimit v
      Pure.pure ()
  | .epochParams duration buffer => do
      let _ ← IdleCDOEpochVariant.setEpochParams duration buffer
      Pure.pure ()
  | .instantParams delay delta disabled => do
      let _ ← IdleCDOEpochVariant.setInstantWithdrawParams delay delta disabled
      Pure.pure ()
  | .keyring a policy => do
      let _ ← IdleCDOEpochVariant.setKeyringParams a policy
      Pure.pure ()
  | .depositDisabled b => do
      let _ ← IdleCDOEpochVariant.setIsDepositDuringEpochDisabled b
      Pure.pure ()
  | .interestMinted b => do
      let _ ← IdleCDOEpochVariant.setIsInterestMinted b
      Pure.pure ()
  | .programmable b => do
      let _ ← IdleCDOEpochVariant.setIsProgrammableBorrower b
      Pure.pure ()
  | .bbEnabled b => do
      let _ ← IdleCDOEpochVariant.setBBDepositEnabled b
      Pure.pure ()
  | .aysActive b => do
      let _ ← IdleCDOEpochVariant.setIsAYSActive b
      Pure.pure ()
  | .guardian a => do
      let _ ← IdleCDOEpochVariant.setGuardian a
      Pure.pure ()
  | .minAprSplit v => do
      let _ ← IdleCDOEpochVariant.setMinAprSplitAYS v
      Pure.pure ()
  | .transferOwner a => do
      let _ ← IdleCDOEpochVariant.transferOwnership a
      Pure.pure ()
  | .renounce  => do
      let _ ← IdleCDOEpochVariant.renounceOwnership
      Pure.pure ()
  | .owner  => do
      let _ ← IdleCDOEpochVariant.owner
      Pure.pure ()
  | .paused  => do
      let _ ← IdleCDOEpochVariant.paused
      Pure.pure ()

  | .virtualPrice ctx a => do
      let _ ← IdleCDOEpochVariant.virtualPrice ctx a
      Pure.pure ()
  | .maxWithdrawable ctx u a => do
      let _ ← IdleCDOEpochVariant.maxWithdrawable ctx u a
      Pure.pure ()
  | .tranchePrice a => do
      let _ ← IdleCDOEpochVariant.tranchePrice a
      Pure.pure ()
  | .contractValue ctx => do
      let _ ← IdleCDOEpochVariant.getContractValue ctx
      Pure.pure ()
  | .walletAllowed a => do
      let _ ← IdleCDOEpochVariant.isWalletAllowed a
      Pure.pure ()
  | .fees ctx a fee split management => do
      let _ ← IdleCDOEpochVariant.setFeeParams ctx a fee split management
      Pure.pure ()
  | .currentRatio ctx => do
      let _ ← IdleCDOEpochVariant.getCurrentAARatio ctx
      Pure.pure ()
  | .apr ctx a => do
      let _ ← IdleCDOEpochVariant.getApr ctx a
      Pure.pure ()

def EpochScalarEntry.resultType : EpochScalarEntry → Type
  | .owner => Address
  | .paused | .walletAllowed _ => Bool
  | .virtualPrice _ _ | .maxWithdrawable _ _ _ | .tranchePrice _ | .contractValue _ | .currentRatio _ | .apr _ _ => Uint256
  | _ => Unit

def EpochScalarEntry.body : (e : EpochScalarEntry) → Contract e.resultType
  | .limit v => IdleCDOEpochVariant._setLimit v
  | .epochParams duration buffer => IdleCDOEpochVariant.setEpochParams duration buffer
  | .instantParams delay delta disabled => IdleCDOEpochVariant.setInstantWithdrawParams delay delta disabled
  | .keyring a policy => IdleCDOEpochVariant.setKeyringParams a policy
  | .depositDisabled b => IdleCDOEpochVariant.setIsDepositDuringEpochDisabled b
  | .interestMinted b => IdleCDOEpochVariant.setIsInterestMinted b
  | .programmable b => IdleCDOEpochVariant.setIsProgrammableBorrower b
  | .bbEnabled b => IdleCDOEpochVariant.setBBDepositEnabled b
  | .aysActive b => IdleCDOEpochVariant.setIsAYSActive b
  | .guardian a => IdleCDOEpochVariant.setGuardian a
  | .minAprSplit v => IdleCDOEpochVariant.setMinAprSplitAYS v
  | .transferOwner a => IdleCDOEpochVariant.transferOwnership a
  | .renounce  => IdleCDOEpochVariant.renounceOwnership
  | .owner  => IdleCDOEpochVariant.owner
  | .paused  => IdleCDOEpochVariant.paused
  | .virtualPrice ctx a => IdleCDOEpochVariant.virtualPrice ctx a
  | .maxWithdrawable ctx u a => IdleCDOEpochVariant.maxWithdrawable ctx u a
  | .tranchePrice a => IdleCDOEpochVariant.tranchePrice a
  | .contractValue ctx => IdleCDOEpochVariant.getContractValue ctx
  | .walletAllowed a => IdleCDOEpochVariant.isWalletAllowed a
  | .fees ctx a fee split management => IdleCDOEpochVariant.setFeeParams ctx a fee split management
  | .currentRatio ctx => IdleCDOEpochVariant.getCurrentAARatio ctx
  | .apr ctx a => IdleCDOEpochVariant.getApr ctx a

theorem EpochScalarEntry.run_eq_forget (e : EpochScalarEntry) :
    e.run = (do let _ ← e.body; Pure.pure ()) := by
  cases e <;> rfl

open Lean Meta Elab Tactic
elab "epoch_zeta_scalar" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not StopPost"
  let args := target.getAppArgs
  let c := args.back!.consumeMData
  unless c.isLet do throwError "no scalar let"
  let vt ← whnf (← inferType c.letValue!)
  if vt.isForall then throwError "function let"
  let newC := c.letBody!.instantiate1 c.letValue!
  let newT := mkAppN target.getAppFn (args.set! (args.size - 1) newC)
  let goal ← getMainGoal
  let goal ← goal.replaceTargetDefEq newT
  replaceMainGoal [goal]
set_option hygiene false in
macro "epoch_jp_strict" : tactic => `(tactic| (post_extract_top; first
  | (refine Hoare.jp1 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _; dsimp -zeta only [jp])))
  | (refine Hoare.jp2 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _; dsimp -zeta only [jp])))
  | (refine Hoare.jp3 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _ _; dsimp -zeta only [jp])))
  | (refine Hoare.jp4 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _ _ _; dsimp -zeta only [jp])))
  | (refine Hoare.jp5 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _ _ _ _; dsimp -zeta only [jp])))))
elab "epoch_guarded_jp" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not StopPost"
  let c := target.getAppArgs.back!.consumeMData
  unless c.isLet do throwError "no join"
  let t ← inferType c.letValue!
  unless t.isForall do throwError "scalar let"
  evalTactic (← `(tactic| epoch_jp_strict))

theorem scalarEpochEntries_frame (entry : EpochScalarEntry) :
    Hoare epochWordsFrm entry.run := by
  cases entry <;> simp -zeta only [EpochScalarEntry.run]
  all_goals simp -zeta only [
    IdleCDOEpochVariant.maxWithdrawable, IdleCDOEpochVariant._userTrancheBal,
    IdleCDOEpochVariant._trancheToUnderlyings,IdleCDOEpochVariant._calcInterestWithdrawRequest,
    IdleCDOEpochVariant._totalWithdrawFees,IdleCDOEpochVariant._performanceFee,
    IdleCDOEpochVariant._calcTrancheInterestShare,IdleCDOEpochVariant._calcInterest, IdleCDOEpochVariant._calcInterestWithApr,
    IdleCDOEpochVariant._withdrawRequestManagementFeeDuration,
    IdleCDOEpochVariant.tranchePrice, IdleCDOEpochVariant._tranchePrice,
    IdleCDOEpochVariant._trancheSupply, IdleCDOEpochVariant.getContractValue,
    IdleCDOEpochVariant._erc20BalanceOf, IdleCDOEpochVariant.isWalletAllowed,
    IdleCDOEpochVariant._keyringCheckCredential, IdleCDOEpochVariant.setFeeParams,
    IdleCDOEpochVariant._accrueManagementFee, IdleCDOEpochVariant._managedContractValue,
    IdleCDOEpochVariant._contractTokenBalance, IdleCDOEpochVariant._calculateManagementFee,
    IdleCDOEpochVariant._strategyEpochNumber,
    IdleCDOEpochVariant.getCurrentAARatio, IdleCDOEpochVariant.getApr,
    IdleCDOEpochVariant._virtualBalance,
    IdleCDOEpochVariant.virtualPrice, IdleCDOEpochVariant._virtualPriceAux,
    IdleCDOEpochVariant._lastSavedNAV, IdleCDOEpochVariant._strategyGetApr,
    IdleCDOEpochVariant._getAARatio, IdleCDOEpochVariant._getStrategyApr,
    IdleCDOEpochVariant._getUnscaledApr, IdleCDOEpochVariant._strategyUnscaledApr,
    IdleCDOEpochVariant._availableInterest,
    IdleCDOEpochVariant._setLimit,
    IdleCDOEpochVariant.setEpochParams,
    IdleCDOEpochVariant.setInstantWithdrawParams,
    IdleCDOEpochVariant.setKeyringParams,
    IdleCDOEpochVariant.setIsDepositDuringEpochDisabled,
    IdleCDOEpochVariant.setIsInterestMinted,
    IdleCDOEpochVariant.setIsProgrammableBorrower,
    IdleCDOEpochVariant.setBBDepositEnabled,
    IdleCDOEpochVariant.setIsAYSActive,
    IdleCDOEpochVariant.setGuardian,
    IdleCDOEpochVariant.setMinAprSplitAYS,
    IdleCDOEpochVariant.transferOwnership,
    IdleCDOEpochVariant.renounceOwnership,
    IdleCDOEpochVariant.owner,
    IdleCDOEpochVariant.paused,
    IdleCDOEpochVariant._checkOnlyOwner, IdleCDOEpochVariant._checkOnlyOwnerOrManager,
    IdleCDOEpochVariant._strategyManager, IdleCDOEpochVariant._checkOwner,
    IdleCDOEpochVariant._transferOwnership, IdleCDOEpochVariant.owner,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._checkNotAuthorized, IdleCDOEpochVariant._checkIs0,
    IdleCDOEpochVariant._checkAmountTooHigh, IdleCDOEpochVariant.paused,
    IdleCDOEpochVariant._msgSender, Contracts.emit]
  all_goals repeat' (first
    | (apply epochWords_writeSlot; unfold EpochWordsKeep; decide)
    | exact epochWords_setStorageAddr _ _
    | exact epochWords_event
    | exact epochWords_withCallsRd
    | exact epochWords_view
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | apply_assumption
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | hoare_step)

theorem scalarEpochEntries_preserves_RunningEndDate (entry : EpochScalarEntry)
    {s t : ContractState} (hi : RunningEndDate s) (h : entry.run s = .success () t) :
    RunningEndDate t := epochWords_preserves_RunningEndDate (scalarEpochEntries_frame entry) hi h

/-- Frames of the actual public bodies, with their original return types. -/
theorem scalarEpochEntries_body_frame (e : EpochScalarEntry) :
    Hoare epochWordsFrm e.body := by
  intro s v t hi h
  have hw : e.run s = .success () t := by
    rw [EpochScalarEntry.run_eq_forget]
    exact bindM_success.mpr ⟨v,t,h,by rfl⟩
  exact scalarEpochEntries_frame e s () t hi hw

theorem scalarEpochEntries_body_preserves_RunningEndDate (e : EpochScalarEntry)
    {s t : ContractState} {v : e.resultType} (hi : RunningEndDate s)
    (h : e.body s = .success v t) : RunningEndDate t :=
  epochWords_preserves_RunningEndDate (scalarEpochEntries_body_frame e) hi h

namespace ScalarEpochWitness
open Steps.Witness
def before : ContractState := EpochEndWitness.before

def entries : List EpochScalarEntry :=
  [.limit 1,
   .epochParams 1 0,
   .instantParams 1 0 false,
   .keyring user 0,
   .depositDisabled false,
   .interestMinted false,
   .programmable false,
   .bbEnabled true,
   .aysActive false,
   .guardian user,
   .minAprSplit 0,
   .transferOwner user,
   .renounce,
   .owner,
   .paused, .tranchePrice aa, .contractValue ctx, .walletAllowed user,
   .fees ctx user 0 0 0, .currentRatio ctx, .apr ctx aa, .virtualPrice ctx aa, .maxWithdrawable ctx user aa]

theorem before_RunningEndDate : RunningEndDate before :=
  RunningEndDate.of_stopped (by decide +kernel)

/-- One actual successful generated execution for every indexed constructor. -/
theorem entries_success : ∀ e ∈ entries, ∃ t, e.run before = .success () t := by
  have hok : entries.all (fun e => okB (e.run.run before)) = true := by decide +kernel
  intro e he
  have hb := (List.all_eq_true.mp hok) e he
  obtain ⟨v, t, ht⟩ := ok_of_okB hb
  cases v
  exact ⟨t,run_success_iff.mp ht⟩

theorem scalar_entries_nonvacuous : ∀ e ∈ entries, ∃ s t,
    RunningEndDate s ∧ e.run s = .success () t ∧ RunningEndDate t := by
  intro e he
  obtain ⟨t, ht⟩ := entries_success e he
  exact ⟨before,t,before_RunningEndDate,ht,
    scalarEpochEntries_preserves_RunningEndDate e before_RunningEndDate ht⟩
/-- The same witnesses exercise the original public return values. -/
theorem scalar_bodies_nonvacuous : ∀ e ∈ entries, ∃ (s t : ContractState) (v : e.resultType),
    Hoare epochWordsFrm e.body ∧ epochWordsFrm.I s ∧
    RunningEndDate s ∧ e.body s = .success v t ∧ RunningEndDate t := by
  intro e he
  obtain ⟨t, ht⟩ := entries_success e he
  rw [EpochScalarEntry.run_eq_forget] at ht
  obtain ⟨v,u,hbody,hpure⟩ := bindM_success.mp ht
  obtain ⟨-,rfl⟩ := pure_success.mp hpure
  exact ⟨before,u,v,scalarEpochEntries_body_frame e,trivial,before_RunningEndDate,hbody,
    scalarEpochEntries_body_preserves_RunningEndDate e before_RunningEndDate hbody⟩

end ScalarEpochWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
