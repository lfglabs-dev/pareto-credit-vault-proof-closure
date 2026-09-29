import ParetoCreditVault.Audit.Verity.Source.Steps.StopFrame

/-!
Non-vacuity of the stop families: one concrete wired deployment.

Every theorem of `StopEpoch.lean`, `StopFrame.lean` and `StopChannels.lean`
is universally quantified over states satisfying named wiring hypotheses, so
it would be vacuous if no state satisfied them, or if the generated stop
could never succeed. This module exhibits one concrete state that
* satisfies the CDO scope invariant `StepsCdo.CdoInv` and the stop invariant
  `StopInv` of `StopFrame.lean`, and
* makes the generated normal-stop path live: every generated call that path
  performs succeeds there, with the values the path's summary predicts.

All facts below are closed by the kernel (`decide`) on the generated bodies,
with the faithful Pareto link responder (`Links.paretoCtxAtCdo`), so the
cross-contract hops run the real callee bodies. Tier T3: one concrete
deployment, not a general theorem.

A single `decide` over the *whole* composed `_stopEpoch` body is not kernel
feasible at this size (it exhausted 80 GB without finishing); the facts below
cover its calls one at a time at the same concrete state instead.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.StepsCdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy

/-- Deployment: CDO at 7, strategy (= strategy token) at 3, underlying at 4,
AA tranche at 5, BB tranche at 6, fee receiver at 8, owner/manager at 9. -/
abbrev cdoAddr : Address := (7 : Address)
abbrev stratAddr : Address := (3 : Address)
abbrev tokAddr : Address := (4 : Address)
abbrev aaAddr : Address := (5 : Address)
abbrev bbAddr : Address := (6 : Address)
abbrev feeAddr : Address := (8 : Address)
abbrev ownerAddr : Address := (9 : Address)

/-- The CDO executing, wired to the strategy / underlying / tranches, with a
running epoch whose end date has passed, no expected interest, no pending
withdrawal fees, no accrued fees, zero NAVs, the cash fee channel
(`isInterestMinted = 0`), the non-programmable scope, a zero management fee,
and paused (so the generated stop's `_unpause` branch is live). -/
def stopState : ContractState :=
  let s0 : ContractState :=
    { Verity.defaultState with thisAddress := cdoAddr, sender := ownerAddr }
  -- CDO wiring (its own address channel)
  let s1 := s0.writeAddrSlot IdleCDOEpochVariant._owner.slot ownerAddr
  let s2 := s1.writeAddrSlot IdleCDOEpochVariant.strategy.slot stratAddr
  let s3 := s2.writeAddrSlot IdleCDOEpochVariant.strategyToken.slot stratAddr
  let s4 := s3.writeAddrSlot IdleCDOEpochVariant.token.slot tokAddr
  let s5 := s4.writeAddrSlot IdleCDOEpochVariant.AATranche.slot aaAddr
  let s6 := s5.writeAddrSlot IdleCDOEpochVariant.BBTranche.slot bbAddr
  let s7 := s6.writeAddrSlot IdleCDOEpochVariant.feeReceiver.slot feeAddr
  -- CDO scalars
  let c1 := s7.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 1
  let c2 := c1.writeSlot IdleCDOEpochVariant.epochEndDate.slot 0
  let c3 := c2.writeSlot IdleCDOEpochVariant.epochDuration.slot 0
  let c4 := c3.writeSlot IdleCDOEpochVariant.oneToken.slot 1000000000000000000
  let c5 := c4.writeSlot IdleCDOEpochVariant._paused.slot 1
  let c6 := c5.writeSlot IdleCDOEpochVariant.fee.slot 10000
  let c7 := c6.writeSlot IdleCDOEpochVariant.feeSplit.slot 50000
  let c8 := c7.writeSlot IdleCDOEpochVariant.trancheAPRSplitRatio.slot 80000
  -- strategy world (namespaced)
  let t1 := Links.writeScopedAddr c8 stratAddr IdleCreditVault.idleCDO.slot cdoAddr
  let t2 := Links.writeScopedAddr t1 stratAddr IdleCreditVault.token.slot tokAddr
  let t3 := Links.writeScopedAddr t2 stratAddr IdleCreditVault.underlyingToken.slot tokAddr
  let t4 := Links.writeScopedAddr t3 stratAddr IdleCreditVault.manager.slot ownerAddr
  t4.writeContractSlot stratAddr.toNat IdleCreditVault.maxApr.slot 0

abbrev stopCtx : Contracts.ExecutableCallContext := Links.paretoCtxAtCdo stopState

/-- Does the generated normal stop succeed here? -/
def stopNormalCheck : Bool :=
  match IdleCDOEpochVariant._stopEpoch stopCtx 5000 0 0 stopState with
  | .success _ _ => true
  | .revert _ _ => false

theorem stopState_running : stopState.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 1 := by decide

theorem stopState_ended :
    (stopState.readSlot IdleCDOEpochVariant.epochEndDate.slot).val ≤
      stopState.blockTimestamp.val := by decide

theorem stopState_pb0 :
    stopState.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide

theorem stopState_stratWired : StepsStrategy.StratWired stopState stratAddr := by
  unfold StepsStrategy.StratWired
  exact ⟨by decide, by decide⟩

theorem stopState_cdoInv : StepsCdo.CdoInv stratAddr tokAddr stopState where
  strat_eq := by decide
  tok_eq := by decide
  this_ne_strat := by decide
  this_ne_tok := by decide
  tok_ne_strat := by decide
  wired := stopState_stratWired
  pb0 := stopState_pb0

/-- Authorization succeeds and leaves the state alone. -/
def authCheck : Bool :=
  match IdleCDOEpochVariant._checkOnlyOwnerOrManager stopState with
  | .success _ t => t.readSlot IdleCDOEpochVariant.isEpochRunning.slot == 1
  | .revert _ _ => false

theorem stopState_auth : authCheck = true := by decide

/-- The entry's pending-instant read returns zero. -/
def pendingInstantCheck : Bool :=
  match IdleCDOEpochVariant._pendingInstant stopState with
  | .success v _ => v == (0 : Uint256)
  | .revert _ _ => false

theorem stopState_pendingInstant : pendingInstantCheck = true := by decide

/-- The generated APR0 preparation hop returns zero expected interest and
zero adjusted fees here. -/
def prepareCheck : Bool :=
  match IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 stopCtx stratAddr 0 stopState with
  | .success v _ => v.1 == (0 : Uint256) && v.2 == (0 : Uint256)
  | .revert _ _ => false

theorem stopState_prepare : prepareCheck = true := by decide

/-- The generated accounting routine succeeds here without declaring a
shutdown. -/
def accountingCheck : Bool :=
  match IdleCDOEpochVariant._updateAccounting stopCtx stopState with
  | .success v _ => v == false
  | .revert _ _ => false

theorem stopState_accounting : accountingCheck = true := by decide

/-! ### Each generated call the normal path makes succeeds here -/

def modeCheck : Bool :=
  match IdleCDOEpochVariant._checkProgrammableBorrowerMode stopState with
  | .success _ _ => true | .revert _ _ => false

theorem stopState_mode : modeCheck = true := by decide

def beforeStopCheck : Bool :=
  match IdleCDOEpochVariant._beforeStopEpoch false stopState with
  | .success v _ => v == (0 : Uint256) | .revert _ _ => false

theorem stopState_beforeStop : beforeStopCheck = true := by decide

def skimCheck : Bool :=
  match IdleCDOEpochVariant._skimDonatedAssets stopCtx stopState with
  | .success _ _ => true | .revert _ _ => false

theorem stopState_skim : skimCheck = true := by decide

def resolveCheck : Bool :=
  match IdleCDOEpochVariant._resolveStopEpochInterest 0 stopState with
  | .success v _ => v == (0 : Uint256) | .revert _ _ => false

theorem stopState_resolve : resolveCheck = true := by decide

def pendingWithdrawsCheck : Bool :=
  match IdleCDOEpochVariant._strategyPendingWithdraws stratAddr stopState with
  | .success v _ => v == (0 : Uint256) | .revert _ _ => false

theorem stopState_pendingWithdraws : pendingWithdrawsCheck = true := by decide

def accrueCheck : Bool :=
  match IdleCDOEpochVariant._accrueManagementFee stopCtx stopState with
  | .success _ t => t.readSlot IdleCDOEpochVariant.unclaimedFees.slot == (0 : Uint256)
  | .revert _ _ => false

theorem stopState_accrue : accrueCheck = true := by decide

def previewCheck : Bool :=
  match IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds stopCtx stratAddr 0
      stopState with
  | .success v _ => v.1 == (0 : Uint256) && v.2 == (0 : Uint256)
  | .revert _ _ => false

theorem stopState_preview : previewCheck = true := by decide

def pullCheck : Bool :=
  match Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower stopCtx 0) stopState with
  | .success _ _ => true | .revert _ _ => false

theorem stopState_pull : pullCheck = true := by decide

def collectCheck : Bool :=
  match IdleCDOEpochVariant._strategyCollectWithdrawFunds stopCtx stratAddr 0 stopState with
  | .success _ _ => true | .revert _ _ => false

theorem stopState_collect : collectCheck = true := by decide

def feeCheck : Bool :=
  match IdleCDOEpochVariant._transferFeeUnderlyings stopCtx 0 stopState with
  | .success _ _ => true | .revert _ _ => false

theorem stopState_fee : feeCheck = true := by decide

def depositCheck : Bool :=
  match IdleCDOEpochVariant._strategyDeposit stopCtx stratAddr 0 stopState with
  | .success _ _ => true | .revert _ _ => false

theorem stopState_deposit : depositCheck = true := by decide

def unscaledCheck : Bool :=
  match IdleCDOEpochVariant._strategyUnscaledApr stratAddr stopState with
  | .success v _ => v == (0 : Uint256) | .revert _ _ => false

theorem stopState_unscaled : unscaledCheck = true := by decide

def setAprCheck : Bool :=
  match IdleCDOEpochVariant._setScaledApr stopCtx 5000 stopState with
  | .success _ t =>
      (t.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.unscaledApr.slot)
        == (5000 : Uint256)) &&
      (t.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.lastApr.slot)
        == (5000 : Uint256))
  | .revert _ _ => false

theorem stopState_setApr : setAprCheck = true := by decide

def unpauseCheck : Bool :=
  match IdleCDOEpochVariant._unpause stopState with
  | .success _ t => t.readSlot IdleCDOEpochVariant._paused.slot == (0 : Uint256)
  | .revert _ _ => false

theorem stopState_unpause : unpauseCheck = true := by decide


/-- The stop frame's invariant is satisfied here, so `stopEpoch_frame`,
`stopEpoch_duration_frame_closed` and every per-channel corollary of
`StopChannels.lean` are non-vacuous. -/
theorem stopState_stopInv : StopInv stratAddr tokAddr aaAddr stopState where
  base := stopState_cdoInv
  aa_eq := by decide
  this_ne_aa := by decide
  aa_ne_strat := by decide

end ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
