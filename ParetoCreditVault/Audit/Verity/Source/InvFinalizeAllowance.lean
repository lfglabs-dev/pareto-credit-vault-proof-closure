import ParetoCreditVault.Audit.Verity.Source.InvariantLiveCounterexamples
import ParetoCreditVault.Audit.Verity.Source.InvariantFinalizePhase
import ParetoCreditVault.Audit.Verity.Source.InvariantClosureDeployment
import ParetoCreditVault.Audit.Verity.Source.Deployment

/-!
INV-1 track I-c, part (1): deployment-allowance strengthening for finalization.

Source fact (reference/solidity/contracts/strategies/idle/IdleCreditVault.sol
L706-L708): `finalizeDefaultRecovery` books `_recoveredAmount` into
`defaultRecoveryReserve` and then pulls it with
`underlyingToken.safeTransferFrom(_recoverySource, address(this), _recoveredAmount)`.
When `_recoverySource == address(this)` the pull moves no cash, yet succeeds iff the
strategy holds an allowance on itself. `IdleCreditVault` contains no `approve` /
`increaseAllowance` call on the underlying token, so the row
`allowance[strategy][strategy]` is never written by the strategy; deployment
starts it at zero. `FinalizeSelfRecoveryCE` / `FinalizeSelfRecoveryPausedCE`
need this row = 1.

Exact form chosen: `StrategySelfAllowanceZero s` (self-allowance = 0). The
weaker "source != strategy" is an argument restriction, not a state fact, so it
is not used. With self-allowance 0 the generated ERC20 `transferFrom` refuses a
nonzero self-pull (`erc20_transferFrom_self_zero`).
-/

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The strategy has no allowance on its own underlying balance. -/
def StrategySelfAllowanceZero (s : ContractState) : Prop :=
  s.storageWords (.scoped (tokenOf s).toNat
    (.map2 Tokens.ERC20._allowances.slot (strategyOf s) (strategyOf s))) = 0

/-- Finalization domain: the frozen closure candidate plus the deployment
allowance fact. Nothing of ClosureInvD is dropped. -/
def FinalizeInvD (s : ContractState) : Prop := ClosureInvD s ∧ StrategySelfAllowanceZero s

/-- Generated ERC20: a caller with zero allowance on itself cannot pull a
nonzero amount from itself. -/
theorem erc20_transferFrom_self_zero {f d : Address} {amt : Uint256} {s t : ContractState} {v : Bool}
    (h : Tokens.ERC20.transferFrom f d amt s = ContractResult.success v t)
    (hs : s.sender = f) (hz : ClaimCore.tallow s f f = 0) : amt = 0 := by
  obtain ⟨_, _, _, _, ha, _⟩ := ClaimCore.erc20_transferFrom_spec h
  rw [hs, hz] at ha
  have hle : amt.val ≤ 0 := ha (by decide)
  exact Verity.Core.Uint256.ext (Nat.le_zero.mp hle)

/-- Controller witness FinalizeSelfRecoveryCE is outside the strengthened domain. -/
theorem FinalizeSelfRecoveryCE.excluded_selfAllowance :
    ¬ StrategySelfAllowanceZero FinalizeSelfRecoveryCE.before := by
  unfold StrategySelfAllowanceZero; decide +kernel

theorem FinalizeSelfRecoveryCE.excluded_FinalizeInvD :
    ¬ FinalizeInvD FinalizeSelfRecoveryCE.before :=
  fun h => FinalizeSelfRecoveryCE.excluded_selfAllowance h.2

/-- The paused InvD variant is excluded by the same allowance row. -/
theorem FinalizeSelfRecoveryPausedCE.excluded_selfAllowance :
    ¬ StrategySelfAllowanceZero FinalizeSelfRecoveryPausedCE.before := by
  unfold StrategySelfAllowanceZero; decide +kernel

theorem FinalizeSelfRecoveryPausedCE.excluded_FinalizeInvD :
    ¬ FinalizeInvD FinalizeSelfRecoveryPausedCE.before :=
  fun h => FinalizeSelfRecoveryPausedCE.excluded_selfAllowance h.2

/-- Non-vacuity: the defaulted finalization witness (defaulted = 1, recovery
1000000 from a third party) has zero strategy self-allowance and succeeds. -/
theorem selfAllowance_finalize_nonvacuous : ∃ s t,
    StrategySelfAllowanceZero s ∧ DeploymentWiring s ∧ DefaultPhase s ∧
    s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot = 1 ∧
    Cdo.IdleCDOEpochVariant.finalizeDefault Steps.Witness.ctx 1000000 Steps.Witness.user s = .success () t ∧
    StrategySelfAllowanceZero t ∧ DefaultPhase t := by
  refine ⟨EpochStopWitness.finalizing, EpochStopWitness.finalized, ?_,
    EpochStopWitness.finalizing_wiring, EpochStopWitness.finalizing_DefaultPhase, by decide +kernel,
    EpochStopWitness.finalize_success, ?_, EpochStopWitness.finalized_DefaultPhase⟩
  · unfold StrategySelfAllowanceZero; decide +kernel
  · unfold StrategySelfAllowanceZero; decide +kernel

end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.InitializationAllowanceFrame
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Neither generated CDO approval writes the strategy self-allowance row. -/
theorem initialize_self_profile (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256)
    (hct : cdo ≠ token) (hcs : cdo ≠ strategy) (hst : strategy ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress)
    {values : Nat → Uint256}
    {s t : ContractState} {v : Unit} (hthis : s.thisAddress = cdo)
    (hi : ValueProfile 1 strategy strategy values s)
    (h : Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split s = .success v t) :
    ValueProfile 1 strategy strategy values t := by
  initialize_reverse_observation

end ParetoCreditVault.Audit.Verity.Source.InitializationAllowanceFrame

namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec InitializationFrame
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Fresh generated deployment leaves the strategy's underlying self-allowance zero. -/
theorem run_self_allowance
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hct : cdo ≠ token) (hcs : cdo ≠ strategy) (hst : strategy ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress) (hto : token ≠ owner)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    InitializationAllowanceFrame.ParkedRow token 1 strategy strategy 0 (t.enterHop owner cdo) := by
  rw [run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hn : middle.thisAddress ≠ cdo := by rw [hm, hdr]; exact hocdo
  obtain ⟨last, hinit, rfl⟩ := (hopCall_success hn).mp hcdo
  have hi : InitializationAllowanceFrame.ValueProfile 1 strategy strategy (fun _ => 0) s :=
    ⟨hfresh _, fun c _ => hfresh _⟩
  have hmiddle := (InitializationAllowanceFrame.profile_strategySetup
    (n := 1) (account := strategy) (spender := strategy) (values := fun _ => 0)
    (Links.initializationCtx cdo strategy token aa bb decimals)
    strategy token owner manager borrower cdo name apr s _ middle hi hsetup).2
  change InitializationAllowanceFrame.ValueProfile 1 strategy strategy (fun _ => 0) middle at hmiddle
  have hent := InitializationAllowanceFrame.profile_enter middle cdo hn hmiddle
  have hlast := InitializationAllowanceFrame.initialize_self_profile
    cdo strategy token aa bb decimals limit fund owner split hct hcs hst hc0 hs0 rfl hent hinit
  have hlthis := (InitializationAddressFrame.address_observations (fieldIndex := 0) _
    (fun _ => InitializationAddressFrame.profile_initializeCdo (by simp [InitializationAddressFrame.CdoProtected])
      cdo strategy token aa bb decimals limit fund owner split) hinit).1
  have hr : InitializationAllowanceFrame.ParkedRow token 1 strategy strategy 0 last := by
    exact hlast.2 token.toNat (by
      rw [hlthis]; change token.toNat ≠ cdo.toNat
      intro he; exact hct (Core.Address.toNat_injective _ _ he.symm))
  exact InitializationAllowanceFrame.row_observe token cdo owner 1 strategy strategy 0
    middle last hct.symm hto hr

/-- Deployment establishes the strengthened finalization domain. -/
theorem run_initialFinalizeInvD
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
    Invariant.FinalizeInvD (t.enterHop owner cdo) := by
  refine ⟨run_initialClosureInvD cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh howner hocdo hcstr hctok hcaa hcbb hstok
    haaowner hbbowner hc0 hs0 hto htranches hfaddr h, ?_⟩
  have ht := run_token_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have hs := run_strategy_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  unfold Invariant.StrategySelfAllowanceZero
  rw [ht, hs]
  exact run_self_allowance cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh howner hocdo hctok hcstr hstok hc0 hs0 hto h

end ParetoCreditVault.Audit.Verity.Source.Deployment
