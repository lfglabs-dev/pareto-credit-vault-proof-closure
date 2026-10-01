import ParetoCreditVault.Audit.Verity.Source.InvariantDefaultPhaseZero
import ParetoCreditVault.Audit.Verity.Source.InvariantTrancheRequests
import ParetoCreditVault.Audit.Verity.Source.InvariantDefaultedClosedClaimCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Source finalization is a bool in the low byte of physical strategy slot
225. The phase conditions apply at transaction boundaries. -/
def recoveryFinalized (s : ContractState) : Prop :=
  (s.storageWords (.contractSlot (strategyOf s).toNat 225)).val % 256 ≠ 0

structure DefaultPhase (s : ContractState) : Prop where
  finalized_epoch : recoveryFinalized s →
    s.storageWords (.contractSlot (strategyOf s).toNat 224) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216)
  finalized_defaulted : recoveryFinalized s → s.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0
  defaulted_stopped : s.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 →
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0
  unfinalized_open : s.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 →
    ¬ recoveryFinalized s → s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0

theorem DefaultedClosedClaimCE.excluded_DefaultPhase : ¬ DefaultPhase DefaultedClosedClaimCE.before := by
  intro hi
  have hf : recoveryFinalized DefaultedClosedClaimCE.before := by
    unfold recoveryFinalized; decide +kernel
  have he := hi.finalized_epoch hf
  have hs : strategyOf DefaultedClosedClaimCE.before = Steps.Witness.strat := by decide +kernel
  rw [hs] at he
  have hn : DefaultedClosedClaimCE.before.storageWords (.contractSlot Steps.Witness.strat.toNat 224) ≠
      DefaultedClosedClaimCE.before.storageWords (.contractSlot Steps.Witness.strat.toNat 216) := by decide +kernel
  exact hn he

/-- A frame for phase-relevant observations, rather than new scope facts. -/
structure DefaultPhaseFrame (s t : ContractState) : Prop where
  finalized : recoveryFinalized t ↔ recoveryFinalized s
  epoch : t.storageWords (.contractSlot (strategyOf t).toNat 216) =
    s.storageWords (.contractSlot (strategyOf s).toNat 216)
  recovery_epoch : t.storageWords (.contractSlot (strategyOf t).toNat 224) =
    s.storageWords (.contractSlot (strategyOf s).toNat 224)
  defaulted : t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot
  running : t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = s.readSlot IdleCDOEpochVariant.isEpochRunning.slot
  end_date : t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot

theorem DefaultPhase.transport {s t : ContractState} (hi : DefaultPhase s)
    (hf : DefaultPhaseFrame s t) : DefaultPhase t := by
  constructor
  · intro h; rw [hf.recovery_epoch,hf.epoch]; exact hi.finalized_epoch (hf.finalized.mp h)
  · intro h; rw [hf.defaulted]; exact hi.finalized_defaulted (hf.finalized.mp h)
  · rw [hf.defaulted,hf.running]; exact hi.defaulted_stopped
  · rw [hf.defaulted,hf.end_date]; intro h hn
    exact hi.unfinalized_open h (fun hfin => hn (hf.finalized.mpr hfin))
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open InvariantDefaultPhaseZero
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem run_defaultFlags (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String) :
    Hoare scalarFrm (run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split) := by
  unfold run
  apply Hoare.bind' (scalar_hop _ _ (scalar_initializeStrategy _ _ _ _ _ _ _))
  intro _
  apply Hoare.bind' (scalar_hop _ _ (scalar_whitelist cdo))
  intro _
  exact scalar_hop _ _ (scalar_initializeCdo cdo strategy token aa bb decimals limit fund owner split)

theorem run_defaultPhase
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.DefaultPhase (t.enterHop owner cdo) := by
  have hz := (run_defaultFlags cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t ⟨fun n hn => hfresh _,fun c n hn => hfresh _⟩ h).2
  have ha := scalar_switch t owner cdo hz
  have h225 : (t.enterHop owner cdo).storageWords
      (.contractSlot (Invariant.strategyOf (t.enterHop owner cdo)).toNat 225) = 0 :=
    ha.2 _ _ (by simp [Protected])
  have hd : (t.enterHop owner cdo).readSlot Cdo.IdleCDOEpochVariant.defaulted.slot = 0 :=
    ha.1 _ (by simp [Protected,Cdo.IdleCDOEpochVariant.defaulted])
  have hf : ¬ Invariant.recoveryFinalized (t.enterHop owner cdo) := by
    simp [Invariant.recoveryFinalized,h225]
  exact ⟨fun h => False.elim (hf h),fun h => False.elim (hf h),
    fun h => False.elim (h hd),fun h _ => False.elim (h hd)⟩
end ParetoCreditVault.Audit.Verity.Source.Deployment

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DefaultPhaseWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem ordinary_DefaultPhase : DefaultPhase DepositNonvacuity.before := by
  have hd : DepositNonvacuity.before.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
  have hf : ¬ recoveryFinalized DepositNonvacuity.before := by unfold recoveryFinalized; decide +kernel
  exact ⟨fun h => False.elim (hf h),fun h => False.elim (hf h),
    fun h => False.elim (h hd),fun h _ => False.elim (h hd)⟩

theorem transport_nonvacuous : ∃ s t, DefaultPhase s ∧ DefaultPhaseFrame s t ∧ DefaultPhase t := by
  have hf : DefaultPhaseFrame DepositNonvacuity.before DepositNonvacuity.before :=
    ⟨Iff.rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨DepositNonvacuity.before,DepositNonvacuity.before,ordinary_DefaultPhase,hf,
    ordinary_DefaultPhase.transport hf⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.DefaultPhaseWitness

namespace ParetoCreditVault.Audit.Verity.Source.Deployment.Witness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Initialization.Witness

theorem defaultPhase_deployment_nonvacuous : ∃ s t v,
    Fresh s ∧ program s = .success v t ∧ Invariant.DefaultPhase (t.enterHop owner cdo) := by
  have hs := succeeds_true
  unfold succeeds at hs
  cases h : program fresh with
  | «revert» e t => simp [h] at hs
  | success v t =>
    exact ⟨fresh,t,v,(fun _ => rfl),h,
      run_defaultPhase cdo strategy underlying aa bb owner manager borrower fund
        6 0 0 100000 "Borrower" (fun _ => rfl) h⟩

theorem defaultFlags_nonvacuous : ∃ s t v,
    InvariantDefaultPhaseZero.ScalarsZero s ∧ program s = .success v t ∧
    InvariantDefaultPhaseZero.ScalarsZero t := by
  have hs := succeeds_true
  unfold succeeds at hs
  cases h : program fresh with
  | «revert» e t => simp [h] at hs
  | success v t =>
    have hi : InvariantDefaultPhaseZero.ScalarsZero fresh := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
    exact ⟨fresh,t,v,hi,h,(run_defaultFlags cdo strategy underlying aa bb owner manager borrower fund
      6 0 0 100000 "Borrower" fresh v t hi h).2⟩
end ParetoCreditVault.Audit.Verity.Source.Deployment.Witness
