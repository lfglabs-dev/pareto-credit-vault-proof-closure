import ParetoCreditVault.Audit.Verity.Source.BackingPending
import ParetoCreditVault.Audit.Verity.Source.InvariantPreLoss

/-!
B3 as first stated (`Pending.BackingRequestUnpremised`) is false. Each conjunct has a kernel-checked
counterexample on a deployment-wired state satisfying `BackingInv` under the pinned
`Links.paretoCtx` responder.

* `requestWithdraw` (base and keyring planes): once the strategy has finalized default
  recovery (`defaultRecoveryFinalized`, strategy slot 225) while `epochDuration ≠ 0`, the
  strategy burns the CDO's net amount (principal + interest - fees). The CDO only lowers
  its saved NAV by the principal, so the strategy-token balance falls below the saved NAV.
* `claimWithdrawRequest` / `claimInstantWithdrawRequest` when `sender = thisAddress`: the
  strategy burns the CDO's own strategy tokens and leaves the saved NAV unchanged.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardRequest
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Invariant
open Cdo Strategy Steps Steps.Witness BackingDefs

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-! ### Finalized-recovery request -/

def reqBefore : ContractState :=
  CdoRequestNonvacuity.before.writeContractSlot strat.toNat 225 1

def keyCtx : Contracts.ExecutableCallContext :=
  Keyring.context ctx (fun _ _ => true) (fun _ _ => false)

def postObs (r : ContractResult Uint256) : Bool :=
  match r with
  | .success _ t => decide (navAAOf t = 999000000 ∧ navBBOf t = 0 ∧
      unclaimedFeesOf t = 0 ∧ pendingMgmtFeesOf t = 0 ∧ stratBalOf t = 998999718)
  | .revert _ _ => false

theorem reqBefore_wiring : DeploymentWiring reqBefore := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem reqBefore_backing : BackingInv reqBefore := by
  constructor
  · decide +kernel
  · decide +kernel
  · unfold SupplyZeroImpliesNavZero; decide +kernel
  · decide +kernel
  · decide +kernel

theorem reqBefore_refines :
    RefinesPareto ctx reqBefore.thisAddress (strategyOf reqBefore) (tokenOf reqBefore) := by
  have hc : reqBefore.thisAddress = cdo := by decide +kernel
  have hs : strategyOf reqBefore = strat := by decide +kernel
  have ht : tokenOf reqBefore = tok := by decide +kernel
  rw [hc, hs, ht]; exact Steps.pareto_refines _ _ _

theorem reqBefore_refines_key :
    RefinesPareto ctx reqBefore.thisAddress (strategyOf reqBefore) (tokenOf reqBefore) :=
  reqBefore_refines

theorem reqBefore_keyring : reqBefore.readAddrSlot keyringSlot = zeroAddress := by decide +kernel

theorem base_obs :
    postObs (IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa reqBefore) = true := by
  decide +kernel

theorem key_obs :
    postObs (IdleCDOEpochVariantKeyring.requestWithdraw keyCtx 1000000000000000000 aa reqBefore) =
      true := by
  decide +kernel

theorem not_backing_of_obs {r : ContractResult Uint256} (ho : postObs r = true) :
    ∃ v t, r = .success v t ∧ ¬ BackingInv t := by
  cases r with
  | «revert» _ _ => simp [postObs] at ho
  | success v t =>
    refine ⟨v, t, rfl, fun hi => ?_⟩
    simp only [postObs] at ho
    obtain ⟨ha, hb, hu, hp, hs⟩ := of_decide_eq_true ho
    have h := hi.backing
    rw [ha, hb, hu, hp, hs] at h
    omega

theorem request_base_false : ∃ s t v,
    DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = zeroAddress ∧ BackingInv s ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    ¬ BackingInv t := by
  obtain ⟨v, t, h, hn⟩ := not_backing_of_obs base_obs
  exact ⟨reqBefore, t, v, reqBefore_wiring, reqBefore_refines, reqBefore_keyring,
    reqBefore_backing, h, hn⟩

theorem request_keyring_false : ∃ s t v,
    DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    BackingInv s ∧
    IdleCDOEpochVariantKeyring.requestWithdraw
      (Keyring.context ctx (fun _ _ => true) (fun _ _ => false)) 1000000000000000000 aa s =
      .success v t ∧
    ¬ BackingInv t := by
  obtain ⟨v, t, h, hn⟩ := not_backing_of_obs key_obs
  exact ⟨reqBefore, t, v, reqBefore_wiring, reqBefore_refines, reqBefore_backing, h, hn⟩

/-- The trigger is exactly the finalized-recovery flag with a live epoch duration. -/
theorem reqBefore_trigger :
    (reqBefore.storageWords (.contractSlot strat.toNat 225)).val % 256 ≠ 0 ∧
      reqBefore.readSlot IdleCDOEpochVariant.epochDuration.slot ≠ 0 := by
  constructor <;> decide +kernel

/-! ### Self-claims -/

def claimBefore : ContractState :=
  let s := Links.writeKey (ClaimNonvacuity.before false) (.scoped strat.toNat (.map 209 cdo)) 200
  let s := s.writeSlot IdleCDOEpochVariant.lastNAVAA.slot 999999800
  { s with sender := cdo }

def claimInstantBefore : ContractState :=
  let s := Links.writeKey (ClaimNonvacuity.before true) (.scoped strat.toNat (.map 210 cdo)) 200
  let s := Links.writeKey s (.scoped strat.toNat (.mapChain 228 [cdo.toNat, 0] 0)) 200
  let s := s.writeSlot IdleCDOEpochVariant.lastNAVAA.slot 999999800
  { s with sender := cdo }

def claimObs (r : ContractResult Unit) : Bool :=
  match r with
  | .success _ t => decide (navAAOf t = 999999800 ∧ navBBOf t = 0 ∧
      unclaimedFeesOf t = 0 ∧ pendingMgmtFeesOf t = 0 ∧ stratBalOf t = 999999600)
  | .revert _ _ => false

theorem not_backing_of_claimObs {r : ContractResult Unit} (ho : claimObs r = true) :
    ∃ t, r = .success () t ∧ ¬ BackingInv t := by
  cases r with
  | «revert» _ _ => simp [claimObs] at ho
  | success v t =>
    cases v
    refine ⟨t, rfl, fun hi => ?_⟩
    simp only [claimObs] at ho
    obtain ⟨ha, hb, hu, hp, hs⟩ := of_decide_eq_true ho
    have h := hi.backing
    rw [ha, hb, hu, hp, hs] at h
    omega

theorem claimBefore_wiring : DeploymentWiring claimBefore := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem claimBefore_backing : BackingInv claimBefore := by
  constructor
  · decide +kernel
  · decide +kernel
  · unfold SupplyZeroImpliesNavZero; decide +kernel
  · decide +kernel
  · decide +kernel

theorem claimBefore_refines :
    RefinesPareto ctx claimBefore.thisAddress (strategyOf claimBefore) (tokenOf claimBefore) := by
  have hc : claimBefore.thisAddress = cdo := by decide +kernel
  have hs : strategyOf claimBefore = strat := by decide +kernel
  have ht : tokenOf claimBefore = tok := by decide +kernel
  rw [hc, hs, ht]; exact Steps.pareto_refines _ _ _

theorem claimInstantBefore_wiring : DeploymentWiring claimInstantBefore := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem claimInstantBefore_backing : BackingInv claimInstantBefore := by
  constructor
  · decide +kernel
  · decide +kernel
  · unfold SupplyZeroImpliesNavZero; decide +kernel
  · decide +kernel
  · decide +kernel

theorem claimInstantBefore_refines :
    RefinesPareto ctx claimInstantBefore.thisAddress (strategyOf claimInstantBefore)
      (tokenOf claimInstantBefore) := by
  have hc : claimInstantBefore.thisAddress = cdo := by decide +kernel
  have hs : strategyOf claimInstantBefore = strat := by decide +kernel
  have ht : tokenOf claimInstantBefore = tok := by decide +kernel
  rw [hc, hs, ht]; exact Steps.pareto_refines _ _ _

theorem claim_obs : claimObs (IdleCDOEpochVariant.claimWithdrawRequest ctx claimBefore) = true := by
  decide +kernel

theorem claimInstant_obs :
    claimObs (IdleCDOEpochVariant.claimInstantWithdrawRequest ctx claimInstantBefore) = true := by
  decide +kernel

theorem claim_false : ∃ s t,
    DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    BackingInv s ∧ s.sender = s.thisAddress ∧
    IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t ∧ ¬ BackingInv t := by
  obtain ⟨t, h, hn⟩ := not_backing_of_claimObs claim_obs
  exact ⟨claimBefore, t, claimBefore_wiring, claimBefore_refines, claimBefore_backing,
    by decide +kernel, h, hn⟩

theorem claimInstant_false : ∃ s t,
    DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    BackingInv s ∧ s.sender = s.thisAddress ∧
    IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () t ∧ ¬ BackingInv t := by
  obtain ⟨t, h, hn⟩ := not_backing_of_claimObs claimInstant_obs
  exact ⟨claimInstantBefore, t, claimInstantBefore_wiring, claimInstantBefore_refines,
    claimInstantBefore_backing, by decide +kernel, h, hn⟩

/-! ### B3 refuted, conjunct by conjunct -/

theorem backingRequest_false : ¬ Pending.BackingRequestUnpremised := by
  intro h
  unfold Pending.BackingRequestUnpremised at h
  obtain ⟨s, t, v, hw, hr, hk, hb, hs, hn⟩ := request_base_false
  exact hn (h.1 hw hr hk hb hs)

theorem backingRequest_keyring_false : ¬ Pending.BackingRequestUnpremised := by
  intro h
  unfold Pending.BackingRequestUnpremised at h
  obtain ⟨s, t, v, hw, hr, hb, hs, hn⟩ := request_keyring_false
  exact hn (h.2.1 hw hr hb hs)

theorem backingRequest_claim_false : ¬ Pending.BackingRequestUnpremised := by
  intro h
  unfold Pending.BackingRequestUnpremised at h
  obtain ⟨s, t, hw, hr, hb, -, hs, hn⟩ := claim_false
  exact hn (h.2.2.1 hw hr hb hs)

theorem backingRequest_claimInstant_false : ¬ Pending.BackingRequestUnpremised := by
  intro h
  unfold Pending.BackingRequestUnpremised at h
  obtain ⟨s, t, hw, hr, hb, -, hs, hn⟩ := claimInstant_false
  exact hn (h.2.2.2 hw hr hb hs)

end ParetoCreditVault.Audit.Verity.Source.BackingShardRequest
