import ParetoCreditVault.Audit.Verity.Source.Steps.Apr0Frame
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Values
import ParetoCreditVault.Audit.Spec.Predicates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
M8: APR0 accounting on the merged generated-step summaries.
All account reads use the mapChain channel, never a hashed-slot surrogate.
The epoch tests below are branch conditions, not deployment assumptions.
-/
namespace ParetoCreditVault.Audit.Verity.Source.Apr0Full
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps

abbrev principal (s : ContractState) (u : Address) := s.readMapChain 219 [u.toNat] 0
abbrev requestEpoch (s : ContractState) (u : Address) := s.readMapChain 219 [u.toNat] 1
abbrev settledPrincipal (s : ContractState) (u : Address) := s.readMapChain 219 [u.toNat] 2
abbrev settledInterest (s : ContractState) (u : Address) := s.readMapChain 219 [u.toNat] 3
abbrev epoch (s : ContractState) := s.readSlot 216
abbrev interest (s : ContractState) (u : Address) :=
  EVM.Uint256.div (EVM.Uint256.mul (principal s u)
    (s.readMapUint 220 (requestEpoch s u))) 1000000000000000000

/-- A past-epoch principal is cleared by settlement, including when its rate is zero. -/
theorem settlement_clears (s : ContractState) (u : Address)
    (hp : principal s u ≠ 0) (he : ¬ requestEpoch s u ≥ epoch s) :
    principal (apr0SettledState s u) u = 0 ∧
    requestEpoch (apr0SettledState s u) u = 0 := by
  simp [apr0SettledState, principal, requestEpoch, epoch, hp, he]

/-- A principal still in the current or a future epoch is not credited. -/
theorem settlement_waits (s : ContractState) (u : Address)
    (he : requestEpoch s u ≥ epoch s) : apr0SettledState s u = s := by
  simp [apr0SettledState, requestEpoch, epoch] at he ⊢
  split <;> simp_all

/-- A cleared principal cannot be credited again by the settlement summary. -/
theorem settlement_empty (s : ContractState) (u : Address)
    (hp : principal s u = 0) : apr0SettledState s u = s := by
  simp [apr0SettledState, principal] at hp ⊢
  simp [hp]

/-- Settlement moves exactly the open word to the settled word (EVM addition). -/
theorem settlement_principal (s : ContractState) (u : Address)
    (hp : principal s u ≠ 0) (he : ¬ requestEpoch s u ≥ epoch s) :
    settledPrincipal (apr0SettledState s u) u =
      EVM.Uint256.add (settledPrincipal s u) (principal s u) := by
  simp [apr0SettledState, principal, requestEpoch, epoch, settledPrincipal, hp, he]
  split <;> simp

/-- The only interest source is the rate indexed by this account's request epoch. -/
theorem settlement_interest (s : ContractState) (u : Address)
    (hp : principal s u ≠ 0) (he : ¬ requestEpoch s u ≥ epoch s) :
    settledInterest (apr0SettledState s u) u =
      if s.readMapUint 220 (requestEpoch s u) != 0 then
        EVM.Uint256.add (settledInterest s u) (interest s u)
      else settledInterest s u := by
  simp [apr0SettledState, principal, requestEpoch, epoch, settledInterest, interest, hp, he]
  split <;> simp

/-- In particular the investigation at L571 is safe for old principal:
settlement clears it before the request tests whether to stamp the epoch. -/
theorem old_request_restamps (s : ContractState) (u : Address) (amount : Uint256)
    (he : ¬ requestEpoch s u ≥ epoch s) :
    requestEpoch (apr0RequestState s amount u) u = epoch s := by
  by_cases hp : principal s u = 0
  · simp [apr0RequestState, apr0SettledState, principal, requestEpoch, epoch, hp]
  · have hc := settlement_clears s u hp he
    simp only [apr0RequestState]
    simp [principal, requestEpoch] at hc
    simp [hc, apr0SettledState, principal, requestEpoch, epoch, hp, he]
    split <;> simp


/-- Generated settlement instantiated with the independent specification.
This is the EVM credited share; the bound by realized Nat allocation is a
separate rounding obligation, not smuggled into this theorem. -/
theorem generated_settlement_once (s t : ContractState) (u : Address)
    (hcall : IdleCreditVault._settleApr0 u s = .success () t)
    (hp : principal s u ≠ 0) (he : ¬ requestEpoch s u ≥ epoch s)
    (hsp : settledPrincipal s u = 0) (hsi : settledInterest s u = 0) :
    ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
      (principal s u).val (settledPrincipal t u).val (settledInterest t u).val
      (if s.readMapUint 220 (requestEpoch s u) != 0 then (interest s u).val else 0)
      ∧ principal t u = 0 ∧ requestEpoch t u = 0 := by
  obtain rfl := settleApr0_success u hcall
  have hprincipal := settlement_principal s u hp he
  have hinterest := settlement_interest s u hp he
  have hz (a : Uint256) : EVM.Uint256.add 0 a = a := Core.Uint256.zero_add a
  simp only [hsp, hz] at hprincipal
  simp only [hsi, hz] at hinterest
  refine ⟨⟨congrArg Core.Uint256.val hprincipal, ?_⟩, settlement_clears s u hp he⟩
  rw [hinterest]
  split <;> simp

/-- Positive realized interest and a past request on the mapChain channel. -/
def settlementWitnessState : ContractState :=
  let s := Verity.defaultState.writeSlot 216 2
  let s := s.writeMapChain 219 [9] 0 100
  let s := s.writeMapChain 219 [9] 1 1
  s.writeMapUint 220 1 100000000000000000

def settlementWitnessCheck : Bool :=
  match IdleCreditVault._settleApr0 (9 : Address) settlementWitnessState with
  | .success _ t => decide (settledPrincipal t 9 = 100 ∧ settledInterest t 9 = 10 ∧
      principal t 9 = 0 ∧ requestEpoch t 9 = 0)
  | .revert _ _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- Kernel evaluation of a generated call with positive APR0 interest. -/
theorem settlementWitnessCheck_true : settlementWitnessCheck = true := by decide +kernel

/-- Non-vacuity: every hypothesis of generated_settlement_once holds. -/
theorem generated_settlement_once_witness :
    ∃ t, IdleCreditVault._settleApr0 (9 : Address) settlementWitnessState = .success () t ∧
      principal settlementWitnessState 9 ≠ 0 ∧
      ¬ requestEpoch settlementWitnessState 9 ≥ epoch settlementWitnessState ∧
      settledPrincipal settlementWitnessState 9 = 0 ∧
      settledInterest settlementWitnessState 9 = 0 := by
  have h := settlementWitnessCheck_true
  unfold settlementWitnessCheck at h
  cases hr : IdleCreditVault._settleApr0 (9 : Address) settlementWitnessState with
  | success v t =>
    cases v
    exact ⟨t, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | «revert» msg t => simp [hr] at h


open scoped BigOperators
/-- All addresses, exactly once, with no participant list or hash-injectivity premise. -/
abbrev AddressIndex := Fin (2 ^ 160)

/-- Open principal of the specified epoch on the generated mapChain channel.
This definition does not assert equality with the stored epoch bucket. -/
noncomputable def epochPrincipalSum (s : ContractState) (e : Uint256) : Nat :=
  ∑ a : AddressIndex,
    if requestEpoch s (Core.Address.ofNat a.val) = e then
      (principal s (Core.Address.ofNat a.val)).val else 0

/-- The mathematical rounded sum over the same full domain. Connecting this
Nat expression to EVM multiplication requires the explicit arithmetic bounds. -/
noncomputable def epochInterestSum (s : ContractState) (e : Uint256) (rate : Nat) : Nat :=
  ∑ a : AddressIndex,
    (if requestEpoch s (Core.Address.ofNat a.val) = e then
      (principal s (Core.Address.ofNat a.val)).val else 0) * rate / 1000000000000000000

/-- Two-stage rounding never spends more than the allocation when the
rate denominator is the actual full-domain principal sum. No stored-bucket
consistency or deployment invariant is assumed by this arithmetic result. -/
theorem full_domain_rounding (s : ContractState) (e : Uint256) (allocation : Nat) :
    epochInterestSum s e (allocation * 1000000000000000000 / epochPrincipalSum s e)
      ≤ allocation := by
  classical
  let p : AddressIndex → Nat := fun a =>
    if requestEpoch s (Core.Address.ofNat a.val) = e then
      (principal s (Core.Address.ofNat a.val)).val else 0
  let P := ∑ a, p a
  let R := allocation * 1000000000000000000 / P
  change (∑ a, p a * R / 1000000000000000000) ≤ allocation
  have hsum : (∑ a, p a * R / 1000000000000000000) * 1000000000000000000 ≤ P * R := by
    rw [Finset.sum_mul]
    calc
      (∑ a, p a * R / 1000000000000000000 * 1000000000000000000)
          ≤ ∑ a, p a * R := Finset.sum_le_sum (fun a _ => Nat.div_mul_le_self _ _)
      _ = P * R := (Finset.sum_mul _ _ _).symm
  have hr : P * R ≤ allocation * 1000000000000000000 := by
    simpa [R, Nat.mul_comm] using Nat.div_mul_le_self (allocation * 1000000000000000000) P
  have h := hsum.trans hr
  omega

/-- Residue is nonnegative and accounts for every unit not individually credited. -/
theorem full_domain_residue (s : ContractState) (e : Uint256) (allocation : Nat) :
    let credited := epochInterestSum s e
      (allocation * 1000000000000000000 / epochPrincipalSum s e)
    credited + (allocation - credited) = allocation := by
  dsimp only
  exact Nat.add_sub_of_le (full_domain_rounding s e allocation)

end ParetoCreditVault.Audit.Verity.Source.Apr0Full
