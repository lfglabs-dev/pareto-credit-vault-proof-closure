import ParetoCreditVault.Audit.Verity.Source.Steps.Apr0Frame
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Values
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Ready
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCashFinalValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintFinalValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopModeStages
import ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness
import ParetoCreditVault.Audit.Verity.Source.Steps.Claims
import ParetoCreditVault.Audit.Spec.Predicates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

/-- Close `a = b` with `Eq.refl a`, leaving the definitional check to the kernel. -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, lhs, _) := (← g.getType).eq? | throwError "kernel_rfl: goal is not an equality"
  g.assign (← Lean.Meta.mkEqRefl lhs)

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



/-- Non-restamping in the current epoch preserves the correct stamp. -/
theorem current_request_keeps_epoch (s : ContractState) (u : Address) (amount : Uint256)
    (he : requestEpoch s u = epoch s) :
    requestEpoch (apr0RequestState s amount u) u = epoch s := by
  have hw := settlement_waits s u (by rw [he]; change (epoch s).val ≥ (epoch s).val; omega)
  simp [apr0RequestState, hw, requestEpoch, epoch]
  split <;> simp_all [requestEpoch, epoch]

/-- No request whose original stamp is not in the future inherits an old epoch.
The premise is a branch classification, not an assumed reachable-state invariant. -/
theorem request_epoch_safe (s : ContractState) (u : Address) (amount : Uint256)
    (he : requestEpoch s u ≤ epoch s) :
    requestEpoch (apr0RequestState s amount u) u = epoch s := by
  by_cases h : requestEpoch s u ≥ epoch s
  · exact current_request_keeps_epoch s u amount (Core.Uint256.ext (by
      change (requestEpoch s u).val ≤ (epoch s).val at he
      change (requestEpoch s u).val ≥ (epoch s).val at h
      omega))
  · exact old_request_restamps s u amount h

/-- An arbitrary successful generated request respects the same classification. -/
theorem generated_request_epoch_safe {s t : ContractState} {u : Address} {amount : Uint256}
    (he : requestEpoch s u ≤ epoch s)
    (hcall : IdleCreditVault._requestWithdrawApr0 amount u s = .success () t) :
    requestEpoch t u = epoch s := by
  obtain rfl := requestWithdrawApr0_success amount u hcall
  exact request_epoch_safe s u amount he

/-- Once past-epoch principal has been cleared, a second successful settlement
cannot change any state channel, including settled interest. -/
theorem generated_second_settlement_no_credit {s t v : ContractState} {u : Address}
    (hp : principal s u ≠ 0) (he : ¬ requestEpoch s u ≥ epoch s)
    (hfirst : IdleCreditVault._settleApr0 u s = .success () t)
    (hsecond : IdleCreditVault._settleApr0 u t = .success () v) : v = t := by
  have ht := settleApr0_success u hfirst
  have hz : principal t u = 0 := by rw [ht]; exact (settlement_clears s u hp he).1
  exact (settleApr0_success u hsecond).trans (settlement_empty t u hz)

/-- Preparation clears the epoch bucket on every summarized allocation branch. -/
theorem preparation_bucket_cleared (s : ContractState) (cdo strat tok : Address) (realized : Uint256) :
    (apr0PreparationState s cdo strat tok realized).readSlot 218 = 0 := by
  unfold apr0PreparationState apr0AllocationState
  exact apr0CommitState_principal _ _ _

/-- Successful generated APR0 preparation closes the nonempty epoch bucket. -/
theorem generated_preparation_closes {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {cdo strat tok : Address} {realized : Uint256} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hC : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hP : s.readSlot IdleCreditVault.apr0TotalPrincipal.slot ≠ 0)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot Cdo.IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot Cdo.IdleCDOEpochVariant.token.slot = tok)
    (hcall : IdleCreditVault.prepareStopEpochWithApr0 ctx realized s = .success result t) :
    t.readSlot 218 = 0 := by
  have h := (apr0Prepare_principal_success href hne hC hP hcs hct hst hST hTok hcall).2
  rw [stopJrnl_readSlot h]
  exact preparation_bucket_cleared s cdo strat tok realized

/-- Preparing again with an empty bucket never rewrites any epoch rate. -/
theorem generated_empty_preparation_preserves_rates {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {cdo strat tok : Address} {realized : Uint256} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hC : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hP : s.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0)
    (hcall : IdleCreditVault.prepareStopEpochWithApr0 ctx realized s = .success result t) :
    ∀ e, t.readMapUint 220 e = s.readMapUint 220 e := by
  have h := (stopPrepare_principal0_success href hne hC hP hcall).2
  obtain ⟨e, c, r, ht⟩ := h.exists'
  rw [ht]
  intro ep
  rfl

/-- Recording a new request after open principal has been cleared preserves
both settled words; it never re-adds the cleared principal or interest. -/
theorem request_preserves_settled_when_empty (s : ContractState) (u : Address) (amount : Uint256)
    (hp : principal s u = 0) :
    settledPrincipal (apr0RequestState s amount u) u = settledPrincipal s u ∧
    settledInterest (apr0RequestState s amount u) u = settledInterest s u := by
  have hs := settlement_empty s u hp
  simp [apr0RequestState, hs, hp, principal, settledPrincipal, settledInterest]

/-- A successful later request cannot credit the original principal again,
even though it opens new principal for the current epoch. -/
theorem generated_later_request_no_double_credit {s t v : ContractState} {u : Address} {amount : Uint256}
    (hp : principal s u ≠ 0) (he : ¬ requestEpoch s u ≥ epoch s)
    (hfirst : IdleCreditVault._settleApr0 u s = .success () t)
    (hrequest : IdleCreditVault._requestWithdrawApr0 amount u t = .success () v) :
    settledPrincipal v u = settledPrincipal t u ∧ settledInterest v u = settledInterest t u := by
  have ht := settleApr0_success u hfirst
  have hz : principal t u = 0 := by rw [ht]; exact (settlement_clears s u hp he).1
  obtain rfl := requestWithdrawApr0_success amount u hrequest
  exact request_preserves_settled_when_empty t u amount hz

/-- Interest is paid without being part of the strategy receipt burn. -/
theorem funded_amount_ne_burn (s : ContractState) (u : Address)
    (hi : fundedInterest s u ≠ 0) : fundedAmount s u ≠ fundedBurn s u := by
  intro h
  have hc : fundedInterest s u + fundedBurn s u = 0 + fundedBurn s u := by
    simpa only [fundedAmount, Core.Uint256.add_comm, Core.Uint256.zero_add] using h
  exact hi (Core.Uint256.add_right_cancel hc)

/-- Generated successful funded claim pays the APR0 interest separately from
its principal receipt burn, on every successful state with positive interest. -/
theorem generated_claim_basis_distinct {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {u : Address} {amount : Uint256}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hi : fundedInterest s u ≠ 0)
    (hcall : IdleCreditVault._claimFundedWithdrawRequest ctx u s = .success amount t) :
    amount = fundedBurn s u + fundedInterest s u ∧ amount ≠ fundedBurn s u := by
  have ha := (_claimFundedWithdrawRequest_world hSU hcall).1
  exact ⟨ha, ha ▸ funded_amount_ne_burn s u hi⟩

/-- A request for one address leaves every account word of any other
address unchanged, on mapChain itself; no hash-injectivity premise is used. -/
theorem request_other_account_frame (s : ContractState) (amount : Uint256)
    (u other : Address) (offset : Nat) (hne : u ≠ other) :
    (apr0RequestState s amount u).readMapChain 219 [other.toNat] offset =
      s.readMapChain 219 [other.toNat] offset := by
  change (apr0RequestState s amount u).storageWords (.mapChain 219 [other.toNat] offset) = _
  apply apr0RequestState_frame
  · simp
  all_goals
    intro hk
    have hn : other.toNat = u.toNat := by
      have hh := congrArg (fun k => match k with
        | StorageKey.mapChain _ keys _ => keys.headD 0
        | _ => 0) hk
      simpa using hh
    exact hne (Core.Address.ext hn.symm)

/-- Successful generated later requests by other users cannot credit this
account or alter its epoch stamp. -/
theorem generated_other_request_preserves_account {s t : ContractState} {amount : Uint256}
    {u other : Address} (hne : u ≠ other)
    (hcall : IdleCreditVault._requestWithdrawApr0 amount u s = .success () t) :
    ∀ offset, t.readMapChain 219 [other.toNat] offset = s.readMapChain 219 [other.toNat] offset := by
  obtain rfl := requestWithdrawApr0_success amount u hcall
  intro offset
  exact request_other_account_frame s amount u other offset hne

/-- Clearing open principal makes settlement a no-op in every epoch,
regardless of later epoch rates or their values. -/
theorem generated_empty_settlement_no_credit {s t : ContractState} {u : Address}
    (hp : principal s u = 0)
    (hcall : IdleCreditVault._settleApr0 u s = .success () t) : t = s :=
  (settleApr0_success u hcall).trans (settlement_empty s u hp)

/-- EVM multiplication and division cannot increase the corresponding Nat product/quotient. -/
theorem evm_mul_value_le (a b : Uint256) : (EVM.Uint256.mul a b).val ≤ a.val * b.val := by
  exact Nat.mod_le _ _

theorem evm_div_value_le (a b : Uint256) : (EVM.Uint256.div a b).val ≤ a.val / b.val := by
  by_cases hb : b.val = 0
  · simp [EVM.Uint256.div, Core.Uint256.div, hb]
  · change (if b.val = 0 then Core.Uint256.ofNat 0 else Core.Uint256.ofNat (a.val / b.val)).val ≤ _
    rw [if_neg hb]
    exact Nat.mod_le _ _

theorem evm_single_principal_share (p net : Uint256) :
    (EVM.Uint256.div (EVM.Uint256.mul p
      (EVM.Uint256.div (EVM.Uint256.mul net 1000000000000000000) p)) 1000000000000000000).val ≤ net.val := by
  let C : Uint256 := 1000000000000000000
  let R := EVM.Uint256.div (EVM.Uint256.mul net C) p
  let I := EVM.Uint256.div (EVM.Uint256.mul p R) C
  change I.val ≤ net.val
  have hi : I.val * C.val ≤ p.val * R.val := calc
    I.val * C.val ≤ ((EVM.Uint256.mul p R).val / C.val) * C.val :=
      Nat.mul_le_mul_right _ (evm_div_value_le _ _)
    _ ≤ (EVM.Uint256.mul p R).val := Nat.div_mul_le_self _ _
    _ ≤ p.val * R.val := evm_mul_value_le _ _
  have hr : p.val * R.val ≤ net.val * C.val := calc
    p.val * R.val = R.val * p.val := Nat.mul_comm _ _
    _ ≤ ((EVM.Uint256.mul net C).val / p.val) * p.val :=
      Nat.mul_le_mul_right _ (evm_div_value_le _ _)
    _ ≤ (EVM.Uint256.mul net C).val := Nat.div_mul_le_self _ _
    _ ≤ net.val * C.val := evm_mul_value_le _ _
  have h := hi.trans hr
  have hc : C.val = 1000000000000000000 := by decide +kernel
  rw [hc] at h
  omega
/-- For a positive allocation and a single-principal bucket, the rate in the
merged commit state credits at most that allocation, even with modular arithmetic. -/
theorem committed_single_principal_bound (s : ContractState) (p net : Uint256)
    (hnet : net ≠ 0) :
    (EVM.Uint256.div (EVM.Uint256.mul p
      ((apr0CommitState s p net).readMapUint 220 (epoch s))) 1000000000000000000).val ≤ net.val := by
  have hr := apr0CommitState_rate s p net
  change (apr0CommitState s p net).readMapUint 220 (epoch s) =
    (if net != 0 then EVM.Uint256.div (EVM.Uint256.mul net 1000000000000000000) p
      else s.readMapUint 220 (epoch s)) at hr
  rw [hr]
  simp only [bne_iff_ne]
  split
  · exact evm_single_principal_share p net
  · rename_i hz
    exact False.elim (hz hnet)

open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.StepsCdo (stratTok)

/-- Borrower funding cannot touch a strategy scalar, even across the token hop. -/
theorem funding_strategy_slot (s : ContractState) (strat src dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ strat) (n : Nat) :
    strategySlot (underlyingsFromState s src dst amount) strat n = strategySlot s strat n := by
  unfold underlyingsFromState strategySlot
  split
  · rfl
  · apply hopEffect_sw (.contractSlot strat.toNat n)
      (by simp [OwnAlias, natne hne.symm]) trivial
    by_cases hc : strat.toNat = (s.readAddrSlot tokenAddrSlot).toNat
    all_goals simp only [toInner, hc, if_true, if_false]
    all_goals apply erc20TransferFromState_sw <;> simp

/-- The token funding hop also preserves all strategy epoch rates. -/
theorem funding_strategy_rate (s : ContractState) (strat src dst : Address) (amount ep : Uint256)
    (hne : s.thisAddress ≠ strat) :
    strategyRate (underlyingsFromState s src dst amount) strat ep = strategyRate s strat ep := by
  unfold underlyingsFromState strategyRate
  split
  · rfl
  · apply hopEffect_sw (.scoped strat.toNat (.mapUint IdleCreditVault.apr0RateByEpoch.slot ep))
      (by simp [OwnAlias, natne hne.symm]) (by simp [HopKey, StorageKey.isPlainNonSlot])
    by_cases hc : strat.toNat = (s.readAddrSlot tokenAddrSlot).toNat
    all_goals simp only [toInner, hc, if_true, if_false]
    all_goals apply erc20TransferFromState_sw <;> simp

/-- APR0 preparation has closed the bucket before accrual and borrower funding. -/
theorem apr0_prefix_bucket (s : ContractState) (strat tok : Address) :
    strategySlot (stopApr0PrefixState s strat tok) strat 218 = 0 := by
  unfold stopApr0PrefixState stopAccrualState managementAccruedState
  simp only [writeSlot_strategySlot]
  unfold stopApr0PreparationState stopPrepareApr0HopState
  rw [hop_strategySlot]
  exact preparation_bucket_cleared _ _ _ _ _

/-- Accrual preserves the rate written during APR0 preparation. -/
theorem apr0_prefix_rate (s : ContractState) (strat tok : Address) (ep : Uint256) :
    strategyRate (stopApr0PrefixState s strat tok) strat ep =
    strategyRate (stopApr0PreparationState s strat tok) strat ep := by
  unfold stopApr0PrefixState stopAccrualState managementAccruedState
  simp only [writeSlot_strategyRate]

/-- The final APR0 cash state keeps the closed bucket and the preparation's
request-epoch rate, using PR #18's generated final-state value corollary. -/
theorem generated_cash_stop_final_apr0 {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopApr0CashPullReady ctx s strat tok)
    (hcall : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :
    strategySlot t strat 218 = 0 ∧
    strategyRate t strat (strategySlot s strat 216) =
      strategyRate (stopApr0PreparationState s strat tok) strat (strategySlot s strat 216) := by
  have h := (stopEpoch_apr0_cash_values href hI hST hC hUT hP hM hReady hcall).2
  dsimp only [CashStrategyEndValues] at h
  have hn : (stopApr0PrefixState s strat tok).thisAddress ≠ strat := by
    rw [(keep_stopApr0Prefix hI).this_eq]
    exact hI.base.this_ne_strat
  have hslot (amount : Uint256) :
      strategySlot (stopPullState (stopApr0PrefixState s strat tok) strat amount) strat 218 = 0 := by
    unfold stopPullState
    dsimp only
    change strategySlot (underlyingsFromState _ _ _ amount) strat 218 = 0
    rw [funding_strategy_slot _ _ _ _ _ (by exact hn)]
    exact apr0_prefix_bucket s strat tok
  have hrate (amount ep : Uint256) :
      strategyRate (stopPullState (stopApr0PrefixState s strat tok) strat amount) strat ep =
      strategyRate (stopApr0PreparationState s strat tok) strat ep := by
    unfold stopPullState
    dsimp only
    change strategyRate (underlyingsFromState _ _ _ amount) strat ep = _
    rw [funding_strategy_rate _ _ _ _ _ _ (by exact hn)]
    exact apr0_prefix_rate s strat tok ep
  exact ⟨h.2.2.2.1.trans (hslot _), h.2.2.2.2.trans (hrate _ _)⟩

/-- The final APR0 minted state keeps the closed bucket and the preparation's
request-epoch rate, using PR #18's generated final-state value corollary. -/
theorem generated_minted_stop_final_apr0 {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopApr0MintPullReady ctx s strat tok)
    (hcall : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :
    strategySlot t strat 218 = 0 ∧
    strategyRate t strat (strategySlot s strat 216) =
      strategyRate (stopApr0PreparationState s strat tok) strat (strategySlot s strat 216) := by
  have h := stopEpoch_apr0_minted_values href hI hST hC hUT hP hM hReady hcall
  dsimp only [MintEndValues] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hBucket, hRate⟩
  have hn : (stopApr0PrefixState s strat tok).thisAddress ≠ strat := by
    rw [(keep_stopApr0Prefix hI).this_eq]
    exact hI.base.this_ne_strat
  have hslot (amount : Uint256) :
      strategySlot (stopPullState (stopApr0PrefixState s strat tok) strat amount) strat 218 = 0 := by
    unfold stopPullState
    dsimp only
    change strategySlot (underlyingsFromState _ _ _ amount) strat 218 = 0
    rw [funding_strategy_slot _ _ _ _ _ (by exact hn)]
    exact apr0_prefix_bucket s strat tok
  have hrate (amount ep : Uint256) :
      strategyRate (stopPullState (stopApr0PrefixState s strat tok) strat amount) strat ep =
      strategyRate (stopApr0PreparationState s strat tok) strat ep := by
    unfold stopPullState
    dsimp only
    change strategyRate (underlyingsFromState _ _ _ amount) strat ep = _
    rw [funding_strategy_rate _ _ _ _ _ _ (by exact hn)]
    exact apr0_prefix_rate s strat tok ep
  exact ⟨hBucket.trans (hslot _), hRate.trans (hrate _ _)⟩

namespace Episode
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
open ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness (word)

abbrev ctx := Links.paretoCtx cdoAddr stratAddr tokAddr
/-- A wired closed epoch with initialized recovery, receipts and borrower
funding. The adjustment realizes 100 interest while strategy APR is zero. -/
def initial : ContractState :=
  let s := { stopState with blockTimestamp := 1 }
  let s := s.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0
  let s := s.writeSlot IdleCDOEpochVariant._paused.slot 0
  let s := s.writeSlot IdleCDOEpochVariant.epochDuration.slot 10
  let s := s.writeSlot IdleCDOEpochVariant.interestForOverUnderPerformance.slot 100
  let s := Links.writeScopedAddr s stratAddr IdleCreditVault.borrower.slot (10 : Address)
  let s := s.writeContractSlot stratAddr.toNat IdleCreditVault.epochNumber.slot 1
  let s := s.writeContractSlot stratAddr.toNat IdleCreditVault.defaultRecoveryInitialized.slot 1
  let s := s.writeContractSlot stratAddr.toNat IdleCreditVault._totalSupply.slot 100
  let s := word s (.scoped stratAddr.toNat (.map 101 cdoAddr)) 100
  let s := word s (.scoped tokAddr.toNat (.map 0 (10 : Address))) 1000
  let s := word s (.scoped tokAddr.toNat (.map2 1 (10 : Address) cdoAddr)) 1000
  word s (.scoped tokAddr.toNat (.map2 1 cdoAddr stratAddr)) 1000

/-- Environment time step (A8); it modifies no contract storage. -/
def tick (s : ContractState) (time : Uint256) : ContractState :=
  {s with blockTimestamp := time}

def started := runStagePost (IdleCDOEpochVariant.startEpoch ctx) initial
def beforeRequest := tick started 2
def requested := runStagePost
  (IdleCDOEpochVariant._strategyRequestWithdraw ctx stratAddr 100 (9 : Address) 100) beforeRequest
def beforeStop := tick requested 12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem start_check : runStageCheck (IdleCDOEpochVariant.startEpoch ctx) () initial = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem request_check : runStageCheck
    (IdleCDOEpochVariant._strategyRequestWithdraw ctx stratAddr 100 (9 : Address) 100)
    () beforeRequest = true := by decide +kernel


set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false

def entry := runStagePost stopNormalEntry beforeStop
def preparation := runStagePost (stopNormalPreparation ctx stratAddr) entry
def accrual := runStagePost (stopNormalAccrual ctx stratAddr 10 10) preparation
def pulled := runStagePost (stopNormalPull ctx 10 190) accrual
def settlement := runStagePost (stopCashSettlement ctx stratAddr 190 10 10) pulled
def net := runStagePost (stopCashNet 10 10 0) settlement
def finished := runStagePost (stopCashFinish ctx 0 stratAddr 10 0 10 0) net

theorem entry_check : runStageCheck stopNormalEntry stratAddr beforeStop = true := by decide +kernel
theorem preparation_check : runStageCheck (stopNormalPreparation ctx stratAddr)
    (⟨0, 10, 10, 190, false⟩ : StopPreparationPacket) entry = true := by decide +kernel
theorem accrual_check : runStageCheck (stopNormalAccrual ctx stratAddr 10 10) (190, 0) preparation = true := by decide +kernel
theorem pull_check : runStageCheck (stopNormalPull ctx 10 190) () accrual = true := by decide +kernel
theorem settlement_check : runStageCheck (stopCashSettlement ctx stratAddr 190 10 10) 0 pulled = true := by decide +kernel
theorem net_check : runStageCheck (stopCashNet 10 10 0) (10, 0) settlement = true := by decide +kernel
theorem finish_check : runStageCheck (stopCashFinish ctx 0 stratAddr 10 0 10 0) () net = true := by decide +kernel

theorem stop_performance_fee_basis :
    pulled.readSlot IdleCDOEpochVariant.fee.slot = 10000 ∧
    pulled.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot = 10 ∧
    pulled.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot = 10 ∧
    pulled.readSlot IdleCDOEpochVariant.unclaimedFees.slot =
      pulled.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot ∧
    runStageCheck (IdleCDOEpochVariant._performanceFee
      (pulled.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot -
        pulled.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (pulled.readSlot IdleCDOEpochVariant.unclaimedFees.slot -
        pulled.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot)) 0 pulled = true ∧
    runStageCheck (IdleCDOEpochVariant._performanceFee 100 0) 10 pulled = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

/-- Actual generated stop, factored using only the merged step equalities. -/
theorem stop_run : IdleCDOEpochVariant._stopEpoch ctx 0 0 0 beforeStop = .success () finished := by
  rw [stopEpoch_segments, stopS0_normal_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_normal_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 10, 10, 190, false⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_cash_factor]
  apply bindM_success.mpr
  refine ⟨(190, 0), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_pb0_of_pull accrual_pb0 (runStage_success pull_check)
  rw [stopS5_cash_settlement_factor]
  apply bindM_success.mpr
  refine ⟨0, settlement, runStage_success settlement_check, ?_⟩
  rw [stopS7_cash_factor]
  apply bindM_success.mpr
  exact ⟨(10, 0), net, runStage_success net_check, runStage_success finish_check⟩

def beforeSettle := finished.enterHop cdoAddr stratAddr
def settled := runStagePost (IdleCreditVault._settleApr0 (9 : Address)) beforeSettle

theorem settle_check : runStageCheck (IdleCreditVault._settleApr0 (9 : Address)) () beforeSettle = true := by decide +kernel

theorem episode_observations :
    initial.blockTimestamp = 1 ∧ started.blockTimestamp = 1 ∧
    beforeRequest.blockTimestamp = 2 ∧ beforeStop.blockTimestamp = 12 ∧
    principal beforeSettle 9 = 100 ∧ requestEpoch beforeSettle 9 = 1 ∧
    epoch beforeSettle = 2 ∧ beforeSettle.readSlot 218 = 0 ∧
    beforeSettle.readMapUint 220 1 = 900000000000000000 ∧
    settledPrincipal settled 9 = 100 ∧ settledInterest settled 9 = 90 ∧
    principal settled 9 = 0 ∧ requestEpoch settled 9 = 0 := by decide +kernel


def settledAgain := runStagePost (IdleCreditVault._settleApr0 (9 : Address)) settled

theorem second_settle_check : runStageCheck (IdleCreditVault._settleApr0 (9 : Address)) () settled = true := by decide +kernel

/-- Full time-advancing generated episode supplies every premise of the
repeated-settlement theorem, not just satisfiability of one isolated call. -/
theorem second_settlement_witness :
    principal beforeSettle 9 ≠ 0 ∧
    ¬ requestEpoch beforeSettle 9 ≥ epoch beforeSettle ∧
    IdleCreditVault._settleApr0 (9 : Address) beforeSettle = .success () settled ∧
    IdleCreditVault._settleApr0 (9 : Address) settled = .success () settledAgain :=
  ⟨by decide +kernel, by decide +kernel, runStage_success settle_check,
    runStage_success second_settle_check⟩

/-- Full generated episode also supplies every hypothesis of the request
helper theorem at the request's entered strategy coordinate. -/
def helperInput := beforeRequest.enterHop cdoAddr stratAddr
def helperOutput := runStagePost (IdleCreditVault._requestWithdrawApr0 100 (9 : Address)) helperInput

theorem request_helper_check : runStageCheck (IdleCreditVault._requestWithdrawApr0 100 (9 : Address)) () helperInput = true := by decide +kernel

theorem request_epoch_safe_witness :
    requestEpoch helperInput 9 ≤ epoch helperInput ∧
    IdleCreditVault._requestWithdrawApr0 100 (9 : Address) helperInput = .success () helperOutput :=
  ⟨by decide +kernel, runStage_success request_helper_check⟩


def claimed := runStagePost (IdleCreditVault._claimFundedWithdrawRequest ctx (9 : Address)) settled

theorem claim_check : runStageCheck (IdleCreditVault._claimFundedWithdrawRequest ctx (9 : Address)) 190 settled = true := by decide +kernel

theorem claim_basis_witness :
    settled.thisAddress.toNat ≠ (settled.readAddrSlot 204).toNat ∧
    fundedInterest settled (9 : Address) ≠ 0 ∧
    IdleCreditVault._claimFundedWithdrawRequest ctx (9 : Address) settled = .success 190 claimed :=
  ⟨by decide +kernel, by decide +kernel, runStage_success claim_check⟩

/-- A7 remediation at `440fe500bf`: `IdleCreditVault._setApr` (called by
`setAprs`) now checks `_cdoIsEpochRunning`, so a direct manager `setAprs 1 1`
call during the generated running epoch reverts with `"NotAllowed()"` and
`Contract.run` preserves `unscaledApr = 0` and the open APR0 bucket (`218 = 100`).
If `unscaledApr` were forged nonzero (`217 = 1`), `prepareStopEpochWithApr0`
also reverts as an independent second-line defense. -/
def managerInput : ContractState :=
  { (tick requested 3).enterHop cdoAddr stratAddr with sender := ownerAddr }

def midEpochSetAprsRevertsCheck : Bool :=
  match Contract.run (IdleCreditVault.setAprs ctx 1 1) managerInput with
  | .success _ _ => false
  | .revert msg t => decide (msg = "NotAllowed()" ∧ t.readSlot 218 = 100 ∧
      t.readSlot 217 = 0 ∧ principal t 9 = 100 ∧
      t.storageWords (.contractSlot cdoAddr.toNat 286) = 1)

theorem mid_epoch_setAprs_check : midEpochSetAprsRevertsCheck = true := by decide +kernel

def blockedPreparation : ContractState :=
  { managerInput.writeSlot IdleCreditVault.unscaledApr.slot 1 with sender := cdoAddr }

def preparationBlockedCheck : Bool :=
  match Contract.run (IdleCreditVault.prepareStopEpochWithApr0 ctx 0) blockedPreparation with
  | .success _ _ => false
  | .revert _ t => decide (t.readSlot 218 = 100 ∧ t.readSlot 217 = 1 ∧
      principal t 9 = 100 ∧ t.storageWords (.contractSlot cdoAddr.toNat 286) = 1)

/-- Kernel witness of the second-line preparation guard: if `unscaledApr ≠ 0`
while the APR0 bucket is open, preparation reverts and `Contract.run` restores
the open bucket; no settlement credit is produced. -/
theorem mid_epoch_setAprs_blocks_preparation : preparationBlockedCheck = true := by decide +kernel


def prepareInput := entry.enterHop cdoAddr stratAddr
def prepareOutput := runStagePost (IdleCreditVault.prepareStopEpochWithApr0 ctx 0) prepareInput

theorem prepare_check : runStageCheck (IdleCreditVault.prepareStopEpochWithApr0 ctx 0)
    (10, 10) prepareInput = true := by decide +kernel

/-- All ten premises of generated_preparation_closes hold in the full episode. -/
theorem preparation_closes_witness :
    RefinesPareto ctx cdoAddr stratAddr tokAddr ∧ prepareInput.thisAddress ≠ cdoAddr ∧
    prepareInput.readAddrSlot IdleCreditVault.idleCDO.slot = cdoAddr ∧
    prepareInput.readSlot IdleCreditVault.apr0TotalPrincipal.slot ≠ 0 ∧
    cdoAddr ≠ stratAddr ∧ cdoAddr ≠ tokAddr ∧ stratAddr ≠ tokAddr ∧
    (prepareInput.enterHop prepareInput.thisAddress cdoAddr).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    (prepareInput.enterHop prepareInput.thisAddress cdoAddr).readAddrSlot IdleCDOEpochVariant.token.slot = tokAddr ∧
    IdleCreditVault.prepareStopEpochWithApr0 ctx 0 prepareInput = .success (10, 10) prepareOutput :=
  ⟨pareto_refines cdoAddr stratAddr tokAddr, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, runStage_success prepare_check⟩

def emptyPrepareOutput := runStagePost (IdleCreditVault.prepareStopEpochWithApr0 ctx 0) beforeSettle

theorem empty_prepare_check : runStageCheck (IdleCreditVault.prepareStopEpochWithApr0 ctx 0)
    (0, 0) beforeSettle = true := by decide +kernel

theorem empty_preparation_witness :
    RefinesPareto ctx cdoAddr stratAddr tokAddr ∧ beforeSettle.thisAddress ≠ cdoAddr ∧
    beforeSettle.readAddrSlot IdleCreditVault.idleCDO.slot = cdoAddr ∧
    beforeSettle.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0 ∧
    IdleCreditVault.prepareStopEpochWithApr0 ctx 0 beforeSettle = .success (0, 0) emptyPrepareOutput :=
  ⟨pareto_refines cdoAddr stratAddr tokAddr, by decide +kernel, by decide +kernel,
    by decide +kernel, runStage_success empty_prepare_check⟩


def laterRequested := runStagePost (IdleCreditVault._requestWithdrawApr0 50 (9 : Address)) settled

theorem later_request_check : runStageCheck (IdleCreditVault._requestWithdrawApr0 50 (9 : Address)) () settled = true := by decide +kernel

theorem later_request_witness :
    principal beforeSettle 9 ≠ 0 ∧
    ¬ requestEpoch beforeSettle 9 ≥ epoch beforeSettle ∧
    IdleCreditVault._settleApr0 (9 : Address) beforeSettle = .success () settled ∧
    IdleCreditVault._requestWithdrawApr0 50 (9 : Address) settled = .success () laterRequested :=
  ⟨by decide +kernel, by decide +kernel, runStage_success settle_check,
    runStage_success later_request_check⟩

theorem later_request_observations :
    principal laterRequested 9 = 50 ∧ requestEpoch laterRequested 9 = 2 ∧
    settledPrincipal laterRequested 9 = 100 ∧ settledInterest laterRequested 9 = 90 := by decide +kernel


/-- Stop invariant and every wiring/scope component at the actual requested,
time-advanced input of the cash stop. -/
theorem cash_stopInv : StopInv stratAddr tokAddr aaAddr beforeStop where
  base := {
    strat_eq := by decide +kernel
    tok_eq := by decide +kernel
    this_ne_strat := by decide +kernel
    this_ne_tok := by decide +kernel
    tok_ne_strat := by decide +kernel
    wired := ⟨by decide +kernel, by decide +kernel⟩
    pb0 := by decide +kernel }
  aa_eq := by decide +kernel
  this_ne_aa := by decide +kernel
  aa_ne_strat := by decide +kernel

/-- The borrower pull is genuinely successful for every journal in the
summary premise; the responder runs the generated ERC20 transferFrom. -/
theorem pull_withJ (s : ContractState) (amount : Uint256) e c r :
    runStageCheck (Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx amount)) () (withJ s e c r) =
    runStageCheck (Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx amount)) () s := by
  simp (maxSteps := 1000000) [runStageCheck, Contract.selfCall, IdleCDOEpochVariant.getFundsFromBorrower,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._borrower,
    IdleCDOEpochVariant._strategyBorrower, IdleCDOEpochVariant._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom, withJ, Verity.bind, Verity.pure,
    Verity.msgSender, Verity.contractAddress,
    getStorageAddr, Contract.hopCallView,
    Tokens.ERC20.transferFrom, Tokens.ERC20._spendAllowance,
    Tokens.ERC20._approve, Tokens.ERC20._transfer,
    Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    Contracts.emit,
    Bind.bind, Pure.pure, Contracts.EventArg.toWord, List.mapM, List.mapM.loop,
    ContractState.readAddrSlot, ContractState.storageAddr,
    ContractState.enterHop, ContractState.switchSlotWorld,
    ContractState.withStorageWords]
  all_goals split_ifs <;> simp_all [Contract.selfCall, Verity.bind, Verity.pure, Verity.msgSender,
    getStorageAddr, Contract.hopCall, getMapping2, getMapping, setMapping, require,
    emitEvent, ContractState.readAddrSlot, ContractState.storageAddr,
    ContractState.enterHop, ContractState.exitHop, ContractState.switchSlotWorld,
    ContractState.withStorageWords, ContractState.storageMap, ContractState.storageMap2,
    ContractState.readMap, ContractState.writeMap, ContractState.readMap2]
  all_goals split_ifs <;> simp_all [Verity.bind, Verity.pure, setMapping2, require, emitEvent, ContractState.writeMap2]
  all_goals split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

theorem cash_pullReady : StopApr0CashPullReady ctx beforeStop stratAddr tokAddr := by
  intro e c r
  exact ⟨_, runStage_success (by rw [pull_withJ]; decide +kernel)⟩

theorem beforeStop_this : beforeStop.thisAddress = cdoAddr := by decide +kernel

theorem cash_refines : RefinesPareto ctx beforeStop.thisAddress stratAddr tokAddr := by
  rw [beforeStop_this]; exact pareto_refines cdoAddr stratAddr tokAddr

/-- Every premise of the final cash-stop theorem is met by the timed episode. -/
theorem cash_final_witness :
    RefinesPareto ctx beforeStop.thisAddress stratAddr tokAddr ∧
    StopInv stratAddr tokAddr aaAddr beforeStop ∧
    beforeStop.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    stratTok beforeStop stratAddr IdleCreditVault.idleCDO.slot = beforeStop.thisAddress ∧
    stratAddr ≠ stratTok beforeStop stratAddr IdleCreditVault.underlyingToken.slot ∧
    beforeStop.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 ∧
    beforeStop.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 ∧
    StopApr0CashPullReady ctx beforeStop stratAddr tokAddr ∧
    IdleCDOEpochVariant._stopEpoch ctx 0 0 0 beforeStop = .success () finished :=
  ⟨cash_refines, cash_stopInv, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    cash_pullReady, stop_run⟩

/-- Complete generated non-vacuity episode, with genuine increasing time
steps between start/request and request/stop. -/
theorem timed_trace :
    IdleCDOEpochVariant.startEpoch ctx initial = .success () started ∧
    started.blockTimestamp < beforeRequest.blockTimestamp ∧
    IdleCDOEpochVariant._strategyRequestWithdraw ctx stratAddr 100 (9 : Address) 100 beforeRequest = .success () requested ∧
    requested.blockTimestamp < beforeStop.blockTimestamp ∧
    IdleCDOEpochVariant._stopEpoch ctx 0 0 0 beforeStop = .success () finished ∧
    IdleCreditVault._settleApr0 (9 : Address) beforeSettle = .success () settled :=
  ⟨runStage_success start_check, by decide +kernel, runStage_success request_check,
    by decide +kernel, stop_run, runStage_success settle_check⟩


/-- The generated request for user 9 has a distinct, fully framed user 10. -/
theorem other_request_witness : (9 : Address) ≠ (10 : Address) ∧
    IdleCreditVault._requestWithdrawApr0 100 (9 : Address) helperInput = .success () helperOutput :=
  ⟨by decide +kernel, runStage_success request_helper_check⟩

end Episode

namespace MintEpisode
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
open ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness

abbrev ctx := Episode.ctx
def initial := (Episode.initial.writeSlot IdleCDOEpochVariant.isInterestMinted.slot 1).writeSlot IdleCDOEpochVariant.fee.slot 0
def started := runStagePost (IdleCDOEpochVariant.startEpoch ctx) initial
def beforeRequest := Episode.tick started 2
def requested := runStagePost (IdleCDOEpochVariant._strategyRequestWithdraw ctx stratAddr 50 (9 : Address) 50) beforeRequest
def beforeStop := Episode.tick requested 12
def entry := runStagePost stopNormalEntry beforeStop
def preparation := runStagePost (stopNormalPreparation ctx stratAddr) entry
def accrual := runStagePost (interest0Accrual ctx stratAddr 0 50 0) preparation
def pulled := runStagePost (stopNormalPull ctx 0 100) accrual
def funding := runStagePost (stopMintFunding ctx stratAddr 100 0 50) pulled
def accounting := runStagePost (stopMintAccounting ctx) funding
def netted := runStagePost (stopMintNet 50 0) accounting
def finished := runStagePost (stopFinishWithDeposit ctx 0 stratAddr 50 0 0 50 0) netted

theorem start_check : runStageCheck (IdleCDOEpochVariant.startEpoch ctx) () initial = true := by decide +kernel
theorem request_check : runStageCheck (IdleCDOEpochVariant._strategyRequestWithdraw ctx stratAddr 50 (9 : Address) 50) () beforeRequest = true := by decide +kernel
theorem entry_check : runStageCheck stopNormalEntry stratAddr beforeStop = true := by decide +kernel
theorem preparation_check : runStageCheck (stopNormalPreparation ctx stratAddr) (⟨0, 50, 0, 100, true⟩ : StopPreparationPacket) entry = true := by decide +kernel
theorem accrual_check : runStageCheck (interest0Accrual ctx stratAddr 0 50 0) (100, 0) preparation = true := by decide +kernel
theorem pulled_check : runStageCheck (stopNormalPull ctx 0 100) () accrual = true := by decide +kernel
theorem funding_check : runStageCheck (stopMintFunding ctx stratAddr 100 0 50) () pulled = true := by decide +kernel
theorem accounting_check : runStageCheck (stopMintAccounting ctx) 0 funding = true := by decide +kernel
theorem netted_check : runStageCheck (stopMintNet 50 0) 50 accounting = true := by decide +kernel
theorem finished_check : runStageCheck (stopFinishWithDeposit ctx 0 stratAddr 50 0 0 50 0) () netted = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

/-- Generated APR0 minted stop with a live active-interest strategy mint. -/
theorem stop_run : IdleCDOEpochVariant._stopEpoch ctx 0 0 0 beforeStop = .success () finished := by
  rw [stopEpoch_segments, stopS0_interest0_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_interest0_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 50, 0, 100, true⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_interest0_factor]
  apply bindM_success.mpr
  refine ⟨(100, 0), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_interest0_of_pull accrual_pb0 (runStage_success pulled_check)
  rw [stopS5_loss_minted_factor]
  apply bindM_success.mpr
  refine ⟨(), funding, runStage_success funding_check, ?_⟩
  rw [stopS6_loss_minted_factor]
  apply bindM_success.mpr
  refine ⟨0, accounting, runStage_success accounting_check, ?_⟩
  rw [stopS7_minted_factor]
  apply bindM_success.mpr
  exact ⟨50, netted, runStage_success netted_check, runStage_success finished_check⟩

def beforeSettle := finished.enterHop cdoAddr stratAddr
def settled := runStagePost (IdleCreditVault._settleApr0 (9 : Address)) beforeSettle

theorem settle_check : runStageCheck (IdleCreditVault._settleApr0 (9 : Address)) () beforeSettle = true := by decide +kernel

theorem stopInv : StopInv stratAddr tokAddr aaAddr beforeStop where
  base := {
    strat_eq := by decide +kernel
    tok_eq := by decide +kernel
    this_ne_strat := by decide +kernel
    this_ne_tok := by decide +kernel
    tok_ne_strat := by decide +kernel
    wired := ⟨by decide +kernel, by decide +kernel⟩
    pb0 := by decide +kernel }
  aa_eq := by decide +kernel
  this_ne_aa := by decide +kernel
  aa_ne_strat := by decide +kernel

theorem pullReady : StopApr0MintPullReady ctx beforeStop stratAddr tokAddr := by
  intro e c r
  exact ⟨_, runStage_success (by rw [Episode.pull_withJ]; decide +kernel)⟩

theorem beforeStop_this : beforeStop.thisAddress = cdoAddr := by decide +kernel

theorem refines : RefinesPareto ctx beforeStop.thisAddress stratAddr tokAddr := by
  rw [beforeStop_this]; exact pareto_refines cdoAddr stratAddr tokAddr

theorem final_witness :
    RefinesPareto ctx beforeStop.thisAddress stratAddr tokAddr ∧
    StopInv stratAddr tokAddr aaAddr beforeStop ∧
    beforeStop.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    stratTok beforeStop stratAddr IdleCreditVault.idleCDO.slot = beforeStop.thisAddress ∧
    stratAddr ≠ stratTok beforeStop stratAddr IdleCreditVault.underlyingToken.slot ∧
    beforeStop.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 ∧
    beforeStop.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0 ∧
    StopApr0MintPullReady ctx beforeStop stratAddr tokAddr ∧
    IdleCDOEpochVariant._stopEpoch ctx 0 0 0 beforeStop = .success () finished :=
  ⟨refines, stopInv, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    pullReady, stop_run⟩

theorem observations :
    initial.blockTimestamp = 1 ∧ beforeRequest.blockTimestamp = 2 ∧ beforeStop.blockTimestamp = 12 ∧
    strategySlot beforeStop stratAddr 218 = 50 ∧ strategySlot finished stratAddr 218 = 0 ∧
    strategySlot beforeStop stratAddr 103 = 100 ∧ strategySlot finished stratAddr 103 = 150 ∧
    strategyRate finished stratAddr 1 = 1000000000000000000 ∧
    settledPrincipal settled 9 = 50 ∧ settledInterest settled 9 = 50 ∧ principal settled 9 = 0 := by decide +kernel

theorem timed_trace :
    IdleCDOEpochVariant.startEpoch ctx initial = .success () started ∧
    started.blockTimestamp < beforeRequest.blockTimestamp ∧
    IdleCDOEpochVariant._strategyRequestWithdraw ctx stratAddr 50 (9 : Address) 50 beforeRequest = .success () requested ∧
    requested.blockTimestamp < beforeStop.blockTimestamp ∧
    IdleCDOEpochVariant._stopEpoch ctx 0 0 0 beforeStop = .success () finished ∧
    IdleCreditVault._settleApr0 (9 : Address) beforeSettle = .success () settled :=
  ⟨runStage_success start_check, by decide +kernel, runStage_success request_check,
    by decide +kernel, stop_run, runStage_success settle_check⟩

end MintEpisode

namespace LaterEpoch
open ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option Elab.async false
abbrev ctx := Episode.ctx

/-- Restore CDO coordinates after the first generated settlement, then
advance time to the second real start. -/
def initial := Episode.tick (Episode.finished.exitHop Episode.settled cdoAddr stratAddr) 13
def started := runStagePost (IdleCDOEpochVariant.startEpoch ctx) initial
def beforeRequest := Episode.tick started 14
def requested := runStagePost (IdleCDOEpochVariant._strategyRequestWithdraw ctx stratAddr 0 (10 : Address) 0) beforeRequest
def beforeStop := Episode.tick requested 24
def entry := runStagePost stopNormalEntry beforeStop
def preparation := runStagePost (stopNormalPreparation ctx stratAddr) entry
def accrual := runStagePost (stopNormalAccrual ctx stratAddr 0 0) preparation
def pulled := runStagePost (stopNormalPull ctx 0 0) accrual
def settlement := runStagePost (stopCashSettlement ctx stratAddr 0 0 0) pulled
def net := runStagePost (stopCashNet 0 0 0) settlement
def finished := runStagePost (stopCashFinish ctx 0 stratAddr 0 0 0 0) net

theorem start_check : runStageCheck (IdleCDOEpochVariant.startEpoch ctx) () initial = true := by decide +kernel
theorem request_check : runStageCheck (IdleCDOEpochVariant._strategyRequestWithdraw ctx stratAddr 0 (10 : Address) 0) () beforeRequest = true := by decide +kernel
theorem entry_check : runStageCheck stopNormalEntry stratAddr beforeStop = true := by decide +kernel
theorem preparation_check : runStageCheck (stopNormalPreparation ctx stratAddr) (⟨0, 0, 0, 0, false⟩ : StopPreparationPacket) entry = true := by decide +kernel
theorem accrual_check : runStageCheck (stopNormalAccrual ctx stratAddr 0 0) (0, 0) preparation = true := by decide +kernel
theorem pull_check : runStageCheck (stopNormalPull ctx 0 0) () accrual = true := by decide +kernel
theorem settlement_check : runStageCheck (stopCashSettlement ctx stratAddr 0 0 0) 0 pulled = true := by decide +kernel
theorem net_check : runStageCheck (stopCashNet 0 0 0) (0, 0) settlement = true := by decide +kernel
theorem finish_check : runStageCheck (stopCashFinish ctx 0 stratAddr 0 0 0 0) () net = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem stop_run : IdleCDOEpochVariant._stopEpoch ctx 0 0 0 beforeStop = .success () finished := by
  rw [stopEpoch_segments, stopS0_normal_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_normal_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 0, 0, 0, false⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_cash_factor]
  apply bindM_success.mpr
  refine ⟨(0, 0), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_pb0_of_pull accrual_pb0 (runStage_success pull_check)
  rw [stopS5_cash_settlement_factor]
  apply bindM_success.mpr
  refine ⟨0, settlement, runStage_success settlement_check, ?_⟩
  rw [stopS7_cash_factor]
  apply bindM_success.mpr
  exact ⟨(0, 0), net, runStage_success net_check, runStage_success finish_check⟩

def beforeSettle := finished.enterHop cdoAddr stratAddr
def settled := runStagePost (IdleCreditVault._settleApr0 (9 : Address)) beforeSettle

theorem settle_check : runStageCheck (IdleCreditVault._settleApr0 (9 : Address)) () beforeSettle = true := by decide +kernel

/-- Every premise of the arbitrary-epoch empty-settlement result holds
following a second actual epoch, not a direct storage write to epochNumber. -/
theorem no_credit_witness : principal beforeSettle 9 = 0 ∧
    IdleCreditVault._settleApr0 (9 : Address) beforeSettle = .success () settled :=
  ⟨by decide +kernel, runStage_success settle_check⟩

theorem observations :
    epoch beforeSettle = 3 ∧ beforeSettle.blockTimestamp = 24 ∧
    beforeSettle.readMapUint 220 1 = 900000000000000000 ∧
    settledPrincipal settled 9 = 100 ∧ settledInterest settled 9 = 90 ∧ principal settled 9 = 0 := by decide +kernel

theorem timed_trace :
    IdleCDOEpochVariant.startEpoch ctx initial = .success () started ∧
    started.blockTimestamp < beforeRequest.blockTimestamp ∧
    IdleCDOEpochVariant._strategyRequestWithdraw ctx stratAddr 0 (10 : Address) 0 beforeRequest = .success () requested ∧
    requested.blockTimestamp < beforeStop.blockTimestamp ∧
    IdleCDOEpochVariant._stopEpoch ctx 0 0 0 beforeStop = .success () finished ∧
    IdleCreditVault._settleApr0 (9 : Address) beforeSettle = .success () settled :=
  ⟨runStage_success start_check, by decide +kernel, runStage_success request_check,
    by decide +kernel, stop_run, runStage_success settle_check⟩

end LaterEpoch

namespace Episode
open ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness (runStage_success)
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option Elab.async false

/-- Every address has empty open APR0 principal at the generated started
state, not merely a chosen participant list. -/
theorem helperInput_empty (u : Address) : principal helperInput u = 0 := by kernel_rfl

theorem helperInput_stamp (u : Address) : requestEpoch helperInput u = 0 := by kernel_rfl

/-- Base case of current-epoch accounting: a first request after the actual
start, for any address and any Uint256 amount, has exactly one mapChain entry. -/
theorem first_helper_summary (amount : Uint256) (u : Address) :
    apr0RequestState helperInput amount u =
      ((helperInput.writeMapChain 219 [u.toNat] 1 1).writeMapChain 219 [u.toNat] 0 amount).writeSlot 218 amount := by
  have hz (a : Uint256) : EVM.Uint256.add 0 a = a := Core.Uint256.zero_add a
  have hp : helperInput.readMapChain 219 [u.toNat] 0 = 0 := helperInput_empty u
  have he : helperInput.readSlot 216 = 1 := by decide +kernel
  have ht : helperInput.readSlot 218 = 0 := by decide +kernel
  simp [apr0RequestState, settlement_empty helperInput u (helperInput_empty u), hp, he, ht, hz]

/-- Full-domain ghost accounting after that first request. Finset.univ ranges
over all 2^160 addresses; injectivity follows from Fin/Address extensionality. -/
theorem first_request_full_domain (amount : Uint256) (u : Address) :
    epochPrincipalSum (apr0RequestState helperInput amount u) 1 = amount.val := by
  classical
  let i : AddressIndex := ⟨u.toNat, u.isLt⟩
  have hi : Core.Address.ofNat i.val = u :=
    Core.Address.ext (Nat.mod_eq_of_lt u.isLt)
  unfold epochPrincipalSum
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro a _ hai
    have hnat : (Core.Address.ofNat a.val).toNat ≠ u.toNat := by
      intro h
      apply hai
      apply Fin.ext
      simpa only [Core.Address.toNat_ofNat, show Core.Address.modulus = 2 ^ 160 from rfl,
        Nat.mod_eq_of_lt a.isLt] using h
    have he : helperInput.readMapChain 219 [(Core.Address.ofNat a.val).toNat] 1 = 0 :=
      helperInput_stamp _
    change a.val % Core.Address.modulus ≠ u.toNat at hnat
    change helperInput.readMapChain 219 [a.val % Core.Address.modulus] 1 = 0 at he
    simp [first_helper_summary, requestEpoch, principal, hnat, he]
    intro hbad
    exact False.elim ((by decide +kernel : (0 : Uint256) ≠ 1) hbad)
  · intro h
    exact False.elim (h (Finset.mem_univ i))
  · simp [first_helper_summary, requestEpoch, principal, hi]

/-- Actual generated first request establishes slot-218/full-domain equality;
this is a proved base case, not an assumed OpenAPR0Accounting invariant. -/
theorem generated_first_request_bucket {amount : Uint256} {u : Address} {t : ContractState}
    (hcall : IdleCreditVault._requestWithdrawApr0 amount u helperInput = .success () t) :
    t.readSlot 218 = amount ∧ (t.readSlot 218).val = epochPrincipalSum t (epoch t) := by
  obtain rfl := requestWithdrawApr0_success amount u hcall
  have hs := first_helper_summary amount u
  have he : epoch (apr0RequestState helperInput amount u) = 1 := by
    rw [hs]
    change ContractState.readSlot _ 216 = 1
    rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeMapChain,
      ContractState.readSlot_writeMapChain]
    decide +kernel
  have hb : (apr0RequestState helperInput amount u).readSlot 218 = amount := by
    rw [hs]
    exact ContractState.readSlot_writeSlot_same _ _ _
  exact ⟨hb, by rw [hb, he, first_request_full_domain]⟩

/-- The timed episode supplies the sole generated-success premise. -/
theorem first_request_bucket_witness :
    IdleCreditVault._requestWithdrawApr0 100 (9 : Address) helperInput = .success () helperOutput :=
  runStage_success request_helper_check

end Episode

namespace Episode
open ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

/-- The positive commit-rate bound is witnessed on the actual generated
preparation of the timed episode, not a rate selected from an unrelated state. -/
theorem committed_rate_bound_witness :
    (90 : Uint256) ≠ 0 ∧
    prepareOutput.readMapUint 220 1 = (apr0CommitState prepareInput 100 90).readMapUint 220 (epoch prepareInput) ∧
    principal prepareInput 9 = 100 ∧ prepareInput.readSlot 218 = 100 := by decide +kernel

end Episode

namespace Episode
open ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
/-- Independent APR0 specification on the actual cash episode, with its
realized net allocation read from the merged preparation values. -/
theorem realized_spec :
    ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
      (principal beforeSettle 9).val (settledPrincipal settled 9).val
      (settledInterest settled 9).val
      (apr0PreparationValues prepareInput cdoAddr stratAddr tokAddr 0).1.val := by
  unfold ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
  decide +kernel
end Episode

namespace MintEpisode
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
open ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
/-- Independent APR0 specification on the actual minted episode, including
its separate realized APR0 allocation and active-interest receipt mint. -/
theorem realized_spec :
    ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
      (principal beforeSettle 9).val (settledPrincipal settled 9).val
      (settledInterest settled 9).val
      (apr0PreparationValues (entry.enterHop cdoAddr stratAddr) cdoAddr stratAddr tokAddr 0).1.val := by
  unfold ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
  decide +kernel
end MintEpisode
/-! A limitation of the effect-only summary, not a source finding.
Starting with a coherent bucket, its raw modular post-state can violate
Nat accounting. The generated helper rejects exactly that second request.
Thus a general preservation proof must use checked-success bounds that
the merged request summary does not export; no such bounds are assumed. -/
namespace EffectBoundary
open _root_.Verity ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option Elab.async false
def maximum : Uint256 := Core.Uint256.ofNat (2 ^ 256 - 1)
def saturated : ContractState := apr0RequestState Episode.helperInput maximum (9 : Address)
def wrapped : ContractState := apr0RequestState saturated 1 (10 : Address)
theorem before_coherent : (saturated.readSlot 218).val = epochPrincipalSum saturated (epoch saturated) := by
  have hb : saturated.readSlot 218 = maximum := by decide +kernel
  have he : epoch saturated = 1 := by decide +kernel
  rw [hb, he]
  exact (Episode.first_request_full_domain maximum (9 : Address)).symm

theorem wrapped_observations : wrapped.readSlot 218 = 0 ∧
    epoch wrapped = 1 ∧ principal wrapped 9 = maximum ∧ requestEpoch wrapped 9 = 1 := by decide +kernel

theorem effect_does_not_preserve_nat_accounting :
    (wrapped.readSlot 218).val ≠ epochPrincipalSum wrapped (epoch wrapped) := by
  classical
  let i : AddressIndex := ⟨9, by decide +kernel⟩
  have hsingle := Finset.single_le_sum
    (s := Finset.univ) (a := i)
    (f := fun a : AddressIndex => if requestEpoch wrapped (Core.Address.ofNat a.val) = epoch wrapped
      then (principal wrapped (Core.Address.ofNat a.val)).val else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have he := wrapped_observations.2.1
  have hp := wrapped_observations.2.2.1
  have hr := wrapped_observations.2.2.2
  change (if requestEpoch wrapped 9 = epoch wrapped then (principal wrapped 9).val else 0) ≤
    epochPrincipalSum wrapped (epoch wrapped) at hsingle
  rw [he, hr, hp] at hsingle
  simp only [ite_true] at hsingle
  have hm : 0 < maximum.val := by decide +kernel
  rw [wrapped_observations.1]
  change 0 ≠ _
  rw [he]
  exact Nat.ne_of_lt (lt_of_lt_of_le hm hsingle)

theorem first_generated_success :
    IdleCreditVault._requestWithdrawApr0 maximum (9 : Address) Episode.helperInput = .success () saturated := by kernel_rfl

def rejectedCheck : Bool :=
  match IdleCreditVault._requestWithdrawApr0 1 (10 : Address) saturated with
  | .revert _ _ => true
  | .success _ _ => false

theorem generated_request_rejects : rejectedCheck = true := by decide +kernel
end EffectBoundary
end ParetoCreditVault.Audit.Verity.Source.Apr0Full
