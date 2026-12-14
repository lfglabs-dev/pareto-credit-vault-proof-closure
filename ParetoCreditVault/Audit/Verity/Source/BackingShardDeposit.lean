import ParetoCreditVault.Audit.Verity.Source.BackingPending
import ParetoCreditVault.Audit.Verity.Source.Steps.Witnesses

/-!
B2 as first stated (`Pending.BackingDepositUnpremised`) is false, on all six conjuncts.

The strategy's ERC-20 `_mint` (`Strategy/ERC20Upgradeable.lean` L80-89) checks the
`_totalSupply` addition but writes `_balances[account]` with unchecked `add`. Neither
`DeploymentWiring` nor `BackingInv` bounds the CDO's strategy-token balance (slot 101) by
the strategy supply (slot 103). From a CDO balance of `2^256 - 10` with supply `0`, the
deposit's 1:1 strategy mint (`deposit` for `depositAA/BB`, `mintStrategyTokens` for
`depositDuringEpoch`) wraps `stratBalOf` to `999990`, while the saved NAV grows by the
deposit. Each counterexample below is a kernel evaluation of the generated model.

Minimal missing premise (`StratBalLeSupply`): the CDO strategy balance is at most the
strategy total supply (ERC-20 conservation). Under it the checked supply addition
rules out the wrap. The counterexamples violate exactly this premise.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardDeposit
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness BackingDefs Invariant

/-- The approved B2 premise (`Pending.StratBalLeSupply`, SPEC-CHANGES §9). -/
abbrev StratBalLeSupply := Pending.StratBalLeSupply

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def big : Uint256 := Core.Uint256.ofNat (2 ^ 256 - 10)

/-- Base-plane pre-state (`cdoBase`, strategy token wired, CDO strategy balance `2^256 - 10`). -/
def baseCE : ContractState :=
  let s := Links.writeScopedAddr cdoBase strat IdleCreditVault.token.slot tok
  Links.writeKey s (.scoped strat.toNat (.map 101 cdo)) big

/-- Mid-epoch pre-state (`epochDD`, same balance; `unclaimedFees` absorbs the excess value
so the accounting step does not overflow). -/
def epochCE : ContractState :=
  let s := Links.writeScopedAddr epochDD strat IdleCreditVault.token.slot tok
  let s := Links.writeKey s (.scoped strat.toNat (.map 101 cdo)) big
  let s := s.writeSlot IdleCDOEpochVariant.isBBDepositEnabled.slot 0
  s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot
    (Core.Uint256.ofNat (2 ^ 256 - 10 - 1000000000))

abbrev kctx : Contracts.ExecutableCallContext := Keyring.context ctx (fun _ _ => true) (fun _ _ => false)

def broken (r : ContractResult Uint256) : Bool :=
  match r with
  | .success _ t => decide (stratBalOf t < navAAOf t + navBBOf t)
  | .revert _ _ => false

theorem broken_success {r : ContractResult Uint256} (h : broken r = true) :
    ∃ v t, r = .success v t ∧ ¬ BackingInv t := by
  cases r with
  | success v t =>
    refine ⟨v, t, rfl, fun hi => ?_⟩
    have h1 := hi.navSum_le
    have h2 : stratBalOf t < navAAOf t + navBBOf t := of_decide_eq_true h
    omega
  | «revert» m t => simp [broken] at h

theorem runs_broken :
    broken (IdleCDOEpochVariant.depositAA ctx 1000000 baseCE) = true ∧
    broken (IdleCDOEpochVariant.depositBB ctx 1000000 baseCE) = true ∧
    broken (IdleCDOEpochVariant.depositDuringEpoch ctx 1000000 aa epochCE) = true ∧
    broken (IdleCDOEpochVariantKeyring.depositAA kctx 1000000 baseCE) = true ∧
    broken (IdleCDOEpochVariantKeyring.depositBB kctx 1000000 baseCE) = true ∧
    broken (IdleCDOEpochVariantKeyring.depositDuringEpoch kctx 1000000 aa epochCE) = true := by
  decide +kernel

theorem baseCE_wiring : DeploymentWiring baseCE := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem epochCE_wiring : DeploymentWiring epochCE := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem baseCE_inv : BackingInv baseCE := by
  constructor
  · decide +kernel
  · decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem epochCE_inv : BackingInv epochCE := by
  constructor
  · decide +kernel
  · decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem baseCE_refines : RefinesPareto ctx baseCE.thisAddress (strategyOf baseCE) (tokenOf baseCE) := by
  have h1 : baseCE.thisAddress = cdo := by decide +kernel
  have h2 : strategyOf baseCE = strat := by decide +kernel
  have h3 : tokenOf baseCE = tok := by decide +kernel
  rw [h1, h2, h3]; exact pareto_refines cdo strat tok

theorem epochCE_refines : RefinesPareto ctx epochCE.thisAddress (strategyOf epochCE) (tokenOf epochCE) := by
  have h1 : epochCE.thisAddress = cdo := by decide +kernel
  have h2 : strategyOf epochCE = strat := by decide +kernel
  have h3 : tokenOf epochCE = tok := by decide +kernel
  rw [h1, h2, h3]; exact pareto_refines cdo strat tok

theorem baseCE_keyring : baseCE.readAddrSlot keyringSlot = zeroAddress := by decide +kernel
theorem epochCE_keyring : epochCE.readAddrSlot keyringSlot = zeroAddress := by decide +kernel

/-- The counterexamples violate exactly the missing premise. -/
theorem baseCE_not_premise : ¬ StratBalLeSupply baseCE := by unfold StratBalLeSupply Pending.StratBalLeSupply; decide +kernel
theorem epochCE_not_premise : ¬ StratBalLeSupply epochCE := by unfold StratBalLeSupply Pending.StratBalLeSupply; decide +kernel

/-- Each of the six B2 conjuncts fails on a kernel-checked wired, backed pre-state. -/
theorem backingDeposit_conjuncts_false :
    (∃ s t v, DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.readAddrSlot keyringSlot = zeroAddress ∧ BackingInv s ∧
      IdleCDOEpochVariant.depositAA ctx 1000000 s = .success v t ∧ ¬ BackingInv t) ∧
    (∃ s t v, DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.readAddrSlot keyringSlot = zeroAddress ∧ BackingInv s ∧
      IdleCDOEpochVariant.depositBB ctx 1000000 s = .success v t ∧ ¬ BackingInv t) ∧
    (∃ s t v, DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.readAddrSlot keyringSlot = zeroAddress ∧ BackingInv s ∧
      IdleCDOEpochVariant.depositDuringEpoch ctx 1000000 aa s = .success v t ∧ ¬ BackingInv t) ∧
    (∃ s t v, DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      BackingInv s ∧ IdleCDOEpochVariantKeyring.depositAA kctx 1000000 s = .success v t ∧ ¬ BackingInv t) ∧
    (∃ s t v, DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      BackingInv s ∧ IdleCDOEpochVariantKeyring.depositBB kctx 1000000 s = .success v t ∧ ¬ BackingInv t) ∧
    (∃ s t v, DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      BackingInv s ∧ IdleCDOEpochVariantKeyring.depositDuringEpoch kctx 1000000 aa s = .success v t ∧
      ¬ BackingInv t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := runs_broken
  obtain ⟨v1, t1, e1, n1⟩ := broken_success h1
  obtain ⟨v2, t2, e2, n2⟩ := broken_success h2
  obtain ⟨v3, t3, e3, n3⟩ := broken_success h3
  obtain ⟨v4, t4, e4, n4⟩ := broken_success h4
  obtain ⟨v5, t5, e5, n5⟩ := broken_success h5
  obtain ⟨v6, t6, e6, n6⟩ := broken_success h6
  exact ⟨⟨_, t1, v1, baseCE_wiring, baseCE_refines, baseCE_keyring, baseCE_inv, e1, n1⟩,
    ⟨_, t2, v2, baseCE_wiring, baseCE_refines, baseCE_keyring, baseCE_inv, e2, n2⟩,
    ⟨_, t3, v3, epochCE_wiring, epochCE_refines, epochCE_keyring, epochCE_inv, e3, n3⟩,
    ⟨_, t4, v4, baseCE_wiring, baseCE_refines, baseCE_inv, e4, n4⟩,
    ⟨_, t5, v5, baseCE_wiring, baseCE_refines, baseCE_inv, e5, n5⟩,
    ⟨_, t6, v6, epochCE_wiring, epochCE_refines, epochCE_inv, e6, n6⟩⟩

/-- B2 without `StratBalLeSupply` is refuted. -/
theorem backingDeposit_false : ¬ Pending.BackingDepositUnpremised := by
  intro h
  obtain ⟨⟨s, t, v, hw, hr, hk, hb, he, hn⟩, -⟩ := backingDeposit_conjuncts_false
  exact hn (h.1 hw hr hk hb he)

end ParetoCreditVault.Audit.Verity.Source.BackingShardDeposit
