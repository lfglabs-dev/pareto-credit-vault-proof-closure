import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOCreditVault
import ParetoCreditVault.Audit.Verity.Source.LinksToken
import ParetoCreditVault.Audit.Spec.Predicates

/-!
PRICE-1 on the generated model (brief `audit/briefs/guarantee-price-1.md`).

Primary result: a labeled COUNTEREXAMPLE to the exception restriction of the
owner statement ("included epoch/accounting transitions do not reduce tranche
prices except manager-registered loss or hard-default finalization"). The
generated `IdleCDOCreditVault._updateAccounting` (source L222-249) first
accrues the management fee into `unclaimedFees` (`_accrueManagementFee`,
L552-555) and then reads `nav = getContractValue()` (L125-128), which
subtracts `unclaimedFees`. On an AA-only vault the whole signed gain
`nav - lastNAV` goes to the AA tranche (L321-322), so the accrued fee lowers
`priceAA` although no loss was registered and no default was finalized.

The witnesses are kernel evaluations (`decide`) of the generated bodies on a
concrete pre-state, the pattern of `Source/MutationWitness.lean`. Since the
Verity PR #2441 merge 3e08b8dc the token balance reads of `getContractValue`
/ `_managedContractValue` are `deferred` `IERC20Upgradeable.balanceOf` sites
(G15/G25): they are answered by the faithful responder (`Links.paretoTokenCtx`),
which runs the real `Tokens.ERC20.balanceOf` at the underlying address and
`IdleCreditVault.balanceOf` at the strategy-token address in a view hop, so
the balances are ordinary state of those two contracts, stored in their
namespaced mapping channels (`.scoped token (.map 0 cdo)`,
`.scoped strategyToken (.map 101 cdo)`, G24). Since Verity PR #2458
(runtime-target dispatch) the tranche supply is real too: `_trancheSupply t`
runs `Tokens.IdleCDOTranche.totalSupply` in a view hop at `t`, reading the
tranche's own `_totalSupply`. The pre-state is built from
the model's own readings so the counterexample does not depend on those values.
`ce1_exists_reduction` lifts the Bool witness to an existential and
`price1_exception_restriction_refuted` instantiates the independent predicate
`Spec.PricePreservation` with the generated step and refutes it.

Secondary witnesses show the non-loss behaviour of the same bodies on the
same pre-state (positive gain, zero delta, no management fee). The general
non-loss lemmas live on the independent domain in
`Audit/Spec/PriceArithmetic.lean`. Nothing here claims PRICE-1 holds.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Price1

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- Slot numbers of the observations used below (IdleCDOStorage). -/
abbrev priceAASlot : Nat := IdleCDOCreditVault.priceAA.slot
abbrev lastNAVAASlot : Nat := IdleCDOCreditVault.lastNAVAA.slot

example : priceAASlot = 220 ∧ lastNAVAASlot = 222 := by decide

/-- Deployment addresses of the CE-1 state. -/
abbrev cdoAddr : Address := (1000000000000 : Address)
abbrev strategyTokenAddr : Address := (3 : Address)
abbrev tokenAddr : Address := (4 : Address)

/-- AA-only vault parameters. `oneToken = 1e6` (6-decimal underlying),
performance `fee = 10%`, `managementFee = 2000` (2% per year, the maximum
`MAX_FEE / 10` accepted by `setFeeParams`), default check on
(`skipDefaultCheck = 0`), AA share of interest `trancheAPRSplitRatio =
FULL_ALLOC`, `lastNAVBB = 0`, last harvest at time 0, current time one year
later. Addresses: AA tranche 1, BB tranche 2, strategy token 3, underlying 4,
CDO `10^12`. Balances of the CDO: `10^12 + 27` underlying units in the
ERC-20 model at address 4 (its `_balances` mapping, slot 0) and `10^12 + 27`
strategy tokens in the strategy at address 3 (`ERC20Upgradeable._balances`,
slot 101), both in the owning contract's namespaced world; each tranche token
(addresses 1 and 2, `Tokens.IdleCDOTranche`) holds a total supply of 26 in its
own world (`.contractSlot t 2`, the ERC-20 `_totalSupply`). These are the
numbers the pre-#2441 stub answered for `getContractValue`'s two reads
(`"IERC20Upgradeable.balanceOf".length + 10^12`), so NAV, fee and prices are
those of the original CE-1 run (only `_managedContractValue` changes, from
the stub's `10^12 + 24` to the real balance `10^12 + 27`), and the tranche
supply is the value the pre-#2458 stub answered (`"IdleCDOTranche.totalSupply"`
has length 26), now read from the tranche contract itself. -/
def base : ContractState :=
  let s1 := ContractState.writeSlot Verity.defaultState IdleCDOCreditVault.oneToken.slot 1000000
  let s2 := ContractState.writeSlot s1 IdleCDOCreditVault.fee.slot 10000
  let s3 := ContractState.writeSlot s2 IdleCDOCreditVault.managementFee.slot 2000
  let s4 := ContractState.writeSlot s3 IdleCDOCreditVault.skipDefaultCheck.slot 0
  let s5 := ContractState.writeSlot s4 IdleCDOCreditVault.latestHarvestBlock.slot 0
  let s6 := ContractState.writeSlot s5 IdleCDOCreditVault.trancheAPRSplitRatio.slot 100000
  let s7 := ContractState.writeSlot s6 IdleCDOCreditVault.lastNAVBB.slot 0
  let s8 := ContractState.writeSlot s7 IdleCDOCreditVault.unclaimedFees.slot 0
  let s9 := ContractState.writeAddrSlot s8 IdleCDOCreditVault.AATranche.slot (1 : Address)
  let s10 := ContractState.writeAddrSlot s9 IdleCDOCreditVault.BBTranche.slot (2 : Address)
  let s11 := ContractState.writeAddrSlot s10 IdleCDOCreditVault.strategyToken.slot (3 : Address)
  let s11b := ContractState.writeAddrSlot s11 IdleCDOCreditVault.strategy.slot (3 : Address)
  let s12 := ContractState.writeAddrSlot s11b IdleCDOCreditVault.token.slot (4 : Address)
  let s13 := { s12 with blockTimestamp := 31536000, thisAddress := cdoAddr }
  let s14 := Links.writeKey s13 (.scoped tokenAddr.toNat (.map 0 cdoAddr)) 1000000000027
  let s15 := Links.writeKey s14 (.scoped strategyTokenAddr.toNat (.map 101 cdoAddr)) 1000000000027
  -- strategy `epochNumber` (IdleCreditVault slot 216) >= 1 so `_accrueManagementFee`
  -- accrues management fees at `440fe500bf` (`epochNumber == 0` waives fees).
  let s15b := ContractState.writeContractSlot s15 strategyTokenAddr.toNat 216 1
  -- the two tranche tokens' `_totalSupply` (ERC-20 slot 2) in their own
  -- namespaced worlds: 26 each (the supply word of the pre-#2458 runs)
  let s16 := ContractState.writeContractSlot s15b (1 : Address).toNat 2 26
  ContractState.writeContractSlot s16 (2 : Address).toNat 2 26

/-- The faithful call context of this deployment. The CDO's only `deferred`
sites are the two `IERC20Upgradeable.balanceOf` reads, on which the full
responder `Links.paretoCtx` coincides with its ERC-20 half
(`Links.paretoLinks_erc20`, by `rfl`), so the ERC-20 responder is used. -/
abbrev ctx : Contracts.ExecutableCallContext :=
  Links.paretoTokenCtx strategyTokenAddr tokenAddr

/-- The model's own reading of the total NAV on `base` (`getContractValue`,
L125-128: strategy-token balance + underlying balance - `unclaimedFees`). -/
def navBase : Uint256 :=
  match (IdleCDOCreditVault.getContractValue ctx).run base with
  | .success v _ => v
  | .revert _ _ => 0

/-- The model's own reading of the AA tranche supply on `base`. -/
def supplyBase : Uint256 :=
  match (IdleCDOCreditVault._trancheSupply (1 : Address)).run base with
  | .success v _ => v
  | .revert _ _ => 0

/-- CE-1 pre-state: a zero-delta checkpoint (`lastNAVAA = getContractValue`)
whose saved AA price is the floor NAV per share. -/
def preState : ContractState :=
  let s1 := ContractState.writeSlot base lastNAVAASlot navBase
  ContractState.writeSlot s1 priceAASlot (navBase * 1000000000000000000 / supplyBase)

/-- The saved AA price of a state, as a natural number. -/
abbrev priceAAOf (s : ContractState) : Nat := (s.readSlot priceAASlot).val

/-- The generated accounting step (`_updateAccounting`, L222-249) as a
transition relation. -/
abbrev stepUpdateAccounting (s s' : ContractState) : Prop :=
  ∃ b : Bool, (IdleCDOCreditVault._updateAccounting ctx).run s = ContractResult.success b s'

/-- "Initialized nonempty" AA tranche: a nonzero saved price. (Nonemptiness of
the AA token itself, `0 < totalSupply`, is part of A-P1 in `Price1Proof`.) -/
abbrev initializedNonemptyAA (s : ContractState) : Prop := 0 < priceAAOf s

/-- A bare `_updateAccounting` step never registers a loss (strategy tokens
are burned only in `_stopEpoch`, L496-500). -/
abbrev noLossInStep (_ _ : ContractState) : Prop := False

/-- A bare `_updateAccounting` step never finalizes a default
(`finalizeDefault`, L194-224, is a separate entry point). -/
abbrev noDefaultInStep (_ _ : ContractState) : Prop := False

/-- The CE-1 run. -/
def accountingRun : ContractResult Bool :=
  (IdleCDOCreditVault._updateAccounting ctx).run preState

/-- The step succeeds and reports `shutdown = false` (no `Default()` revert). -/
def stepCheck : Bool :=
  match accountingRun with
  | .success shutdown _ => !shutdown
  | .revert _ _ => false

/-- The post-state saved AA price is strictly below the pre-state one. -/
def reducedCheck : Bool :=
  match accountingRun with
  | .success _ s' => decide (priceAAOf s' < priceAAOf preState)
  | .revert _ _ => false

theorem ce1_step_succeeds_without_shutdown : stepCheck = true := by decide

/-- CE-1 (primary counterexample): an ordinary accounting step with an accrued
management fee reduces the saved AA price. -/
theorem management_fee_reduces_priceAA : reducedCheck = true := by decide

theorem ce1_exists_reduction :
    ∃ s', stepUpdateAccounting preState s' ∧ priceAAOf s' < priceAAOf preState := by
  have h : reducedCheck = true := management_fee_reduces_priceAA
  unfold reducedCheck at h
  revert h
  -- `revert` is a tactic keyword, so the alternatives are written as
  -- term-level constructor patterns (`.success`, `.revert`).
  match hr : accountingRun with
  | .success b s' =>
    intro h
    change decide (priceAAOf s' < priceAAOf preState) = true at h
    exact ⟨s', ⟨b, hr⟩, of_decide_eq_true h⟩
  | .revert _ _ =>
    intro h
    change false = true at h
    exact absurd h Bool.false_ne_true

/-- The exception restriction of PRICE-1, instantiated with the generated
accounting step, the saved AA price and the two permitted reductions (neither
can happen inside a bare accounting step), is false. -/
theorem price1_exception_restriction_refuted :
    ¬ ParetoCreditVault.Audit.Spec.PricePreservation stepUpdateAccounting
        initializedNonemptyAA priceAAOf noLossInStep noDefaultInStep := by
  intro h
  obtain ⟨s', hstep, hlt⟩ := ce1_exists_reduction
  have hinit : initializedNonemptyAA preState := by decide
  exact (h preState s' hstep hinit hlt).elim id id

/-! Secondary witnesses: the non-loss behaviour of the same bodies. -/

/-- Same checkpoint without a management fee: the accounting step keeps the
saved AA price (zero delta, ordinary accounting, L309). -/
def preStateNoFee : ContractState :=
  ContractState.writeSlot preState IdleCDOCreditVault.managementFee.slot 0

def keptCheck : Bool :=
  match (IdleCDOCreditVault._updateAccounting ctx).run preStateNoFee with
  | .success shutdown s' => !shutdown && decide (priceAAOf s' = priceAAOf preState)
  | .revert _ _ => false

theorem no_management_fee_keeps_priceAA : keptCheck = true := by decide

/-- A positive gain (`nav > lastNAV`, net of the 10% performance fee, zero
management fees) yields a virtual price at or above the saved price (L312-314,
L336). -/
def gainCheck : Bool :=
  match IdleCDOCreditVault._virtualPriceAux (1 : Address) (navBase + 1000000) navBase navBase 0 preState with
  | .success (p, _) _ => decide (priceAAOf preState ≤ p.val)
  | .revert _ _ => false

theorem positive_gain_keeps_or_raises_priceAA : gainCheck = true := by decide

/-- A zero delta under ordinary accounting (`_managementFees == 0`) returns the
saved price itself (L309). -/
def zeroDeltaCheck : Bool :=
  match IdleCDOCreditVault._virtualPriceAux (1 : Address) navBase navBase navBase 0 preState with
  | .success (p, _) _ => decide (p.val = priceAAOf preState)
  | .revert _ _ => false

theorem zero_delta_keeps_saved_price : zeroDeltaCheck = true := by decide

/-! ### Revised statement (client proposal 2026-09-23)

"Prices only go down after a registered loss, a default, or management-fee
accrual" (`Spec.PricePreservationWithFees`). The management-fee exception is
observed on the generated model itself: `_updateAccounting` starts with
`_accrueManagementFee()` (L223) on the step's pre-state, so the amount the
step accrues is the `unclaimedFees` increment of that call run alone on the
pre-state (`managementFeeAccruedOf`). The exception is "that amount is
positive"; the performance fee on a positive gain (L230-232, also added to
`unclaimedFees`) is NOT counted, so it cannot excuse a reduction.

CE-1 falls inside the new exception (`ce1_is_management_fee_accrual`), so it
is no counterexample to the revised statement
(`ce1_within_revised_exceptions`); with the fee at zero no fee accrues and the
same step keeps the price (`no_management_fee_no_accrual` with
`no_management_fee_keeps_priceAA`). The revised statement is proved for every
state under the named assumptions A-P1/A-P2/A-P3 in `Source/Price1Proof.lean`
(`price1_revised_under_assumptions`). -/

/-- `pendingManagementFees` word of a state (`440fe500bf` stages accrued
management fees into both `unclaimedFees` and `pendingManagementFees`, and
`_updateAccounting` clears `pendingManagementFees` after applying the
BB-first / AA-spillover waterfall). -/
abbrev unclaimedFeesOf (s : ContractState) : Nat :=
  (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val

abbrev pendingManagementFeesOf (s : ContractState) : Nat :=
  (s.readSlot IdleCDOCreditVault.pendingManagementFees.slot).val

/-- The management fee settled by the accounting step on pre-state `s`: any
staged `pendingManagementFees` carried into `s` (e.g. from `setFeeParams`) plus
the `unclaimedFees` increment of the generated `_accrueManagementFee`
(L559-564) run on `s` (`0` if `_accrueManagementFee` reverts, in which case the
step reverts too). -/
def managementFeeAccruedOf (s : ContractState) : Nat :=
  match (IdleCDOCreditVault._accrueManagementFee ctx).run s with
  | .success _ s1 => pendingManagementFeesOf s + (unclaimedFeesOf s1 - unclaimedFeesOf s)
  | .revert _ _ => 0

/-- The third permitted reduction of the revised statement. -/
abbrev managementFeeAccrualInStep (s _ : ContractState) : Prop :=
  0 < managementFeeAccruedOf s

/-- The revised PRICE-1 statement instantiated on the generated accounting
step (OPEN: stated, not proved). -/
abbrev price1RevisedStatement : Prop :=
  ParetoCreditVault.Audit.Spec.PricePreservationWithFees stepUpdateAccounting
    initializedNonemptyAA priceAAOf noLossInStep noDefaultInStep managementFeeAccrualInStep

/-- CE-1 accrues a positive management fee. -/
theorem ce1_is_management_fee_accrual : 0 < managementFeeAccruedOf preState := by decide

/-- CE-1 is covered by the revised exception list: the reducing step it
exhibits is a management-fee accrual. -/
theorem ce1_within_revised_exceptions :
    ∃ s', stepUpdateAccounting preState s' ∧ priceAAOf s' < priceAAOf preState ∧
      (noLossInStep preState s' ∨ noDefaultInStep preState s' ∨
        managementFeeAccrualInStep preState s') := by
  obtain ⟨s', hstep, hlt⟩ := ce1_exists_reduction
  exact ⟨s', hstep, hlt, Or.inr (Or.inr ce1_is_management_fee_accrual)⟩

/-- Without a management fee the step accrues nothing (and, by
`no_management_fee_keeps_priceAA`, keeps the saved AA price). -/
theorem no_management_fee_no_accrual : managementFeeAccruedOf preStateNoFee = 0 := by decide

end ParetoCreditVault.Audit.Verity.Source.Price1
