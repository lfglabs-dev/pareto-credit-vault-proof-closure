import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOCreditVault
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
concrete pre-state, the pattern of `Source/MutationWitness.lean`. External
reads (tranche supply, token balances) come from the executable adversary
stub, which is deterministic; the pre-state is built from the model's own
readings so the counterexample does not depend on the stub values.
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

/-- AA-only vault parameters. `oneToken = 1e6` (6-decimal underlying),
performance `fee = 10%`, `managementFee = 2000` (2% per year, the maximum
`MAX_FEE / 10` accepted by `setFeeParams`), default check on
(`skipDefaultCheck = 0`), AA share of interest `trancheAPRSplitRatio =
FULL_ALLOC`, `lastNAVBB = 0`, last harvest at time 0, current time one year
later. Addresses: AA tranche 1, BB tranche 2, strategy token 3, underlying 4;
`thisAddress = 10^12` makes the stub balances about `10^12` units. -/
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
  let s12 := ContractState.writeAddrSlot s11 IdleCDOCreditVault.token.slot (4 : Address)
  { s12 with blockTimestamp := 31536000, thisAddress := (1000000000000 : Address) }

/-- The model's own reading of the total NAV on `base` (`getContractValue`,
L125-128: strategy-token balance + underlying balance - `unclaimedFees`). -/
def navBase : Uint256 :=
  match (IdleCDOCreditVault.getContractValue).run base with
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
  ∃ b : Bool, (IdleCDOCreditVault._updateAccounting).run s = ContractResult.success b s'

/-- "Initialized nonempty" AA tranche: a nonzero saved price (the supply read
by the model is the nonzero stub word). -/
abbrev initializedNonemptyAA (s : ContractState) : Prop := 0 < priceAAOf s

/-- A bare `_updateAccounting` step never registers a loss (strategy tokens
are burned only in `_stopEpoch`, L496-500). -/
abbrev noLossInStep (_ _ : ContractState) : Prop := False

/-- A bare `_updateAccounting` step never finalizes a default
(`finalizeDefault`, L194-224, is a separate entry point). -/
abbrev noDefaultInStep (_ _ : ContractState) : Prop := False

/-- The CE-1 run. -/
def accountingRun : ContractResult Bool :=
  (IdleCDOCreditVault._updateAccounting).run preState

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
  match (IdleCDOCreditVault._updateAccounting).run preStateNoFee with
  | .success shutdown s' => !shutdown && decide (priceAAOf s' = priceAAOf preState)
  | .revert _ _ => false

theorem no_management_fee_keeps_priceAA : keptCheck = true := by decide

/-- A positive gain (`nav > lastNAV`, net of the 10% performance fee) yields
a virtual price at or above the saved price (L312-314, L336). -/
def gainCheck : Bool :=
  match IdleCDOCreditVault._virtualPriceAux (1 : Address) (navBase + 1000000) navBase navBase 100000 preState with
  | .success (p, _) _ => decide (priceAAOf preState ≤ p.val)
  | .revert _ _ => false

theorem positive_gain_keeps_or_raises_priceAA : gainCheck = true := by decide

/-- A zero delta under ordinary accounting returns the saved price itself
(L309). -/
def zeroDeltaCheck : Bool :=
  match IdleCDOCreditVault._virtualPriceAux (1 : Address) navBase navBase navBase 100000 preState with
  | .success (p, _) _ => decide (p.val = priceAAOf preState)
  | .revert _ _ => false

theorem zero_delta_keeps_saved_price : zeroDeltaCheck = true := by decide

end ParetoCreditVault.Audit.Verity.Source.Price1
