import ParetoCreditVault.Audit.Verity.Source.Price1
import ParetoCreditVault.Audit.Verity.Source.Price1Proof
import ParetoCreditVault.Audit.Verity.Source.G5Price
import ParetoCreditVault.Audit.Verity.Source.Apr1
import ParetoCreditVault.Audit.Verity.Source.G5Apr
import ParetoCreditVault.Audit.Verity.Source.Interest1
import ParetoCreditVault.Audit.Verity.Source.Interest1Start
import ParetoCreditVault.Audit.Verity.Source.Interest1Stop
import ParetoCreditVault.Audit.Verity.Source.G5Interest
import ParetoCreditVault.Audit.Verity.Source.Apr0Full
import ParetoCreditVault.Audit.Verity.Source.G1Apr0
import ParetoCreditVault.Audit.Verity.Source.G1Apr0StopSettlement
import ParetoCreditVault.Audit.Verity.Source.G1Apr0Witness
import ParetoCreditVault.Audit.Verity.Source.G1Apr0Nonvacuity
import ParetoCreditVault.Audit.Verity.Source.Loss1Full
import ParetoCreditVault.Audit.Verity.Source.G2Loss
import ParetoCreditVault.Audit.Verity.Source.G2LossWitness
import ParetoCreditVault.Audit.Verity.Source.G2LossClosure
import ParetoCreditVault.Audit.Verity.Source.G3Recovery
import ParetoCreditVault.Audit.Verity.Source.G3RecoveryBoundaryObstruction
import ParetoCreditVault.Audit.Verity.Source.G3RecoveryClosure
import ParetoCreditVault.Audit.Verity.Source.G3RecoveryWitness
import ParetoCreditVault.Audit.Verity.Source.G4Claim
import ParetoCreditVault.Audit.Verity.Source.InvInterface
import ParetoCreditVault.Audit.Verity.Source.InvFactsDeploy
import ParetoCreditVault.Audit.Verity.Source.InvFinalizeCheckpoint
import ParetoCreditVault.Audit.Verity.Source.InvClaimsStampClosure
import ParetoCreditVault.Audit.Verity.Source.InvLedgerStep
import ParetoCreditVault.Audit.Verity.Source.BackingAll

/-!
# Pareto Credit Vault: formal guarantees (top-level specification)

This file is the audit's single entry point. It states, in full, every top-level
result for the seven mandatory guarantees (`PRICE-1`, `APR-1`, `INTEREST-1`,
`APR0-1`, `LOSS-1`, `RECOVERY-1`, `CLAIM-1`) and the cross-contract invariant
`INV-1` (`InvFacts`).

## How to read this file

* Each declaration is a `theorem` whose complete statement is written here:
  every parameter, every hypothesis, and the full conclusion. The proof is a
  one-line call to the theorem that does the work in a supporting module, so
  Lean checks that the statement below is exactly what was proved.
* Section 0 restates the main assumptions and specification predicates. Each
  restatement is checked by Lean (`Iff.rfl` / `rfl`), so you can read their
  meaning without opening another file.
* Each guarantee has three kinds of results:
  - **Counterexample**: the original statement is false on the generated model.
  - **Proven variant**: the corrected statement, with named assumptions.
  - **Witness**: all hypotheses of the proven variant hold together on a
    concrete state, so the variant is not vacuous. A witness state is not
    claimed to be reachable from deployment unless stated.

## Model

All states are `ContractState`s of the generated 1-to-1 `verity_contract`
models: `Cdo.IdleCDOEpochVariant` (CDO), `Strategy.IdleCreditVault` (strategy),
`Tokens.IdleCDOTranche` (AA/BB tranches) and `Tokens.ERC20` (underlying token).
`f ctx args s = .success v t` means: the call `f` from state `s` succeeds,
returns `v`, and ends in state `t`. Strategy storage is read from the CDO state
with `s.storageWords (.contractSlot (strategyOf s).toNat n)` (scalar slot `n`)
or `.scoped (strategyOf s).toNat key` (mapping entry).

Strategy storage slots used below (`IdleCreditVault`):
`101` share balances, `204` underlying token, `209` `withdrawsRequests[user]`,
`210` `instantWithdrawsRequests[user]`, `211` `pendingWithdraws`,
`212` `pendingInstantWithdraws`, `215` `lastWithdrawRequest[user]`,
`216` `epochNumber`, `218` `apr0TotalPrincipal`,
`219` `apr0Users[user]` (word 0 principal, 1 principalEpoch, 2 settledPrincipal,
3 settledInterest), `220` `apr0RateByEpoch[epoch]`, `222` `defaultRecoveryReserve`,
`223` `defaultRecoveryPrice`, `224` `defaultRecoveryEpoch`,
`225` `defaultRecoveryFinalized`, `226` `withdrawsRequestsByEpoch[user][epoch]`,
`227` `postDefaultRequests[user]`, `228` `instantWithdrawsRequestsByEpoch[user][epoch]`,
`229` `instantWithdrawClaimsByEpoch[epoch]`, `1225001` `defaultInstantWithdrawsFinalized`.

## Named assumptions

| Name | Meaning | Used by |
|------|---------|---------|
| `InvFacts s` | `INV-1`: 23-clause cross-contract invariant (Section 0) | all proven variants |
| `RefinesPareto ctx ...` | external calls behave like the real deployment | most entrypoint results |
| `NoUnregisteredNavDrop` (A-P2) | no NAV drop that is not a registered loss | `PRICE-1` (inside `sourcePriceStep`) |
| `A7Trace` (A7) | no manager APR setter call while an epoch runs | `APR-1` |
| `Apr0RateFresh s` | no APR0 rate stored for the current or a future epoch | `APR0-1` |
| `DefaultReceiptLedger s` | after default, `pendingWithdraws` = sum of normal claims | `RECOVERY-1` |
| `InvFactsStepObligations` | per-entrypoint preservation obligations | `INV-1` step harness |

## Trust base

Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`
(checked in `AxiomsTrack/Guarantees.lean`). No `sorry`, `axiom`, or `native_decide`.
-/

namespace ParetoCreditVault.Audit.Verity.Source.Guarantees

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Invariant InvInterface
open scoped BigOperators

/-! ## 0. Vocabulary: assumptions and specification predicates

Every `example` below is checked by Lean. It restates a named predicate by its
definition (or a structure by its constructor), so its meaning is visible here. -/

/-- `INV-1` (`InvFacts s`): the 23 clauses, in order. Building `InvFacts s`
requires exactly these facts.
(1) deployment wiring; (2) underlying ERC-20 balances ≤ supply; (3) same for
strategy shares; (4) same for AA and BB tranches; (5) recovery initialized;
(6) deployment allowances; (7, 8) AA/BB tranche empty or checkpoint-coherent
(A-P1); (9) fee bound (A-P3); (10 to 12) APR0 principal accounting; (13) receipts
covered by shares; (14) instant bucket = sum of instant receipts; (15) reserve
backed by cash (`ReserveBound`); (16) CDO holds no receipts; (17) running epoch
⇒ paused; (18) AA ≠ BB; (19) default-phase coherence; (20) loss prices only for
completed epochs; (21) running epoch ⇒ nonzero end date; (22) pending-withdrawal
ledger; (23) collected instant reserve backing (before recovery finalization). -/
example {s : ContractState} :
    DeploymentWiring s →
    TokenConsistency s (tokenOf s) Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot →
    TokenConsistency s (strategyOf s)
      ERC20Upgradeable._balances.slot ERC20Upgradeable._totalSupply.slot →
    TrancheConsistency s →
    RecoveryInitialized s →
    DeploymentAllowances s →
    EmptyOrCheckpoint s (aaOf s) IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot →
    EmptyOrCheckpoint s (bbOf s) IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot →
    FeeBound s →
    PhaseAPR0Accounting s →
    APR0StampRange s →
    ClosedPoolAPR0 s →
    NoOrphanReceipts s →
    (∀ e : Uint256, (s.storageWords (.scoped (strategyOf s).toNat (.mapUint 229 e))).val =
      instantEpochBucket s e) →
    ReserveBound s →
    CdoNoReceipts s →
    RunningPaused s →
    aaOf s ≠ bbOf s →
    DefaultPhase s →
    LossPriceEpochs s →
    RunningEndDate s →
    PendingLedger s →
    GuardedCollectedBacking s →
    InvFacts s :=
  InvFacts.mk

/-- Clause (15) `ReserveBound`: the recovery reserve (strategy slot 222) is at
most the strategy's real underlying ERC-20 balance. -/
example (s : ContractState) : ReserveBound s ↔
    (s.storageWords (.contractSlot (strategyOf s).toNat
        IdleCreditVault.defaultRecoveryReserve.slot)).val ≤
      (s.storageWords (.scoped (tokenOf s).toNat
        (.map Tokens.ERC20._balances.slot (strategyOf s)))).val :=
  Iff.rfl

/-- Clause (22) `PendingLedger`: while the pool is open and not defaulted,
`pendingWithdraws` (211) = current-epoch normal receipts + open APR0 principal. -/
example (s : ContractState) : PendingLedger s ↔
    (s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 →
      s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 →
      (s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.pendingWithdraws.slot)).val =
        normalEpochBucket s
          (s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.epochNumber.slot)) +
        openAPR0Sum s) :=
  Iff.rfl

/-- A-P2 `NoUnregisteredNavDrop s`: after management-fee accrual, the observed
NAV fits `int256` and covers the saved tranche NAVs minus the newly accrued
fees. A registered loss or a default write-down is exactly what violates it. -/
example (s : ContractState) : Price1Proof.NoUnregisteredNavDrop s ↔
    ∀ s1 s2 nav,
      IdleCDOCreditVault._accrueManagementFee Price1.ctx s = ContractResult.success () s1 →
      IdleCDOCreditVault.getContractValue Price1.ctx s1 = ContractResult.success nav s2 →
      nav.val < 2 ^ 255 ∧
      (s.readSlot IdleCDOCreditVault.lastNAVAA.slot).val +
          (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val ≤
        nav.val + ((s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
          (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val) :=
  Iff.rfl

/-- `PRICE-1` domain at each step: `InvFacts`, nonzero saved AA price, nonzero AA
supply, and saved BB NAV below `2^255`. -/
example (s : ContractState) : G5Price.G5PriceDomain s ↔
    InvFacts s ∧ Price1.initializedNonemptyAA s ∧ G5Price.APNonempty s ∧ G5Price.AP3NavBB s :=
  Iff.rfl

/-- A7 (`APR-1`): an `A7Trace` is a finite sequence of `Apr1.A7Step`s, each
taken while an epoch is running. At `2ac4eab34d`, `A7Step` allows `setAprs`/
`setAprsWithBuffer` attempted by ANY non-CDO caller (including the manager) on
a wired strategy (`idleCDO ≠ 0`), a conservative internal-helper step for
direct `_setApr`, `getApr`, `setMaxApr`/`setManager` by the owner, and
`setCanTransfer` by the manager, because `_setApr` reverts with `"NotAllowed()"`
whenever `idleCDO.isEpochRunning()` is true. -/
example {s u t : ContractState} (running : Apr1.epochRunning s) (step : Apr1.A7Step s u)
    (rest : G5Apr.A7Trace u t) : G5Apr.A7Trace s t :=
  .cons running step rest

/-- `Apr0RateFresh s`: if the CDO is not defaulted, no APR0 rate (strategy
slot 220) is stored for the current or any later strategy epoch. This is a
transaction-boundary assumption. -/
example (s : ContractState) : G1Apr0.Apr0RateFresh s ↔
    (s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 →
      ∀ e : Uint256, (Apr0Full.epoch (G1Apr0.strategyView s)).val ≤ e.val →
        (G1Apr0.strategyView s).readMapUint 220 e = 0) :=
  Iff.rfl

/-- `DefaultReceiptLedger s`: `pendingWithdraws` (211) equals the sum, over all
`2^160` addresses, of each user's current-epoch normal claim basis. Not implied
by `InvFacts` after default (see `recovery1_boundary_obstruction`). -/
example (s : ContractState) : G3Recovery.DefaultReceiptLedger s ↔
    (s.storageWords (.contractSlot (strategyOf s).toNat 211)).val = G3Recovery.normalClaimSum s :=
  Iff.rfl

/-- `INV-1` ledger view: `InvFacts` plus "no normal receipt for a future epoch". -/
example (s : ContractState) : InvLedger.LedgerInv s ↔
    InvFacts s ∧ ∀ (u : Address) (e : Uint256),
      (InvLedger.epochWord s).val < e.val → normalReceipt s u e = 0 :=
  Iff.rfl

/-- `StampCurrent s`: a live current-epoch APR0 principal has its
`lastWithdrawRequest` marker (215) set to the current strategy epoch (216). -/
example (s : ContractState) : StampCurrent s ↔ ∀ u : Address,
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0)) ≠ 0 →
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1)) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216) →
    s.storageWords (.scoped (strategyOf s).toNat (.map 215 u)) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216) :=
  Iff.rfl

/-- Finalization-domain invariants used by `INV-1` preservation. -/
example (s : ContractState) :
    (FinalizeInvD s ↔ ClosureInvD s ∧ StrategySelfAllowanceZero s) ∧
    (EpochClosureInvD s ↔ ClosureInvD s ∧ RunningEndDate s) ∧
    (ClosureInvD s ↔ PhaseTrancheInvD s ∧ LossPriceEpochs s) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-! ### Specification predicates (independent of the model, `Audit/Spec`) -/

/-- `PRICE-1` (original): a step may lower the price only on a registered loss
or a default finalization. -/
example {State : Type} (step : State → State → Prop) (nonempty : State → Prop)
    (price : State → Nat) (loss dflt : State → State → Prop) :
    Spec.PricePreservation step nonempty price loss dflt ↔
      ∀ before after, step before after → nonempty before →
        price after < price before → loss before after ∨ dflt before after :=
  Iff.rfl

/-- `APR-1` (original): while an epoch runs, every step keeps the APR used. -/
example {State : Type} (step : State → State → Prop) (running : State → Prop)
    (aprUsed : State → Nat) :
    Spec.CurrentEpochAprStability step running aprUsed ↔
      ∀ before after, step before after → running before → aprUsed after = aprUsed before :=
  Iff.rfl

/-- `INTEREST-1`: the start commitment follows the pinned formula and clears the
adjustment; the stop credit equals that formula plus in-epoch deltas minus fees. -/
example (pendingFees nav apr duration : Nat) (adj : Int) (startInterest stopInterest : Nat)
    (adjAfter deltas : Int) (fees : Nat) :
    Interest1StopSpec.CorrectEpochSettlement pendingFees nav apr duration adj
        startInterest stopInterest adjAfter deltas fees ↔
      (startInterest = Spec.startEpochExpectedInterest pendingFees nav apr duration adj ∧
        adjAfter = 0) ∧
      stopInterest =
        ((Spec.startEpochExpectedInterest pendingFees nav apr duration adj : Int) +
          deltas - fees).toNat :=
  Iff.rfl

/-- Start formula: `pendingFees + max(calcInterest(nav, apr, duration) + adj, 0)`. -/
example (pendingFees nav apr duration : Nat) (adj : Int) :
    Spec.startEpochExpectedInterest pendingFees nav apr duration adj =
      pendingFees +
        (max ((Spec.Units.calcInterestWithApr nav apr duration : Int) + adj) 0).toNat :=
  rfl

/-- `APR0-1`: principal credited exactly once; interest at most the epoch share. -/
example (requested creditedPrincipal creditedInterest share : Nat) :
    Spec.Apr0PrincipalInterestOnce requested creditedPrincipal creditedInterest share ↔
      creditedPrincipal = requested ∧ creditedInterest ≤ share :=
  Iff.rfl

/-- `LOSS-1`: pending side gets `floor(L * Q / (A + Q))`, the rest goes to active. -/
example (loss q a pending active : Nat) :
    Spec.ExplicitLossAllocation loss q a pending active ↔
      a + q > 0 ∧ pending = loss * q / (a + q) ∧ pending + active = loss :=
  Iff.rfl

/-- `LOSS-1` waterfall arithmetic: BB absorbs first, AA takes the remainder. -/
example (bbNav loss : Nat) :
    Spec.LossArithmetic.bbFirst bbNav loss = min bbNav loss ∧
    Spec.LossArithmetic.aaRemainder bbNav loss = loss - min bbNav loss :=
  ⟨rfl, rfl⟩

/-- `RECOVERY-1`: one-time finalization with shared rate `floor(R0 * 1e18 / T)`. -/
example (defaulted finalizedBefore finalizedAfter : Bool) (r0 total rate : Nat) :
    Spec.OneTimeDefaultFinalization defaulted finalizedBefore finalizedAfter r0 total rate ↔
      defaulted = true ∧ finalizedBefore = false ∧ finalizedAfter = true ∧ total > 0 ∧
        rate = r0 * 10 ^ 18 / total :=
  Iff.rfl

/-- `RECOVERY-1` multiplier, defined only for positive total basis. -/
example (r0 total : Nat) :
    Spec.RecoveryMultiplier r0 total = if total = 0 then none else some (r0 * 10 ^ 18 / total) :=
  rfl

/-- `CLAIM-1`: payouts deplete the reserve exactly; cash still covers the rest. -/
example (initial remaining paid balance : Nat) :
    Spec.RecoveryReserveConservation initial remaining paid balance ↔
      remaining + paid = initial ∧ balance ≥ remaining :=
  Iff.rfl

/-! ## 1. `PRICE-1`: tranche price preservation and permitted reductions

Original claim: the AA price may fall only on a registered borrower loss or a
default finalization. It is false (CE-1, CE-4). The proven variant adds
management-fee accrual as a third permitted reason and covers the real public
price-moving entrypoints. -/

/-- `PRICE-1` counterexample CE-1. Management-fee accrual inside
`_updateAccounting` can lower the saved AA price with no loss and no default,
so the original `PricePreservation` statement fails on the generated step. -/
theorem price1_management_fee_counterexample :
    ¬ Spec.PricePreservation Price1.stepUpdateAccounting Price1.initializedNonemptyAA
        Price1.priceAAOf Price1.noLossInStep Price1.noDefaultInStep :=
  Price1.price1_exception_restriction_refuted

/-- `PRICE-1` counterexample CE-4. From a wired state whose AA checkpoint
(`priceAA * supplyAA ≤ lastNAVAA * 1e18`, nonzero supply) holds, a successful
`depositDuringEpoch` of `1e6` into AA breaks the checkpoint. A later forced
`updateAccounting` can then lower `priceAA`. Therefore `depositDuringEpoch` is
excluded from the proven variant's step family. -/
theorem price1_depositDuringEpoch_counterexample :
    ∃ s t v,
      RefinesPareto Steps.Witness.ctx s.thisAddress Steps.Witness.strat Steps.Witness.tok ∧
      DeploymentWiring s ∧
      Invariant.Checkpoint s Steps.Witness.aa Steps.priceAASlot Steps.lastNAVAASlot ∧
      IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s =
        .success v t ∧
      ¬ Invariant.Checkpoint t Steps.Witness.aa Steps.priceAASlot Steps.lastNAVAASlot :=
  G5Price.depositDuringEpoch_excluded_CE4

/-- `PRICE-1-NO-FEE-EXCEPTIONS` (proven variant).

Assumptions, carried by `PriceEpisode s t`: a finite run of successful
`sourcePriceStep`s from `s` to `t`, where every pre-state satisfies
`G5PriceDomain` (`InvFacts`, which gives A-P1 and the A-P3 fee bound; nonzero
saved AA price; nonzero AA supply; `lastNAVBB < 2^255`). A `sourcePriceStep` is
one of: `_updateAccounting` with A-P2 (`NoUnregisteredNavDrop`); public
`updateAccounting` with A-P2 on its inner step; `stopEpochWithDuration` with a
nonzero loss; or `finalizeDefault`.

Conclusion: if the saved AA price at `t` is below the price at `s`, then some
step of the episode is a registered loss (`stopEpochWithDuration` with
`loss ≠ 0`), a default finalization (`finalizeDefault`), or a positive
management-fee accrual (`ExceptionInEpisode s t`). -/
theorem price1_no_fee_exceptions_episode {s t : ContractState}
    (hEpisode : G5Price.PriceEpisode s t)
    (hDrop : Price1.priceAAOf t < Price1.priceAAOf s) :
    G5Price.ExceptionInEpisode s t :=
  G5Price.price1_fees_episode hEpisode hDrop

/-- `PRICE-1-FULL-LIFECYCLE`, episode theorem over the extended public CDO
surface (`depositAA`, `depositBB`, `startEpoch`, `requestWithdraw`, plus the
core accounting, stop-epoch, and default-finalization steps).

Conclusion: if the saved AA price at `t` is below the price at `s` across an
`ExtendedPriceEpisode s t`, then some step of the episode is a registered loss,
a default finalization, or a positive management-fee accrual
(`FullLifecycleExceptionInEpisode s t`). -/
theorem price1_full_lifecycle_episode {s t : ContractState}
    (hEpisode : G5Price.ExtendedPriceEpisode s t)
    (hDrop : Price1.priceAAOf t < Price1.priceAAOf s) :
    G5Price.FullLifecycleExceptionInEpisode s t :=
  G5Price.price1_full_lifecycle_episode hEpisode hDrop

/-- `PRICE-1-NO-FEE-EXCEPTIONS` witness. One state satisfies the full domain
(`InvFacts` included) and A-P2, has a positive AA price, and takes a real
generated price step that forms a one-step episode. -/
theorem price1_no_fee_exceptions_witness :
    ∃ s u,
      G5Price.G5PriceDomain s ∧ Price1Proof.sourcePriceStep s u ∧ G5Price.PriceEpisode s u ∧
      Price1Proof.NoUnregisteredNavDrop s ∧ 0 < Price1.priceAAOf s :=
  G5Price.Witness.price1_fees_joint_witness

/-- A-P2 CDO token backing closure: all nine per-entry-point backing obligations
(`Pending.BackingAll`: `updateAccounting`, `Deployment.run`, `depositAA`/`depositBB`/
`depositDuringEpoch` on both planes, `requestWithdraw` on both planes + claims,
`writeOffDeposit`, `startEpoch`, `stopEpoch`/`stopEpochWithDuration`, `finalizeDefault`,
and framed entry points) are proved with zero pending hypotheses. -/
theorem backing_all_obligations : Pending.BackingAll :=
  BackingAll.backingAll_proved

/-- `PRICE-1-BACKED-LIFECYCLE`: full public lifecycle episode theorem with **no** A-P2
`NoUnregisteredNavDrop` / `lifecycleNoUnregisteredNavDrop` premise on any step.
Pre-states carry `BackedPriceDomain` (`InvFacts`, initialized positive AA price,
nonempty AA tranche, `BackingInv`, and `stratBalOf < 2 ^ 255`); any strict AA price
reduction is explained by a registered loss, default finalization, or positive
management-fee accrual. -/
theorem price1_backed_lifecycle_episode {s t : ContractState}
    (hEpisode : BackingAll.BackedPriceEpisode s t)
    (hDrop : Price1.priceAAOf t < Price1.priceAAOf s) :
    BackingAll.BackedLifecycleExceptionInEpisode s t :=
  BackingAll.price1_backed_lifecycle_episode hEpisode hDrop

/-- `PRICE-1-BACKED-LIFECYCLE` joint non-vacuity witness: a concrete state satisfies
`BackedPriceDomain` (including `BackingInv` and `stratBalOf < 2 ^ 255`) and takes a
real generated `depositAA` step forming a one-step `BackedPriceEpisode`. -/
theorem price1_backed_lifecycle_witness :
    ∃ s t v,
      BackingAll.BackedPriceDomain s ∧
      IdleCDOEpochVariant.depositAA G5Price.LifecycleWitness.ctx 1000000 s = .success v t ∧
      BackingAll.BackedLifecyclePriceStep s t ∧ BackingAll.BackedPriceEpisode s t :=
  BackingAll.price1_backed_lifecycle_witness

/-! ## 2. `APR-1`: current-epoch APR stability

Original claim: while an epoch runs, the APR used for interest never changes.
Remediated at `440fe500bf` / `2ac4eab34d`: on wired strategies (`idleCDO ≠ 0`),
internal `_setApr` reverts with `"NotAllowed()"` when `idleCDO.isEpochRunning()`
holds, so even `manager` cannot move `lastApr` mid-epoch
(`apr1_manager_setApr_reverts_while_running`), and `2ac4eab34d` removes the
public 1-arg `setApr` entrypoint in favor of internal `_setApr` (remediating
`APR-BUFFER-BYPASS-1`; `apr1_internal_setApr_buffer_witness` characterizes the
isolated internal helper). -/

/-- `CE-APR-1` remediation: on the concrete running-epoch state under the
faithful Pareto link table, invoking internal `_setApr` with `sender = manager`
reverts with `"NotAllowed()"` and rolls back `ceState`. -/
theorem apr1_manager_setApr_reverts_while_running :
    (IdleCreditVault._setApr (Apr1.ctxAt Apr1.ceState) Apr1.ceApr).run Apr1.ceState =
      ContractResult.revert "NotAllowed()" Apr1.ceState :=
  G5Apr.apr1_manager_setApr_reverts_while_running

/-- Isolated internal helper characterization (`APR-BUFFER-BYPASS-1` remediated
externally at `2ac4eab34d`): during the buffer between epochs (`¬ epochRunning`),
running internal `_setApr(100)` directly updates `lastApr` (`aprUsed`) to `100`
while leaving `unscaledApr` at `1000`. Not externally callable at `2ac4eab34d`
because `_setApr` is `internal` and only called after `setAprs` /
`setAprsWithBuffer` writes `unscaledApr`. -/
theorem apr1_internal_setApr_buffer_witness :
    ∃ s', (IdleCreditVault._setApr (Apr1.ctxAt Apr1.bufferState) 100).run Apr1.bufferState =
      ContractResult.success () s' ∧
      Apr1.aprUsed s' = 100 ∧
      Apr1.unscaledAprOf s' = 1000 :=
  G5Apr.apr1_internal_setApr_buffer_witness

/-- `APR-1` under A7 (proven variant).

Assumptions: `InvFacts s`; the CDO epoch is running at `s`; from the strategy
entry state (strategy storage, called by `caller`), the run to `t` is an
`A7Trace`: every step is an A7-allowed strategy call made while the epoch is
still running.

Conclusion: the APR used at `t` (strategy `lastApr`) equals the strategy APR
that the CDO saw at `s`. -/
theorem apr1_stable_under_A7 {s t : ContractState} (caller : Address)
    (hInv : InvFacts s)
    (hRunning : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0)
    (hA7 : G5Apr.A7Trace (strategyEntryState s caller) t) :
    Apr1.aprUsed t = (Interest1.strategyApr s).val :=
  G5Apr.apr1_trace_under_invfacts_A7 caller hInv hRunning hA7

/-- `APR-1` witness. An `InvFacts` state with a running epoch and a real
two-step A7 trace (non-manager `_setApr` step, then `getApr`). -/
theorem apr1_stable_under_A7_witness :
    ∃ s t,
      InvFacts s ∧ s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 ∧
      G5Apr.A7Trace (strategyEntryState s G5Apr.Witness.caller) t ∧
      Apr1.aprUsed t = (Interest1.strategyApr s).val :=
  G5Apr.Witness.apr1_joint_witness

/-! ## 3. `INTEREST-1`: epoch interest accrual, adjustments and settlement

`startEpoch` commits `expectedEpochInterest` by the pinned formula. In-epoch
operations change it by specified deltas (`InterestTrace`). A normal
`stopEpoch` credits that amount net of fees. On multi-tranche vaults, the
privileged override path (`_newApr = currentApr`, `_interest > 1`) replaces the
commitment by design (single-tranche lower overrides now revert under
`124ba24`/`d350209`). -/

/-- `INTEREST-1` override path CE-INTEREST-2 (intentional, confirmed by the
client). On a multi-tranche fixed-rate closing epoch (`isBBDepositEnabled = 1`)
with positive APR, a stop called with `_newApr = currentApr`
(`100000000000000000000`), `_interest = 2` succeeds, records
`lastEpochInterest = 2` (below the committed `expectedEpochInterest`), and does
not default (single-tranche lower overrides now revert under `124ba24`/`d350209`). -/
theorem interest1_override_replaces_commitment :
    ∃ nav u t,
      IdleCDOEpochVariant.getContractValue Steps.Witness.ctx Interest1Stop.interest2State =
        .success nav u ∧
      IdleCDOEpochVariant._stopEpoch Steps.Witness.ctx 100000000000000000000 2 0 Interest1Stop.interest2State =
        .success () t ∧
      Spec.CorrectEpochInterest
        (Interest1Stop.interest2State.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
        nav.val
        (Interest1.strategyApr Interest1Stop.interest2State).val
        (Interest1Stop.interest2State.readSlot Steps.epochDurationSlot).val
        (Interest1.adjustmentOf Interest1Stop.interest2State)
        (Interest1Stop.interest2State.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val
        0 ∧
      StopInv Steps.Witness.strat Steps.Witness.tok Steps.Witness.aa Interest1Stop.interest2State ∧
      RefinesPareto Steps.Witness.ctx Interest1Stop.interest2State.thisAddress
        Steps.Witness.strat Steps.Witness.tok ∧
      StopOverrideCashPullReady Steps.Witness.ctx Interest1Stop.interest2State
        Steps.Witness.strat Steps.Witness.tok 2 ∧
      (Interest1.strategyApr Interest1Stop.interest2State).val > 0 ∧
      t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot = 2 ∧
      (t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot).val <
        (Interest1Stop.interest2State.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val ∧
      t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 :=
  Interest1Stop.interest2_override_refuted

/-- `INTEREST-1-EPISODE-SETTLEMENT`, cash mode (proven variant, without `WriteoffMath`,
unconditional: all `Pending.FeeFloor*` obligations discharged).

Assumptions: `InvFacts` at the start state `s` and at the stopping state;
`startEpoch` succeeds from `s` to `started`; an `InterestTrace` (the modeled
in-epoch operations without `WriteoffMath`, total commitment change `delta`)
leads from `started` to `stopping`; external calls refine the deployment; no
APR0 principal; interest is not minted (cash mode); the borrower cash pull
succeeds; and the normal stop `_stopEpoch stopCtx apr 0 0` (no override, no
loss) succeeds, giving `settled`.

Conclusion: there is a NAV observation `nav` taken by `startEpoch` such that
`CorrectEpochSettlement` holds and `FeeFloorInv settled` holds: the start
commitment equals `pendingFees + max(calcInterest(nav, apr, duration) + adjustment, 0)`
and clears the adjustment, and `lastEpochInterest` at `settled` equals that
commitment plus `delta` minus the fees charged in cash mode. -/
theorem interest1_episode_cash_settlement
    {startCtx stopCtx : Contracts.ExecutableCallContext} {bb : Address}
    {s started stopping settled : ContractState} {delta : Int} {apr : Uint256}
    (hInvStart : InvFacts s) (hInvStop : InvFacts stopping)
    (hRefinesStart : RefinesPareto startCtx s.thisAddress (strategyOf s) (tokenOf s))
    (hStart : IdleCDOEpochVariant.startEpoch startCtx s = .success () started)
    (hTrace : Interest1Stop.InterestTrace (strategyOf stopping) (tokenOf stopping)
      (aaOf stopping) bb started stopping delta)
    (hRefines : RefinesPareto stopCtx stopping.thisAddress (strategyOf stopping) (tokenOf stopping))
    (hNoApr0 : stopping.storageWords (.contractSlot (strategyOf stopping).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hCash : stopping.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hPull : StopNormalCashPullReady stopCtx stopping (strategyOf stopping) (tokenOf stopping))
    (hStop : IdleCDOEpochVariant._stopEpoch stopCtx apr 0 0 stopping = .success () settled) :
    ∃ u nav u',
      Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue startCtx u = .success nav u' ∧
      Interest1StopSpec.CorrectEpochSettlement
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val
        (Interest1.strategyApr s).val (s.readSlot Steps.epochDurationSlot).val
        (Interest1.adjustmentOf s)
        (started.readSlot Steps.expectedEpochInterestSlot).val
        (settled.readSlot IdleCDOEpochVariant.lastEpochInterest.slot).val
        (Interest1.adjustmentOf started) delta
        (Interest1Stop.cashChargedFees
          (stopPullState (stopNormalCashPrefixState stopping (strategyOf stopping) (tokenOf stopping))
            (strategyOf stopping)
            (EVM.Uint256.add (stopping.readSlot Steps.expectedEpochInterestSlot)
              (stopping.storageWords (.contractSlot (strategyOf stopping).toNat
                IdleCreditVault.pendingWithdraws.slot))))
          (strategyOf stopping) (tokenOf stopping)
          (stopping.readSlot Steps.expectedEpochInterestSlot)
          (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) ∧
      Interest1Stop.FeeFloorInv settled :=
  G5Interest.interest1_episode_cash_settlement
    hInvStart hInvStop hRefinesStart hStart hTrace hRefines hNoApr0 hCash hPull hStop

/-- `INTEREST-1-EPISODE-SETTLEMENT`, minted mode (proven variant, without
`WriteoffMath`, unconditional: all `Pending.FeeFloor*` obligations discharged).
Same as the cash mode, except that interest is minted (`isInterestMinted ≠ 0`),
the borrower pull covers only pending withdrawals, and the fees are the
minted-mode fees. -/
theorem interest1_episode_minted_settlement
    {startCtx stopCtx : Contracts.ExecutableCallContext} {bb : Address}
    {s started stopping settled : ContractState} {delta : Int} {apr : Uint256}
    (hInvStart : InvFacts s) (hInvStop : InvFacts stopping)
    (hRefinesStart : RefinesPareto startCtx s.thisAddress (strategyOf s) (tokenOf s))
    (hStart : IdleCDOEpochVariant.startEpoch startCtx s = .success () started)
    (hTrace : Interest1Stop.InterestTrace (strategyOf stopping) (tokenOf stopping)
      (aaOf stopping) bb started stopping delta)
    (hRefines : RefinesPareto stopCtx stopping.thisAddress (strategyOf stopping) (tokenOf stopping))
    (hNoApr0 : stopping.storageWords (.contractSlot (strategyOf stopping).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hMinted : stopping.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hPull : StopNormalMintPullReady stopCtx stopping (strategyOf stopping) (tokenOf stopping))
    (hStop : IdleCDOEpochVariant._stopEpoch stopCtx apr 0 0 stopping = .success () settled) :
    ∃ u nav u',
      Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue startCtx u = .success nav u' ∧
      Interest1StopSpec.CorrectEpochSettlement
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val
        (Interest1.strategyApr s).val (s.readSlot Steps.epochDurationSlot).val
        (Interest1.adjustmentOf s)
        (started.readSlot Steps.expectedEpochInterestSlot).val
        (settled.readSlot IdleCDOEpochVariant.lastEpochInterest.slot).val
        (Interest1.adjustmentOf started) delta
        (Interest1Stop.mintChargedFees
          (stopPullState (stopNormalCashPrefixState stopping (strategyOf stopping) (tokenOf stopping))
            (strategyOf stopping)
            (EVM.Uint256.add 0
              (stopping.storageWords (.contractSlot (strategyOf stopping).toNat
                IdleCreditVault.pendingWithdraws.slot))))
          (strategyOf stopping) (tokenOf stopping)
          (stopping.readSlot Steps.expectedEpochInterestSlot)
          (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) ∧
      Interest1Stop.FeeFloorInv settled :=
  G5Interest.interest1_episode_minted_settlement
    hInvStart hInvStop hRefinesStart hStart hTrace hRefines hNoApr0 hMinted hPull hStop

/-- `INTEREST-1` epoch-ending default reset: `_handleBorrowerDefault`
re-establishes `FeeFloorInv` (`feeFloorDefault_proved`). -/
theorem interest1_episode_default_reset
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {s defaulted : ContractState}
    (hDefault : IdleCDOEpochVariant._handleBorrowerDefault ctx amount s = .success () defaulted) :
    Interest1Stop.FeeFloorInv defaulted :=
  G5Interest.interest1_episode_default_reset hDefault

/-- `INTEREST-1` witness. From a fresh generated deployment (`InvFacts` proved),
a real `startEpoch` records exactly the pinned start formula and clears the
signed adjustment. -/
theorem interest1_episode_witness :
    ∃ (s started : ContractState),
      InvFacts s ∧
      IdleCDOEpochVariant.startEpoch Steps.Witness.ctx s = .success () started ∧
      ∃ u nav u',
        Interest1Start.StartNavState s u ∧
        IdleCDOEpochVariant.getContractValue Steps.Witness.ctx u = .success nav u' ∧
        ((started.readSlot Steps.expectedEpochInterestSlot).val : Int) =
          (Spec.startEpochExpectedInterest
              (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val
              (Interest1.strategyApr s).val (s.readSlot Steps.epochDurationSlot).val
              (Interest1.adjustmentOf s) : Int) + 0 ∧
        Interest1.adjustmentOf started = 0 :=
  G5Interest.interest1_joint_witness

/-! ## 4. `APR0-1`: zero-APR principal once and realized-interest share

A zero-APR withdrawal request is settled once: the user gets their principal
back exactly once and at most their pro-rata share of the epoch's realized APR0
interest. (`principal`, `requestEpoch`, `settledPrincipal`, `settledInterest`
are the four words of `apr0Users[user]`, strategy slot 219.) -/

/-- `APR0-1`, single settlement call (proven variant).

Assumptions: `_settleApr0 u` succeeds from strategy state `s` to `t`; the user
has a nonzero principal requested in an epoch strictly before the current one;
nothing was settled yet; the stored rate for the request epoch is
`floor(net * 1e18 / bucket)` with `bucket > 0`.

Conclusion: settled principal = requested principal, settled interest ≤
`floor(principal * net / bucket)`, and the request is cleared (principal and
request epoch set to 0), so a later call cannot pay again. -/
theorem apr0_settlement_once_with_realized_share {s t : ContractState} {u : Address}
    (bucket net : Uint256) (hBucket : 0 < bucket.val)
    (hCall : IdleCreditVault._settleApr0 u s = .success () t)
    (hPrincipal : Apr0Full.principal s u ≠ 0)
    (hPastEpoch : ¬ Apr0Full.requestEpoch s u ≥ Apr0Full.epoch s)
    (hNoPrincipalYet : Apr0Full.settledPrincipal s u = 0)
    (hNoInterestYet : Apr0Full.settledInterest s u = 0)
    (hRate : s.readMapUint 220 (Apr0Full.requestEpoch s u) =
      EVM.Uint256.div (EVM.Uint256.mul net 1000000000000000000) bucket) :
    Spec.Apr0PrincipalInterestOnce
        (Apr0Full.principal s u).val (Apr0Full.settledPrincipal t u).val
        (Apr0Full.settledInterest t u).val
        ((Apr0Full.principal s u).val * net.val / bucket.val) ∧
      Apr0Full.principal t u = 0 ∧ Apr0Full.requestEpoch t u = 0 :=
  G1Apr0.generated_settlement_with_realized_share bucket net hBucket hCall hPrincipal
    hPastEpoch hNoPrincipalYet hNoInterestYet hRate

/-- `APR0-1-EPOCH-HISTORY`, public stop then settlement (proven variant).

Assumptions: `InvFacts s`; `Apr0RateFresh s`; the CDO is not defaulted before
or after; external calls refine the deployment; there is open APR0 principal
(slot 218 > 0); cash mode; user `u` has a nonzero APR0 principal requested in
the current epoch; the public `stopEpoch ctx 0 interest` with `interest > 1`
succeeds (`s` to `t`); then `_settleApr0 u` succeeds on the strategy (`t` to
`settled`).

Conclusion: the stop's real APR0 preparation step computes a net APR0 interest
`net` (first component of `stopPrepareApr0HopValues`); the settlement credits
exactly the principal and at most
`floor(principal * net / total open principal of the epoch)` as interest; and
the request is cleared. -/
theorem apr0_public_stop_to_settlement
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256}
    {s t settled : ContractState} {u : Address}
    (hInv : InvFacts s) (hInterest : interest > 1)
    (hNotDefaulted : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hFresh : G1Apr0.Apr0RateFresh s)
    (hRefines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hOpenPrincipal : 0 < ((G1Apr0.strategyView s).readSlot 218).val)
    (hCash : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hStillNotDefaulted : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hPrincipal : Apr0Full.principal (G1Apr0.strategyView s) u ≠ 0)
    (hSameEpoch : Apr0Full.requestEpoch (G1Apr0.strategyView s) u =
      Apr0Full.epoch (G1Apr0.strategyView s))
    (hStop : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t)
    (hSettle : IdleCreditVault._settleApr0 u (G1Apr0.strategyView t) = .success () settled) :
    ∃ (v z : ContractState),
      Jrnl (skimState s (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      Spec.Apr0PrincipalInterestOnce
        (Apr0Full.principal (G1Apr0.strategyView s) u).val
        ((Apr0Full.settledPrincipal settled u).val -
          (Apr0Full.settledPrincipal (G1Apr0.strategyView t) u).val)
        ((Apr0Full.settledInterest settled u).val -
          (Apr0Full.settledInterest (G1Apr0.strategyView t) u).val)
        ((Apr0Full.principal (G1Apr0.strategyView s) u).val *
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).1.val /
          Apr0Full.epochPrincipalSum (G1Apr0.strategyView s) (Apr0Full.epoch (G1Apr0.strategyView s))) ∧
      Apr0Full.principal settled u = 0 ∧ Apr0Full.requestEpoch settled u = 0 :=
  G1Apr0.public_stop_immediate_settlement_under_facts_fresh hInv hInterest hNotDefaulted hFresh
    hRefines hOpenPrincipal hCash hStillNotDefaulted hPrincipal hSameEpoch hStop hSettle

/-- `APR0-1` witness with a positive allocation. On a real multi-epoch run
(two users, generated calls only), bucket = net = 50 and every hypothesis of
`apr0_settlement_once_with_realized_share` holds for user `10`. -/
theorem apr0_positive_allocation_witness :
    let bucket := (G1Apr0Witness.PositiveLater.beforeStop.enterHop
      StopWitness.cdoAddr StopWitness.stratAddr).readSlot 218
    let net := (apr0PreparationValues
      (G1Apr0Witness.PositiveLater.beforeStop.enterHop StopWitness.cdoAddr StopWitness.stratAddr)
      StopWitness.cdoAddr StopWitness.stratAddr StopWitness.tokAddr 100).1
    bucket = 50 ∧ net = 50 ∧ 0 < bucket.val ∧
    IdleCreditVault._settleApr0 (10 : Address) G1Apr0Witness.PositiveLater.beforeSettle =
      .success () G1Apr0Witness.PositiveLater.settled ∧
    Apr0Full.principal G1Apr0Witness.PositiveLater.beforeSettle 10 ≠ 0 ∧
    ¬ Apr0Full.requestEpoch G1Apr0Witness.PositiveLater.beforeSettle 10 ≥
      Apr0Full.epoch G1Apr0Witness.PositiveLater.beforeSettle ∧
    Apr0Full.settledPrincipal G1Apr0Witness.PositiveLater.beforeSettle 10 = 0 ∧
    Apr0Full.settledInterest G1Apr0Witness.PositiveLater.beforeSettle 10 = 0 ∧
    G1Apr0Witness.PositiveLater.beforeSettle.readMapUint 220
        (Apr0Full.requestEpoch G1Apr0Witness.PositiveLater.beforeSettle 10) =
      EVM.Uint256.div (EVM.Uint256.mul net 1000000000000000000) bucket :=
  G1Apr0Witness.PositiveLater.realized_share_nonvacuous

/-! ## 5. `LOSS-1`: explicit borrower loss allocation and BB-first waterfall

A registered loss `L` is split between pending withdrawals `Q` and active
capital `A`: pending gets `floor(L * Q / (A + Q))`, active gets the rest. Active
loss hits BB NAV first, then AA. -/

/-- `LOSS-1` counterexample (literal, unguarded statement). The two witness
states used below satisfy `InvFacts`, and the generated `_virtualPriceAux`,
called with `nav = 150 > lastNAV = 140` (interest offsets a registered loss),
returns a positive BB gain of `5` instead of subtracting the loss from
`lastNAVBB`. So "net NAV change = −L" fails when interest or fees settle in the
same stop; the proven variants state allocation and waterfall separately. -/
theorem loss1_unguarded_counterexample :
    InvFacts G2Loss.Witness.before ∧
    InvFacts G2Loss.APR0Witness.before ∧
    G2LossClosure.positiveNetGainCheck = true :=
  G2LossClosure.literal_unguarded_loss1_counterexample_invFacts

/-- Meaning of `positiveNetGainCheck` (checked by `rfl`). -/
example : G2LossClosure.positiveNetGainCheck =
    (match IdleCDOCreditVault._virtualPriceAux (2 : Address) 150 140 40 0 Loss1.bbState with
      | .success (_, gBB) _ => gBB == Core.Int256.ofInt 5
      | .revert _ _ => false) :=
  rfl

/-- `LOSS-1-ALLOC` (proven variant).

Assumptions: `InvFacts s`; external calls refine the deployment; no APR0
principal; `loss ≠ 0`; the public `stopEpochWithDuration ctx apr 0 duration loss`
(no interest override) succeeds.

Conclusion: with `Q = normalQ s` (current-epoch normal withdrawal receipts) and
`A` = the eligible active basis seen by the loss preview, the pending side
receives exactly `floor(loss * Q / (A + Q))` (its basis goes from `Q` to
`Q - pendingLoss`), and the active side receives `loss - pendingLoss`. -/
theorem loss1_pending_active_allocation (s : ContractState) (hInv : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr duration loss : Uint256} {t : ContractState}
    (hRefines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hNoApr0 : s.storageWords (.contractSlot (strategyOf s).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hLoss : loss ≠ 0)
    (hStop : IdleCDOEpochVariant.stopEpochWithDuration ctx apr 0 duration loss s = .success () t) :
    Spec.ExplicitLossAllocation loss.val (G2Loss.normalQ s)
      (Loss1Full.activeBasis s (strategyOf s) (tokenOf s)).val
      (G2Loss.normalQ s - (stopLossPreviewValue
        (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
        (strategyOf s) (tokenOf s) loss).1.val)
      (stopLossPreviewValue (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
        (strategyOf s) (tokenOf s) loss).2.val :=
  G2Loss.stopEpochWithDuration_allocation s hInv hRefines hNoApr0 hLoss hStop

/-- `LOSS-1` waterfall and conservation (proven variant). Six parts:
(1) BB absorbs `min(bbNav, L)`, AA the remainder; AA untouched when `L ≤ bbNav`.
(2) Tranche NAVs drop by exactly `L` in total when `L ≤ bbNav + aaNav`.
(3) The generated `_virtualPriceAux` applies the BB-first split to every
    negative accounting gain (`BBFirstAccounting`).
(4) Every successful public `stopEpochWithDuration` from an `InvFacts` state
    records loss prices only for completed epochs (`LossPriceEpochs`).
(5a) Allocation as in `loss1_pending_active_allocation` (no APR0 principal).
(5b) Allocation with APR0 principal: pending basis also counts open APR0
     principal and prepared net APR0 interest (`interest = 0` or `> 1`).
(6) Both witness states satisfy `InvFacts`, with normal bucket 20 and open APR0
    principal 20. -/
theorem loss1_bb_first_waterfall_and_conservation :
    -- (1) Waterfall split and seniority
    (∀ bbNavBefore loss : Nat,
      Spec.LossArithmetic.bbFirst bbNavBefore loss = min bbNavBefore loss ∧
      Spec.LossArithmetic.aaRemainder bbNavBefore loss =
        loss - Spec.LossArithmetic.bbFirst bbNavBefore loss ∧
      Spec.LossArithmetic.bbFirst bbNavBefore loss +
        Spec.LossArithmetic.aaRemainder bbNavBefore loss = loss ∧
      (loss ≤ bbNavBefore → Spec.LossArithmetic.bbFirst bbNavBefore loss = loss ∧
        Spec.LossArithmetic.aaRemainder bbNavBefore loss = 0) ∧
      (bbNavBefore < loss → Spec.LossArithmetic.bbFirst bbNavBefore loss = bbNavBefore ∧
        Spec.LossArithmetic.aaRemainder bbNavBefore loss = loss - bbNavBefore)) ∧
    -- (2) Tranche NAV conservation
    (∀ bbNavBefore aaNavBefore loss : Nat,
      loss ≤ bbNavBefore + aaNavBefore →
      (bbNavBefore - Spec.LossArithmetic.bbFirst bbNavBefore loss) +
          (aaNavBefore - Spec.LossArithmetic.aaRemainder bbNavBefore loss) =
        (bbNavBefore + aaNavBefore) - loss) ∧
    -- (3) Generated `_virtualPriceAux`: BB-first negative-gain waterfall
    (∀ (s : ContractState) (strat tok : Address), Loss1Full.BBFirstAccounting s strat tok) ∧
    -- (4) Public `stopEpochWithDuration`: loss prices only for completed epochs
    (∀ (s : ContractState), InvFacts s →
      ∀ (ctx : Contracts.ExecutableCallContext) (apr interest duration loss : Uint256)
        (t : ContractState),
        RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
        IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t →
        LossPriceEpochs t) ∧
    -- (5a) Explicit loss allocation, no APR0 principal
    (∀ (s : ContractState), InvFacts s →
      ∀ (ctx : Contracts.ExecutableCallContext) (apr duration loss : Uint256) (t : ContractState),
        RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
        s.storageWords (.contractSlot (strategyOf s).toNat
          IdleCreditVault.apr0TotalPrincipal.slot) = 0 →
        loss ≠ 0 →
        IdleCDOEpochVariant.stopEpochWithDuration ctx apr 0 duration loss s = .success () t →
        Spec.ExplicitLossAllocation loss.val (G2Loss.normalQ s)
          (Loss1Full.activeBasis s (strategyOf s) (tokenOf s)).val
          (G2Loss.normalQ s - (stopLossPreviewValue
            (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
            (strategyOf s) (tokenOf s) loss).1.val)
          (stopLossPreviewValue (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
            (strategyOf s) (tokenOf s) loss).2.val) ∧
    -- (5b) Explicit loss allocation with APR0 principal (normal + APR0 + net interest)
    (∀ (s : ContractState), InvFacts s →
      ∀ (ctx : Contracts.ExecutableCallContext) (apr interest duration loss : Uint256)
        (t : ContractState),
        RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
        s.storageWords (.contractSlot (strategyOf s).toNat
          IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 →
        (interest = 0 ∨ interest > 1) →
        loss ≠ 0 →
        IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t →
        let p := G2LossCombined.combinedPrefix s (strategyOf s) (tokenOf s) interest
        let w := p.enterHop p.thisAddress (strategyOf s)
        let q := G2Loss.normalQ s + openAPR0Sum s +
          (G2LossCombined.prepared s (strategyOf s) (tokenOf s) interest).1.val
        Spec.ExplicitLossAllocation loss.val q
          (lossActiveBasisValue w p.thisAddress (strategyOf s) (tokenOf s)).val
          (q - (stopLossPreviewValue p (strategyOf s) (tokenOf s) loss).1.val)
          (stopLossPreviewValue p (strategyOf s) (tokenOf s) loss).2.val) ∧
    -- (6) Non-vacuity of the `InvFacts` domain for both witnesses
    (InvFacts G2Loss.Witness.before ∧
      InvFacts G2Loss.APR0Witness.before ∧
      normalEpochBucket G2Loss.Witness.before 0 = 20 ∧
      openAPR0Sum G2Loss.APR0Witness.before = 20) :=
  G2LossClosure.loss1_waterfall_and_accounting_conservation

/-- `LOSS-1` witness. An `InvFacts` state with positive normal receipts where a
real `stopEpochWithDuration ctx 7 0 1 20` (loss 20) succeeds and satisfies the
allocation. -/
theorem loss1_joint_witness :
    ∃ s t,
      InvFacts s ∧
      RefinesPareto G2Loss.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.storageWords (.contractSlot (strategyOf s).toNat
        IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
      (20 : Uint256) ≠ 0 ∧ 0 < G2Loss.normalQ s ∧
      IdleCDOEpochVariant.stopEpochWithDuration G2Loss.Witness.ctx 7 0 1 20 s = .success () t ∧
      Spec.ExplicitLossAllocation 20 (G2Loss.normalQ s)
        (Loss1Full.activeBasis s (strategyOf s) (tokenOf s)).val
        (G2Loss.normalQ s - (stopLossPreviewValue
          (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
          (strategyOf s) (tokenOf s) 20).1.val)
        (stopLossPreviewValue (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
          (strategyOf s) (tokenOf s) 20).2.val :=
  G2Loss.Witness.joint_nonvacuity

/-- `LOSS-1` single-tranche fixed-rate settled-interest-before-loss witness.
On a single-tranche fixed-rate state where `expectedEpochInterest > pendingWithdrawFees`
and `normalQ s > 0`, `stopEpochWithDuration G2Loss.Witness.ctx 7 0 1 20` settles
interest before applying the loss allocation `(19, 19)`. -/
theorem loss1_single_tranche_fixed_rate_interest_before_loss_witness :
    ∃ s t,
      InvFacts s ∧
      RefinesPareto G2Loss.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      isSingleTrancheFixedRateValue s (strategyOf s) = true ∧
      s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot >
        s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot ∧
      s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
      (20 : Uint256) ≠ 0 ∧ 0 < G2Loss.normalQ s ∧
      IdleCDOEpochVariant.stopEpochWithDuration G2Loss.Witness.ctx 7 0 1 20 s = .success () t ∧
      Loss1Full.activeBasis s (strategyOf s) (tokenOf s) = 181 ∧
      stopLossPreviewValue (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
        (strategyOf s) (tokenOf s) 20 = (19, 19) ∧
      Spec.ExplicitLossAllocation 20 (G2Loss.normalQ s)
        (Loss1Full.activeBasis s (strategyOf s) (tokenOf s)).val
        (G2Loss.normalQ s - (stopLossPreviewValue
          (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
          (strategyOf s) (tokenOf s) 20).1.val)
        (stopLossPreviewValue (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
          (strategyOf s) (tokenOf s) 20).2.val :=
  G2Loss.Witness.single_tranche_fixed_rate_settled_interest_before_loss_witness

/-! ## 6. `RECOVERY-1`: one-time default finalization and shared recovery rate

After a default, `finalizeDefaultRecovery` runs once. It sets the shared
recovery rate `floor(R0 * 1e18 / T)` over the full receipt basis `T`, and the
reserve it records is backed by the strategy's underlying cash. -/

/-- `RECOVERY-1` boundary obstruction. There is an `InvFacts` state with
`defaulted = 1` where `pendingWithdraws = 49` but the normal claims sum to `50`,
so `DefaultReceiptLedger` fails. After default, `InvFacts` alone does not give
the receipt ledger; it is therefore a named assumption below. (This is an
interface obstruction on an admitted state, not a reachable Solidity
counterexample.) -/
theorem recovery1_boundary_obstruction :
    ∃ s : ContractState,
      InvFacts s ∧ s.readSlot IdleCDOEpochVariant.defaulted.slot = 1 ∧
      (s.storageWords (.contractSlot (strategyOf s).toNat 211)).val = 49 ∧
      G3Recovery.normalClaimSum s = 50 ∧ ¬ G3Recovery.DefaultReceiptLedger s :=
  G3RecoveryBoundaryObstruction.ledger_not_implied

/-- `RECOVERY-1-RECEIPTS-BACKED` (proven variant).

Assumptions: `InvFacts s`; `DefaultReceiptLedger s`; external calls refine the
deployment; the recovery `source` is not the strategy itself; strategy
`finalizeDefaultRecovery ctx recovered source` succeeds (strategy view of `s`
to `t`).

Conclusion:
(1) `OneTimeDefaultFinalization`: the CDO was defaulted, recovery was not
    finalized before (slot 225 = 0) and is finalized after; the total basis
    `T = receiptTotalBasis s` is positive; the recorded price (223) is
    `floor(reserve(222) * 1e18 / T)`.
(2) The same rate as `RecoveryMultiplier`.
(3) The reserve (222) is at most the strategy's underlying token balance.
(4) The normal claim bases at `t` still sum to `normalClaimSum s`.
(5) For every epoch `e`, the instant receipts at `t` (slot 228) sum to the
    instant bucket of `s`. -/
theorem recovery1_receipts_backed {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hInv : InvFacts s) (hLedger : G3Recovery.DefaultReceiptLedger s)
    (hRefines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hSource : strategyOf s ≠ source)
    (hFinalize : IdleCreditVault.finalizeDefaultRecovery ctx recovered source
      (G3Recovery.strategyView s) = .success nav t) :
    Spec.OneTimeDefaultFinalization
      (s.readSlot IdleCDOEpochVariant.defaulted.slot != 0)
      ((G3Recovery.strategyView s).readSlot 225 != 0) (t.readSlot 225 != 0)
      (t.readSlot 222).val (G3RecoveryClosure.receiptTotalBasis s) (t.readSlot 223).val ∧
    Spec.RecoveryMultiplier (t.readSlot 222).val (G3RecoveryClosure.receiptTotalBasis s) =
      some (t.readSlot 223).val ∧
    (t.readSlot 222).val ≤ (ClaimCore.ubal t (tokenOf s) (strategyOf s)).val ∧
    (∑ u : Fin (2 ^ 160), (epochClaimBasis t (Core.Address.ofNat u.val)
      ((G3Recovery.strategyView s).readSlot 216)).val) = G3Recovery.normalClaimSum s ∧
    ∀ e : Uint256, (∑ u : Fin (2 ^ 160), (t.readMapChain 228 [u.val, e.val] 0).val) =
      instantEpochBucket s e :=
  G3RecoveryClosure.recovery_receipts_backed hInv hLedger hRefines hSource hFinalize

/-- `RECOVERY-1-RECEIPTS-BACKED`, ledger form (proven variant). Same conclusion
as `recovery1_receipts_backed`, with `DefaultReceiptLedger` replaced by two
concrete facts: the pending ledger equality (211 = current normal bucket + open
APR0 principal) and a zero APR0 rate for the current epoch. -/
theorem recovery1_receipts_backed_of_pending {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hInv : InvFacts s)
    (hPending : (s.storageWords (.contractSlot (strategyOf s).toNat 211)).val =
      normalEpochBucket s (s.storageWords (.contractSlot (strategyOf s).toNat 216)) +
        openAPR0Sum s)
    (hZeroRate : (G3Recovery.strategyView s).readMapUint 220
      ((G3Recovery.strategyView s).readSlot 216) = 0)
    (hRefines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hSource : strategyOf s ≠ source)
    (hFinalize : IdleCreditVault.finalizeDefaultRecovery ctx recovered source
      (G3Recovery.strategyView s) = .success nav t) :
    Spec.OneTimeDefaultFinalization
      (s.readSlot IdleCDOEpochVariant.defaulted.slot != 0)
      ((G3Recovery.strategyView s).readSlot 225 != 0) (t.readSlot 225 != 0)
      (t.readSlot 222).val (G3RecoveryClosure.receiptTotalBasis s) (t.readSlot 223).val ∧
    Spec.RecoveryMultiplier (t.readSlot 222).val (G3RecoveryClosure.receiptTotalBasis s) =
      some (t.readSlot 223).val ∧
    (t.readSlot 222).val ≤ (ClaimCore.ubal t (tokenOf s) (strategyOf s)).val ∧
    (∑ u : Fin (2 ^ 160), (epochClaimBasis t (Core.Address.ofNat u.val)
      ((G3Recovery.strategyView s).readSlot 216)).val) = G3Recovery.normalClaimSum s ∧
    ∀ e : Uint256, (∑ u : Fin (2 ^ 160), (t.readMapChain 228 [u.val, e.val] 0).val) =
      instantEpochBucket s e :=
  G3RecoveryClosure.recovery_receipts_backed_of_pending_and_zero_rate hInv hPending hZeroRate
    hRefines hSource hFinalize

/-- `RECOVERY-1-RECEIPTS-BACKED`, public CDO entrypoint form (proven variant).
Lifts `recovery1_receipts_backed` directly to a successful call of the public
CDO entrypoint `IdleCDOEpochVariant.finalizeDefault ctx recovered source` without
assuming any strategy execution or post-state invariant. -/
theorem recovery1_cdo_finalizeDefault_receipts_backed {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered : Uint256}
    (hInv : InvFacts s) (hLedger : G3Recovery.DefaultReceiptLedger s)
    (hRefines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hSource : strategyOf s ≠ source)
    (hFinalize : IdleCDOEpochVariant.finalizeDefault ctx recovered source s = .success () t) :
    Spec.OneTimeDefaultFinalization
      (s.readSlot IdleCDOEpochVariant.defaulted.slot != 0)
      ((G3Recovery.strategyView s).readSlot 225 != 0)
      (t.storageWords (.contractSlot (strategyOf s).toNat 225) != 0)
      (t.storageWords (.contractSlot (strategyOf s).toNat 222)).val
      (G3RecoveryClosure.receiptTotalBasis (Steps.skimState s (tokenOf s)))
      (t.storageWords (.contractSlot (strategyOf s).toNat 223)).val ∧
    Spec.RecoveryMultiplier
      (t.storageWords (.contractSlot (strategyOf s).toNat 222)).val
      (G3RecoveryClosure.receiptTotalBasis (Steps.skimState s (tokenOf s))) =
      some (t.storageWords (.contractSlot (strategyOf s).toNat 223)).val ∧
    (t.storageWords (.contractSlot (strategyOf s).toNat 222)).val ≤
      (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val :=
  G3RecoveryClosure.cdo_finalizeDefault_receipts_backed hInv hLedger hRefines hSource hFinalize

/-- `RECOVERY-1` witness. An `InvFacts` state with two distinct receipt holders
(normal receipts 20 and 30 at epoch 1) where the public CDO `finalizeDefault`
succeeds. -/
theorem recovery1_public_witness :
    ∃ s t : ContractState,
      InvFacts s ∧
      RefinesPareto G3RecoveryWitness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      IdleCDOEpochVariant.finalizeDefault G3RecoveryWitness.ctx 1 G3RecoveryWitness.owner s =
        .success () t ∧
      normalReceipt s G3RecoveryWitness.first 1 = 20 ∧
      normalReceipt s G3RecoveryWitness.second 1 = 30 ∧
      G3RecoveryWitness.first ≠ G3RecoveryWitness.second :=
  G3RecoveryWitness.public_joint_nonvacuity

/-! ## 7. `CLAIM-1`: single-use, cross-user isolated, reserve-backed claims

A successful claim pays the caller's entitlement once, clears the receipt,
leaves every other user's receipts and balances unchanged, and keeps the
recovery reserve backed by cash. In the statements below, `s.sender` is the
claiming user, `a` is the strategy view of `s`, and `recPayout` is the recovery
part of the payout. -/

/-- `CLAIM-1` counterexample. Without the reserve-backing clause, a user with a
valid funded receipt (`withdrawsRequests[user] = 1`) and enough strategy cash
(`1`) still cannot claim: reserve `2 > 1` makes `balance - reserve` underflow,
so strategy `claimWithdrawRequest` always reverts. This is why `InvFacts`
contains `ReserveBound`. -/
theorem claim1_unbacked_reverts_counterexample :
    let ctx := Links.paretoCtx (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3)
    let user := Core.Address.ofNat 1
    let s := G4Claim.unbackedFundedState
    ¬ InstantClaimClosure.ActiveReserveBound s ∧
    s.readMap 209 user = 1 ∧
    ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress = 1 ∧
    s.readSlot 222 = 2 ∧
    (∀ amount t, IdleCreditVault.claimWithdrawRequest ctx user s ≠ .success amount t) :=
  G4Claim.unbacked_funded_claim_reverts_CE

/-- `CLAIM-1-SINGLE-USE-RESERVE-BACKED`, normal claims (proven variant).

Assumption: `InvFacts s`, and CDO `claimWithdrawRequest` succeeds (`s` to `t`).

Conclusion: `ReserveBound` holds before and after, and the CDO call is the
strategy `claimWithdrawRequest` (paying `amount`) with:
(a) single use: the caller's receipt is cleared (post-default request 227, or
    withdraw request 209 and marker 215, plus the default-epoch receipt 226 and
    the matching `pendingWithdraws` decrement);
(b) cross-user isolation: for every `other ≠ sender`, receipts
    209/210/215/227/226/228/219, share balance 101, and (if `other` is not the
    strategy) underlying balance are unchanged;
(c) the reserve (222) decreases by exactly `recPayout` and
    `RecoveryReserveConservation` holds against the strategy's cash.
A second call pays nothing: `G4Claim.strategy_claimWithdrawRequest_second_call_zero`. -/
theorem claim1_normal_single_use_reserve_backed
    {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {v : Unit}
    (hInv : InvFacts s)
    (hClaim : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) :
    ReserveBound s ∧
    ReserveBound t ∧
    (∃ amount q,
      let a := s.enterHop s.thisAddress (strategyOf s)
      let recPayout := withdrawRecoveryPayout a s.sender
      IdleCreditVault.claimWithdrawRequest ctx s.sender a = .success amount q ∧
      t = s.exitHop q s.thisAddress (strategyOf s) ∧
      -- (a) Single-use receipt clearing in t's parked strategy storage:
      ((s.storageWords (.contractSlot (strategyOf s).toNat 225) ≠ 0 ∧
        s.storageWords (.scoped (strategyOf s).toNat (.map 227 s.sender)) ≠ 0 ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 227 s.sender)) = 0) ∨
       ((s.storageWords (.contractSlot (strategyOf s).toNat 225) = 0 ∨
         s.storageWords (.scoped (strategyOf s).toNat (.map 227 s.sender)) = 0) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 209 s.sender)) = 0 ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 215 s.sender)) = 0 ∧
        (s.storageWords (.contractSlot (strategyOf s).toNat 225) ≠ 0 →
         defaultedBasis a s.sender ≠ 0 →
          t.storageWords (.scoped (strategyOf t).toNat
            (.mapChain 226 [s.sender.toNat, (s.storageWords (.contractSlot (strategyOf s).toNat 224)).val] 0)) = 0 ∧
          t.storageWords (.contractSlot (strategyOf t).toNat 211) =
            s.storageWords (.contractSlot (strategyOf s).toNat 211) - defaultedBasis a s.sender))) ∧
      -- (b) Cross-user frame for any other ≠ s.sender:
      (∀ other : Address, other ≠ s.sender →
        t.storageWords (.scoped (strategyOf t).toNat (.map 209 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 209 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 210 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 210 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 215 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 215 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 227 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 227 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 101 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 101 other)) ∧
        (∀ ep off, t.storageWords (.scoped (strategyOf t).toNat (.mapChain 226 [other.toNat, ep] off)) =
          s.storageWords (.scoped (strategyOf s).toNat (.mapChain 226 [other.toNat, ep] off))) ∧
        (∀ ep off, t.storageWords (.scoped (strategyOf t).toNat (.mapChain 228 [other.toNat, ep] off)) =
          s.storageWords (.scoped (strategyOf s).toNat (.mapChain 228 [other.toNat, ep] off))) ∧
        (∀ off, t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [other.toNat] off)) =
          s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [other.toNat] off))) ∧
        (other ≠ strategyOf s → ClaimCore.ubal t (tokenOf t) other = ClaimCore.ubal s (tokenOf s) other)) ∧
      -- (c) Reserve conservation & exact reserve decrement:
      t.storageWords (.contractSlot (strategyOf t).toNat 222) =
        s.storageWords (.contractSlot (strategyOf s).toNat 222) - recPayout ∧
      Spec.RecoveryReserveConservation
        (s.storageWords (.contractSlot (strategyOf s).toNat 222)).val
        (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val
        recPayout.val
        (ClaimCore.ubal t (tokenOf t) (strategyOf t)).val) :=
  G4Claim.claim1_cdo_claimWithdrawRequest hInv hClaim

/-- `CLAIM-1-SINGLE-USE-RESERVE-BACKED`, instant claims (proven variant).

Assumption: `InvFacts s`, and CDO `claimInstantWithdrawRequest` succeeds.

Conclusion: `ReserveBound` holds before and after, and the CDO call is the
strategy `claimInstantWithdrawRequest` with:
(a) single use: the instant request (210) is cleared; after a finalized default
    with instant recovery enabled (225 ≠ 0, 1225001 ≠ 0), the default-epoch
    instant receipt (228) is cleared and `pendingInstantWithdraws` (212) and the
    epoch bucket (229) drop by the user's basis;
(b) cross-user isolation, as for normal claims;
(c) exact reserve decrement and `RecoveryReserveConservation`.
A second call pays nothing: `G4Claim.strategy_claimInstantWithdrawRequest_second_call_zero`. -/
theorem claim1_instant_single_use_reserve_backed
    {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {v : Unit}
    (hInv : InvFacts s)
    (hClaim : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) :
    ReserveBound s ∧
    ReserveBound t ∧
    (∃ q,
      let a := s.enterHop s.thisAddress (strategyOf s)
      let recPayout := instantRecoveryPayout a s.sender
      IdleCreditVault.claimInstantWithdrawRequest ctx s.sender a = .success () q ∧
      t = s.exitHop q s.thisAddress (strategyOf s) ∧
      -- (a) Single-use receipt clearing in t's parked strategy storage:
      t.storageWords (.scoped (strategyOf t).toNat (.map 210 s.sender)) = 0 ∧
      (s.storageWords (.contractSlot (strategyOf s).toNat 225) ≠ 0 ∧
       s.storageWords (.contractSlot (strategyOf s).toNat 1225001) ≠ 0 →
        t.storageWords (.scoped (strategyOf t).toNat
          (.mapChain 228 [s.sender.toNat, (s.storageWords (.contractSlot (strategyOf s).toNat 224)).val] 0)) = 0 ∧
        t.storageWords (.contractSlot (strategyOf t).toNat 212) =
          (if defaultInstantBasis a s.sender = 0 then s.storageWords (.contractSlot (strategyOf s).toNat 212)
           else if s.storageWords (.contractSlot (strategyOf s).toNat 212) ≤ defaultInstantBasis a s.sender then 0
           else s.storageWords (.contractSlot (strategyOf s).toNat 212) - defaultInstantBasis a s.sender) ∧
        t.storageWords (.scoped (strategyOf t).toNat
          (.mapUint 229 (s.storageWords (.contractSlot (strategyOf s).toNat 224)))) =
          (if defaultInstantBasis a s.sender = 0 then
             s.storageWords (.scoped (strategyOf s).toNat
               (.mapUint 229 (s.storageWords (.contractSlot (strategyOf s).toNat 224))))
           else
             s.storageWords (.scoped (strategyOf s).toNat
               (.mapUint 229 (s.storageWords (.contractSlot (strategyOf s).toNat 224)))) -
               defaultInstantBasis a s.sender)) ∧
      -- (b) Cross-user frame for any other ≠ s.sender:
      (∀ other : Address, other ≠ s.sender →
        t.storageWords (.scoped (strategyOf t).toNat (.map 209 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 209 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 210 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 210 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 215 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 215 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 227 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 227 other)) ∧
        t.storageWords (.scoped (strategyOf t).toNat (.map 101 other)) =
          s.storageWords (.scoped (strategyOf s).toNat (.map 101 other)) ∧
        (∀ ep off, t.storageWords (.scoped (strategyOf t).toNat (.mapChain 226 [other.toNat, ep] off)) =
          s.storageWords (.scoped (strategyOf s).toNat (.mapChain 226 [other.toNat, ep] off))) ∧
        (∀ ep off, t.storageWords (.scoped (strategyOf t).toNat (.mapChain 228 [other.toNat, ep] off)) =
          s.storageWords (.scoped (strategyOf s).toNat (.mapChain 228 [other.toNat, ep] off))) ∧
        (∀ off, t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [other.toNat] off)) =
          s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [other.toNat] off))) ∧
        (other ≠ strategyOf s → ClaimCore.ubal t (tokenOf t) other = ClaimCore.ubal s (tokenOf s) other)) ∧
      -- (c) Reserve conservation & exact reserve decrement:
      t.storageWords (.contractSlot (strategyOf t).toNat 222) =
        s.storageWords (.contractSlot (strategyOf s).toNat 222) - recPayout ∧
      Spec.RecoveryReserveConservation
        (s.storageWords (.contractSlot (strategyOf s).toNat 222)).val
        (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val
        recPayout.val
        (ClaimCore.ubal t (tokenOf t) (strategyOf t)).val) :=
  G4Claim.claim1_cdo_claimInstantWithdrawRequest hInv hClaim

/-- `CLAIM-1` witness. An `InvFacts` state where the sender has a funded receipt
of 200; the real CDO and strategy claims succeed, pay 200, clear the receipt,
and keep `ReserveBound` before and after. -/
theorem claim1_normal_funded_witness :
    ∃ (s t q : ContractState) (amount : Uint256),
      InvFacts s ∧
      RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      amount = 200 ∧
      s.storageWords (.scoped (strategyOf s).toNat (.map 209 s.sender)) = 200 ∧
      IdleCDOEpochVariant.claimWithdrawRequest Steps.Witness.ctx s = .success () t ∧
      IdleCreditVault.claimWithdrawRequest Steps.Witness.ctx s.sender
        (s.enterHop s.thisAddress (strategyOf s)) = .success amount q ∧
      t = s.exitHop q s.thisAddress (strategyOf s) ∧
      t.storageWords (.scoped (strategyOf t).toNat (.map 209 s.sender)) = 0 ∧
      ReserveBound s ∧
      ReserveBound t :=
  G4Claim.Witness.claim1_normal_funded_joint_witness

/-! ## 8. `INV-1`: invariant established at deployment and preserved

`InvFacts` (Section 0) holds after a fresh deployment and is preserved by the
public entrypoints. -/

/-- `INV-1` establishment. From fresh (all-zero) storage, if the generated
deployment sequence `Deployment.run` succeeds with pairwise-distinct, nonzero
contract addresses, then the resulting state (seen as the owner calling the
CDO) satisfies `InvFacts` and has no normal receipt for a future epoch. -/
theorem inv1_established_at_deployment
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hFresh : Deployment.Fresh s)
    (hOwnerStrategy : owner ≠ strategy) (hOwnerCdo : owner ≠ cdo)
    (hCdoStrategy : cdo ≠ strategy) (hCdoToken : cdo ≠ token)
    (hCdoAA : cdo ≠ aa) (hCdoBB : cdo ≠ bb) (hStrategyToken : strategy ≠ token)
    (hAAOwner : aa ≠ owner) (hBBOwner : bb ≠ owner)
    (hCdoNonzero : cdo ≠ zeroAddress) (hStrategyNonzero : strategy ≠ zeroAddress)
    (hTokenOwner : token ≠ owner)
    (hTranches : aa ≠ bb)
    (hFreshTranches : aa ≠ token ∧ aa ≠ strategy ∧ bb ≠ token ∧ bb ≠ strategy)
    (hDeploy : Deployment.run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    InvFacts (t.enterHop owner cdo) ∧ InvLedger.NoFutureNormalReceipts (t.enterHop owner cdo) :=
  InvLedger.run_InvFacts_noFuture cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hFresh hOwnerStrategy hOwnerCdo hCdoStrategy hCdoToken
    hCdoAA hCdoBB hStrategyToken hAAOwner hBBOwner hCdoNonzero hStrategyNonzero hTokenOwner
    hTranches hFreshTranches hDeploy

/-- `INV-1` preservation by `finalizeDefault`. If `FinalizeInvD` (closure
invariant + no strategy self-allowance) and collected instant reserve backing
hold, and CDO `finalizeDefault` succeeds, then `FinalizeInvD` and
`EpochClosureInvD` hold after. -/
theorem inv1_preserved_by_finalizeDefault {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hInv : FinalizeInvD s) (hCollected : CollectedInstantReserveBacking s)
    (hRefines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hFinalize : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    FinalizeInvD t ∧ EpochClosureInvD t :=
  cdo_finalizeDefault_preserves_FinalizeInvD hInv hCollected hRefines hFinalize

/-- `INV-1` preservation by normal claims. Under `ClosureInvD`, a successful CDO
`claimWithdrawRequest` preserves `StampCurrent` (APR0 request markers). -/
theorem inv1_preserved_by_claims {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {v : Unit}
    (hInv : ClosureInvD s) (hStamp : StampCurrent s)
    (hClaim : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) :
    StampCurrent t :=
  InvClaimsStamp.cdo_claim_preserves_StampCurrent hInv hStamp hClaim

/-- `INV-1` step harness (conditional). Given the per-entrypoint preservation
obligations `InvFactsStepObligations` (one field per public CDO, strategy and
tranche entrypoint: each maps `LedgerInv s` to `LedgerInv t` on success), any
successful public step `EpochPublicStep s t` from a `LedgerInv` state ends in an
`InvFacts` state. This theorem is a harness: it is only as strong as the
supplied obligations. -/
theorem inv1_preserved_by_ledger_step (obligations : InvLedger.InvFactsStepObligations)
    {s t : ContractState}
    (hInv : InvLedger.LedgerInv s) (hStep : EpochPublicStep s t) :
    InvFacts t :=
  InvLedger.InvFacts_step_facts obligations hInv hStep

/-! ## Constrained Boundary & Counterexample Theorems -/

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- `LOSS-1` constrained zero-supply / ordering boundary on full generated `_stopEpoch`:
At `440fe500bf`, `_stopEpoch` with `_lossAmount = 20` on `DualWitness.state` (`supplyBB = 0`,
`lastNAVBB = 40`, `pending = 20`, `active = 100`) allocates `pendingLoss = 3` and
`activeLoss = 17` (`stopLossPreviewValue = (17, 17)`). Because `supplyBB = 0` inside
`_virtualPriceAux`, the negative-gain waterfall cannot write down `BB`, so `lastNAVBB`
remains `40` (rather than `40 - 17 = 23`), refuting the unguarded literal subtraction
formula `lastNAVBB_after = lastNAVBB_before - activeLoss`. -/
theorem loss1_interest_before_loss_counterexample_stopEpoch :
    IdleCDOEpochVariant._stopEpoch StopFundedWitness.ctx 7 0 20 Loss1Full.DualWitness.state =
      .success () Loss1Full.DualWitness.finished ∧
    Loss1Full.DualWitness.state.readSlot IdleCDOEpochVariant.lastNAVBB.slot = 40 ∧
    stopLossPreviewValue
      (stopLossCashPrefixState Loss1Full.DualWitness.state
        StopWitness.stratAddr StopWitness.tokAddr)
      StopWitness.stratAddr StopWitness.tokAddr 20 = (17, 17) ∧
    Loss1Full.DualWitness.finished.readSlot IdleCDOEpochVariant.lastNAVBB.slot = 40 ∧
    Loss1Full.DualWitness.finished.readSlot IdleCDOEpochVariant.lastNAVBB.slot ≠
      EVM.Uint256.sub (Loss1Full.DualWitness.state.readSlot IdleCDOEpochVariant.lastNAVBB.slot)
        (stopLossPreviewValue
          (stopLossCashPrefixState Loss1Full.DualWitness.state
            StopWitness.stratAddr StopWitness.tokAddr)
          StopWitness.stratAddr StopWitness.tokAddr 20).2 :=
  G2LossClosure.literal_unguarded_loss1_counterexample_stopEpoch

/-- `CE-4` constrained configuration gate (`isAYSActive` enabled):
In Pareto's intended 2-tranche configuration where `isAYSActive` is enabled
(`(s.readSlot IdleCDOEpochVariant.isAYSActive.slot == 0) = false`, i.e. `_isAYSActive != 0`),
`IdleCDOEpochVariant.depositDuringEpoch` always reverts at the L658–669 `_checkNotAllowed`
gate (`_isAYSActive != 0`) and never succeeds. -/
theorem ce4_depositDuringEpoch_reverts_when_AYS_active
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address)
    (s t : ContractState) (v : Uint256)
    (hAYS : (s.readSlot IdleCDOEpochVariant.isAYSActive.slot == 0) = false) :
    IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s ≠ .success v t := by
  open ParetoCreditVault.Audit.Common.Exec in
  intro h
  unfold IdleCDOEpochVariant.depositDuringEpoch at h
  gaddrK aaT haa
  ggetK e1 h1
  ggetK e2 h2
  split at h
  · peel _rev _sr hrev
    exact absurd hrev revertCustomError_not_success
  · peelu
    gaddrK strat0 hstrat0
    peel sf s1 hsf
    have ⟨hsf_false, hs1⟩ : sf = false ∧ s1 = s := by
      unfold IdleCDOEpochVariant._isSingleTrancheFixedRate at hsf
      rw [bindM_success] at hsf; obtain ⟨pb, sA, hpb, hsf⟩ := hsf
      obtain ⟨_, hsA⟩ := getStorage_inv hpb
      rw [hsA] at hsf
      rw [bindM_success] at hsf; obtain ⟨ays, sB, hays, hsf⟩ := hsf
      obtain ⟨haysv, hsB⟩ := getStorage_inv hays
      rw [hsB] at hsf
      rw [bindM_success] at hsf; obtain ⟨bbEn, sC, hbbEn, hsf⟩ := hsf
      obtain ⟨_, hsC⟩ := getStorage_inv hbbEn
      rw [hsC] at hsf
      have hays_ne : (ays != 0) = true := by
        rw [haysv]
        simpa [bne] using hAYS
      simp only [hays_ne, Bool.or_true, Bool.true_or, if_true] at hsf
      obtain ⟨hsfv, hs1eq⟩ := pure_success.mp hsf
      exact ⟨hsfv.symm, hs1eq.symm⟩
    rw [hsf_false, hs1] at h
    ggetK run hrun
    peel now s2 hnow
    obtain ⟨_, hs2⟩ := ParetoCreditVault.Audit.Common.Exec.blockTimestamp_inv hnow
    rw [hs2] at h
    ggetK eed heed
    peel _g s3 hg
    obtain ⟨hgb, _⟩ := Steps.checkNotAllowed_success hg
    simp at hgb

/-- `CE-4` constrained accounting preservation (`lastNAVAA` updated by `amount` without reading `priceAA`):
1. General projection (`Steps.depositDuringEpoch_lastNAVAA`): for any successful
   `IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t` on a wired CDO with
   zero keyring, `t.readSlot lastNAVAASlot` is updated from the pre-deposit accounting checkpoint
   `uaNewNavAA (skimState s tok) strat tok` by adding `amount` on an AA deposit (and `0` on a BB
   deposit), while `t.readSlot priceAASlot` remains at the pre-deposit accounting value
   (`Steps.depositDuringEpoch_priceAA`) because `_mintShares` updates `lastNAVAA` by `amount`
   without reading or repricing `priceAA`.
2. Concrete `CE-4` witness (`Invariant.depositDuringEpoch_can_break_AP1`): on the `CE-4` witness
   where `depositDuringEpoch` of `1e6` into AA breaks the `A-P1` checkpoint
   (`lastNAVAA * 1e18 < priceAA * supplyAA`) due to interest-bearing share minting, `lastNAVAA`
   still increases by the exact `amount` (`1e6`), explaining why at `managementFee = 0` a transient
   saved-price drop does not reduce `stopEpoch` settlement NAV. -/
theorem ce4_depositDuringEpoch_preserves_lastNAVAA_accounting :
    (∀ {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
      {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256},
      RefinesPareto ctx s.thisAddress strat tok →
      CdoWired strat tok aa bb s →
      s.readAddrSlot keyringSlot = zeroAddress →
      IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t →
      t.readSlot lastNAVAASlot =
        (if amount == 0 then s.readSlot lastNAVAASlot
         else if tr == s.readAddrSlot aaTrancheSlot then
           EVM.Uint256.add (uaNewNavAA (skimState s tok) strat tok) amount
         else uaNewNavAA (skimState s tok) strat tok) ∧
      t.readSlot priceAASlot =
        (if amount == 0 then s.readSlot priceAASlot
         else if uaShutdown (skimState s tok) strat tok && uaNav (skimState s tok) strat tok == 0 then 0
         else (uaAA (skimState s tok) strat tok).1)) ∧
    (∃ s t v,
      RefinesPareto Steps.Witness.ctx s.thisAddress Steps.Witness.strat Steps.Witness.tok ∧
      CdoWired Steps.Witness.strat Steps.Witness.tok Steps.Witness.aa Steps.Witness.bb s ∧
      DeploymentWiring s ∧
      Checkpoint s Steps.Witness.aa Steps.priceAASlot Steps.lastNAVAASlot ∧
      IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t ∧
      t.readSlot Steps.lastNAVAASlot =
        EVM.Uint256.add
          (uaNewNavAA (skimState s Steps.Witness.tok) Steps.Witness.strat Steps.Witness.tok)
          1000000 ∧
      0 < (Price1Proof.supplyOf t Steps.Witness.aa).val ∧
      (t.readSlot Steps.lastNAVAASlot).val * 10 ^ 18 <
        (t.readSlot Steps.priceAASlot).val * (Price1Proof.supplyOf t Steps.Witness.aa).val ∧
      ¬ Checkpoint t Steps.Witness.aa Steps.priceAASlot Steps.lastNAVAASlot) := by
  refine ⟨?_, ?_⟩
  · intro ctx strat tok aa bb amount tr s t v href hw hkey h
    exact ⟨Steps.depositDuringEpoch_lastNAVAA href hw hkey h,
      Steps.depositDuringEpoch_priceAA href hw hkey h⟩
  · obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB Invariant.CE4.succeeds_true
    have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
    have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
    have hkey : Invariant.CE4.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
    have hnav := Steps.depositDuringEpoch_lastNAVAA href Invariant.CE4.before_wired hkey h
    have haa : (Steps.Witness.aa == Invariant.CE4.before.readAddrSlot Steps.aaTrancheSlot) = true := by
      decide +kernel
    have hnz : ((1000000 : Uint256) == 0) = false := by decide +kernel
    rw [if_neg (by simpa using hnz), if_pos haa] at hnav
    have hJ := (Steps.depositDuringEpoch_success href Invariant.CE4.before_wired hkey h).2.2.2.2
    refine ⟨Invariant.CE4.before, t, v, href, Invariant.CE4.before_wired,
      Invariant.CE4.before_deployment, Invariant.CE4.before_checkpoint, h, hnav, ?_, ?_, ?_⟩
    · rw [hJ]; exact Invariant.CE4.summary_nonempty_and_inequality_violation.1
    · rw [hJ]; exact Invariant.CE4.summary_nonempty_and_inequality_violation.2
    · intro hc
      apply Invariant.CE4.summary_breaks_checkpoint
      rw [hJ] at hc
      exact hc

/-- Concrete 2-tranche buffer pre-state on `Price1.base`:
`navBase = 2,000,000,000,054` is split into `lastNAVAA = 1,500,000,000,054` and
`lastNAVBB = 500,000,000,000` (`> mgmtFee = 20,000,000,000`), with coherent floor
prices `priceAA` and `priceBB` (`supplyAA = supplyBB = 26`). -/
def preStateTwoTrancheBuffer : ContractState :=
  let navAA : Uint256 := 1500000000054
  let navBB : Uint256 := 500000000000
  let s1 := ContractState.writeSlot Price1.base IdleCDOCreditVault.lastNAVAA.slot navAA
  let s2 := ContractState.writeSlot s1 IdleCDOCreditVault.lastNAVBB.slot navBB
  let s3 := ContractState.writeSlot s2 IdleCDOCreditVault.priceAA.slot
    (navAA * 1000000000000000000 / Price1.supplyBase)
  ContractState.writeSlot s3 IdleCDOCreditVault.priceBB.slot
    (navBB * 1000000000000000000 / Price1.supplyBase)

/-- Concrete 2-tranche buffer pre-state with a tiny `BB` balance on `Price1.base`:
`navBase = 2,000,000,000,054` is split into `lastNAVAA = 2,000,000,000,000` and
`lastNAVBB = 54` (`0 < 54 ≤ mgmtFee = 20,000,000,000`), with `skipDefaultCheck = 0`. -/
def preStateTinyBB : ContractState :=
  let navAA : Uint256 := 2000000000000
  let navBB : Uint256 := 54
  let s1 := ContractState.writeSlot Price1.base IdleCDOCreditVault.lastNAVAA.slot navAA
  let s2 := ContractState.writeSlot s1 IdleCDOCreditVault.lastNAVBB.slot navBB
  let s3 := ContractState.writeSlot s2 IdleCDOCreditVault.priceAA.slot
    (navAA * 1000000000000000000 / Price1.supplyBase)
  ContractState.writeSlot s3 IdleCDOCreditVault.priceBB.slot
    (navBB * 1000000000000000000 / Price1.supplyBase)

def twoTrancheBufferRun : ContractResult Bool :=
  (IdleCDOCreditVault._updateAccounting Price1.ctx).run preStateTwoTrancheBuffer

def twoTrancheBufferCheck : Bool :=
  match twoTrancheBufferRun with
  | .success b s' =>
    !b &&
    decide ((preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.unclaimedFees.slot).val <
      (s'.readSlot IdleCDOCreditVault.unclaimedFees.slot).val) &&
    decide ((s'.readSlot IdleCDOCreditVault.lastNAVAA.slot).val <
      (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.lastNAVAA.slot).val) &&
    decide ((s'.readSlot IdleCDOCreditVault.priceAA.slot).val <
      (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.priceAA.slot).val) &&
    decide ((s'.readSlot IdleCDOCreditVault.lastNAVBB.slot).val <
      (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.lastNAVBB.slot).val) &&
    decide ((s'.readSlot IdleCDOCreditVault.priceBB.slot).val <
      (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.priceBB.slot).val) &&
    decide ((s'.readSlot IdleCDOCreditVault.lastNAVAA.slot).val +
      (s'.readSlot IdleCDOCreditVault.lastNAVBB.slot).val +
      ((s'.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
        (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.unclaimedFees.slot).val) =
      (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.lastNAVAA.slot).val +
        (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.lastNAVBB.slot).val)
  | .revert _ _ => false

theorem twoTrancheBufferCheck_true : twoTrancheBufferCheck = true := by decide

/-- `MGMT-BB-1` remediation witness at `440fe500bf` on generated `IdleCDOCreditVault._updateAccounting`:
When both `AA` and `BB` tranches are active during the buffer (`0 < supplyAA`, `0 < supplyBB`),
`_updateAccounting` accrues `mgmtFee = 20,000,000,000` into `unclaimedFees` and deducts it
pro-rata across both `AA` and `BB` (`lastNAVAA`, `priceAA`, `lastNAVBB`, and `priceBB` all
strictly decrease in proportion to tranche NAV, conserving total NAV + fees). -/
theorem price1_managementFee_pro_rata_split_witness :
    ∃ s' : ContractState,
      (IdleCDOCreditVault._updateAccounting Price1.ctx).run preStateTwoTrancheBuffer =
        .success false s' ∧
      (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.unclaimedFees.slot).val <
        (s'.readSlot IdleCDOCreditVault.unclaimedFees.slot).val ∧
      (s'.readSlot IdleCDOCreditVault.lastNAVAA.slot).val <
        (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.lastNAVAA.slot).val ∧
      (s'.readSlot IdleCDOCreditVault.priceAA.slot).val <
        (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.priceAA.slot).val ∧
      (s'.readSlot IdleCDOCreditVault.lastNAVBB.slot).val <
        (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.lastNAVBB.slot).val ∧
      (s'.readSlot IdleCDOCreditVault.priceBB.slot).val <
        (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.priceBB.slot).val ∧
      (s'.readSlot IdleCDOCreditVault.lastNAVAA.slot).val +
        (s'.readSlot IdleCDOCreditVault.lastNAVBB.slot).val +
        ((s'.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
          (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.unclaimedFees.slot).val) =
        (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.lastNAVAA.slot).val +
          (preStateTwoTrancheBuffer.readSlot IdleCDOCreditVault.lastNAVBB.slot).val := by
  have h : twoTrancheBufferCheck = true := twoTrancheBufferCheck_true
  unfold twoTrancheBufferCheck at h
  revert h
  match hr : twoTrancheBufferRun with
  | .success b s' =>
    intro h
    cases b
    · simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨s', hr, h1, h2, h3, h4, h5, h6⟩
    · simp only [Bool.not_true, Bool.false_and] at h
      exact absurd h Bool.false_ne_true
  | .revert _ _ =>
    intro h
    exact absurd h Bool.false_ne_true

def tinyBBRun : ContractResult Bool :=
  (IdleCDOCreditVault._updateAccounting Price1.ctx).run preStateTinyBB

def tinyBBCheck : Bool :=
  match tinyBBRun with
  | .success b s' =>
    !b && decide (0 < (s'.readSlot IdleCDOCreditVault.lastNAVBB.slot).val) &&
    decide (0 < (s'.readSlot IdleCDOCreditVault.priceBB.slot).val)
  | .revert _ _ => false

theorem tinyBBCheck_true : tinyBBCheck = true := by decide

/-- `MGMT-BB-2` remediation witness at `440fe500bf` on generated `IdleCDOCreditVault._updateAccounting`:
When a small positive `BB` tranche exists (`lastNAVBB = 54 > 0`) alongside `lastNAVAA = 2e12`
and accrued management fees are `20,000,000,000` with `skipDefaultCheck = false`, pro-rata
fee attribution assigns `bbFee = floor(20,000,000,000 * 54 / 2,000,000,000,054) = 0`, so
`_updateAccounting` succeeds (`shutdown = false`) without wiping `BB` or reverting `"Default()"`. -/
theorem price1_managementFee_tiny_BB_survives_witness :
    0 < (preStateTinyBB.readSlot IdleCDOCreditVault.lastNAVBB.slot).val ∧
    preStateTinyBB.readSlot IdleCDOCreditVault.skipDefaultCheck.slot = 0 ∧
    ∃ s' : ContractState,
      (IdleCDOCreditVault._updateAccounting Price1.ctx).run preStateTinyBB =
        .success false s' ∧
      0 < (s'.readSlot IdleCDOCreditVault.lastNAVBB.slot).val ∧
      0 < (s'.readSlot IdleCDOCreditVault.priceBB.slot).val := by
  refine ⟨by decide, by decide, ?_⟩
  have h : tinyBBCheck = true := tinyBBCheck_true
  unfold tinyBBCheck at h
  revert h
  match hr : tinyBBRun with
  | .success b s' =>
    intro h
    cases b
    · simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨s', hr, h.1, h.2⟩
    · simp only [Bool.not_true, Bool.false_and] at h
      exact absurd h Bool.false_ne_true
  | .revert _ _ =>
    intro h
    exact absurd h Bool.false_ne_true

/-- Tightened `PRICE-1` on `_virtualPriceAux` for the senior `AA` tranche (`_managementFees = 0`):
Even when `nav < lastNAV` (an uncompensated portfolio drop), as long as `ltn ≤ nav` (so `BB`
cushions the loss: `lastNAV - nav ≤ lastNAV - ltn = bbNav`), `_virtualPriceAux` for `AATranche`
at `_managementFees = 0` keeps or raises the saved `AA` price (`savedPrice ≤ p`). -/
theorem price1_virtualPriceAux_AA_ge_saved_when_bb_absorbs
    (s : ContractState) (t : Address) (nav lastNAV ltn : Uint256) (p : Uint256) (g : Core.Int256)
    (s' : ContractState)
    (ht : t = s.readAddrSlot IdleCDOCreditVault.AATranche.slot)
    (h : IdleCDOCreditVault._virtualPriceAux t nav lastNAV ltn 0 s = .success (p, g) s')
    (hnav : nav.val < 2 ^ 255)
    (hlastb : lastNAV.val < 2 ^ 255)
    (hltn_le_nav : ltn.val ≤ nav.val)
    (hltn_le_last : ltn.val ≤ lastNAV.val)
    (hfee : (s.readSlot IdleCDOCreditVault.fee.slot).val ≤ 100000)
    (hbbw : (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val < 2 ^ 255)
    (hsup : 0 < (Price1Proof.supplyOf s t).val)
    (hck : Price1Proof.savedPrice s t * (Price1Proof.supplyOf s t).val ≤ ltn.val * 10 ^ 18) :
    Price1Proof.savedPrice s t ≤ p.val := by
  open Price1Proof in
  by_cases hle : lastNAV.val ≤ nav.val
  · exact virtualPriceAux_ge_saved s t nav lastNAV ltn p g s' h hnav hle hltn_le_last hfee hbbw hsup hck
  · have hlt_nav : nav.val < lastNAV.val := by omega
    have hltnb : ltn.val < 2 ^ 255 := by omega
    have hNne : supplyOf s t ≠ 0 := by
      intro h0; rw [h0] at hsup; exact absurd hsup (by decide)
    suffices hsuf : savedPrice s t ≤ p.val ∨ ltn.val * 10 ^ 18 / (supplyOf s t).val ≤ p.val by
      rcases hsuf with h1 | h1
      · exact h1
      · have : savedPrice s t ≤ ltn.val * 10 ^ 18 / (supplyOf s t).val :=
          (Nat.le_div_iff_mul_le hsup).mpr hck
        omega
    unfold IdleCDOCreditVault._virtualPriceAux at h
    peel sup s1 hsup'
    obtain ⟨s1', hs1, c, r, rfl⟩ := trancheSupply_eq t s
    rw [hs1] at hsup'
    obtain ⟨rfl, rfl⟩ := ContractResult.success.inj hsup'
    have hN0 : (supplyOf s t == 0) = false := by simpa using hNne
    simp only [hN0, Bool.false_eq_true, if_false] at h
    peelu
    by_cases hl0 : (ltn == 0) = true
    · rw [if_pos hl0] at h
      rw [pure_success] at h
      obtain ⟨hp, -⟩ := h
      cases hp
      left
      have hltn0 : ltn.val = 0 := by
        have hl' : ltn = 0 := beq_iff_eq.mp hl0
        rw [hl']; rfl
      rw [hltn0] at hck
      have hm : savedPrice s t * (supplyOf s t).val = 0 := by omega
      have : savedPrice s t = 0 := by
        rcases Nat.mul_eq_zero.mp hm with h0 | h0
        · exact h0
        · omega
      simp [this]
    · rw [if_neg hl0] at h
      peelu
      peel d sd hd
      rw [subI_success] at hd
      obtain ⟨hd1, rfl⟩ := hd
      have hdv := safeSub_some hd1
      rw [toInt_toInt256_of_lt nav hnav, toInt_toInt256_of_lt lastNAV hlastb] at hdv
      have hd_neg : (d : Int) < 0 := by omega
      peel sk ssk hsk
      obtain ⟨rfl, rfl⟩ := getStorage_inv hsk
      have hz2 : (((d == Verity.toInt256 0) && ((0 : Verity.Core.Uint256) == 0)) &&
          (({ s with calls := c, returndata := r } : ContractState).readSlot
            IdleCDOCreditVault.skipDefaultCheck.slot == 0)) = false := by
        have hdz : (d == Verity.toInt256 0) = false := by
          apply beq_false_of_ne
          intro heq
          rw [heq, toInt_toInt256_of_lt 0 (by decide)] at hd_neg
          simp at hd_neg
        simp only [hdz, Bool.false_and]
      rw [if_neg (by simpa using hz2)] at h
      peelu
      peel wm swm hwm
      rw [addI_success] at hwm
      obtain ⟨hwm1, rfl⟩ := hwm
      have hwmv := safeAdd_some hwm1
      rw [toInt_toInt256_of_lt 0 (by decide)] at hwmv
      norm_num at hwmv
      peel A sA hAd
      obtain ⟨hAe, rfl⟩ := getStorageAddr_inv hAd
      have htA : (t == A) = true := by
        rw [ht, hAe]
        exact beq_self_eq_true _
      simp only [htA, ite_true] at h
      peel b sb hb
      rw [subU_success] at hb
      obtain ⟨hb1, rfl⟩ := hb
      have hbv := (safeSubU_some hb1).2
      have hblt : b.val < 2 ^ 255 := by omega
      peelu
      peel bfp sbfp hbfp
      rw [mulU_success] at hbfp
      obtain ⟨hbfp1, rfl⟩ := hbfp
      have hbfpv := safeMulU_some hbfp1
      peel bf sbf hbf
      rw [divU_success] at hbf
      obtain ⟨hbf1, rfl⟩ := hbf
      have hbfv := safeDivU_some hbf1
      have hbf0 : bf = 0 := Verity.Core.Uint256.ext (by simp [hbfv, hbfpv])
      have he : (lastNAV == ltn) = false := by
        apply beq_false_of_ne
        intro heq
        have : lastNAV.val = ltn.val := congrArg Verity.Core.Uint256.val heq
        omega
      rw [if_neg (by simpa using he)] at h
      have hwm_pos : ¬ (wm > Verity.toInt256 0) := by
        simp only [Verity.Core.Int256.lt_def, gt_iff_lt, not_lt]
        rw [toInt_toInt256_of_lt 0 (by decide)]
        simp
        omega
      rw [if_neg hwm_pos] at h
      peel mx smx hmx
      rw [subI_success] at hmx
      obtain ⟨hmx1, rfl⟩ := hmx
      have hmxv := safeSub_some hmx1
      rw [hbf0, toInt_toInt256_of_lt 0 (by decide), toInt_toInt256_of_lt b hblt] at hmxv
      norm_num at hmxv
      have hmx_le_wm : (mx : Int) ≤ (wm : Int) := by omega
      right
      by_cases hgt : wm > mx
      · rw [if_pos hgt] at h
        peelu
        peelu
        have hw0 : Verity.EVM.Uint256.sub wm.word wm.word = 0 :=
          Verity.Core.Uint256.ext (by
            show (wm.word - wm.word).val = 0
            rw [Verity.Core.Uint256.sub_eq_of_le (le_refl _)]
            omega)
        have hsub0 : Verity.Core.Int256.ofUint256
            (Verity.EVM.Uint256.sub (Verity.Core.Int256.toUint256 wm) (Verity.Core.Int256.toUint256 wm)) =
            Verity.toInt256 0 := by
          change Verity.toInt256 (Verity.EVM.Uint256.sub wm.word wm.word) = Verity.toInt256 0
          rw [hw0]
        rw [hsub0] at h
        peel z sz hz
        rw [subU_success] at hz
        obtain ⟨hz1, rfl⟩ := hz
        have hz0 : z = 0 := Verity.Core.Uint256.ext (by have := (safeSubU_some hz1).2; simp [this, hbf0])
        subst hz0
        peelu
        peel af saf haf
        rw [subI_success] at haf
        obtain ⟨haf1, rfl⟩ := haf
        have hafv := safeSub_some haf1
        rw [toInt_toInt256_of_lt 0 (by decide)] at hafv
        norm_num at hafv
        exact tail_ge hltnb (by omega) h
      · rw [if_neg hgt] at h
        peelu
        have hwm_eq_mx : wm = mx := by
          have hti : (wm : Int) = (mx : Int) := by
            simp only [Verity.Core.Int256.lt_def, gt_iff_lt, not_lt] at hgt
            omega
          have hmod := congrArg (fun z : Int => z % (Verity.Core.Int256.modulus : Int)) hti
          rw [Verity.Proofs.Stdlib.Int256.toInt_emod, Verity.Proofs.Stdlib.Int256.toInt_emod] at hmod
          cases wm with | mk ww =>
          cases mx with | mk mw =>
          congr 1
          exact Verity.Core.Uint256.ext (Int.ofNat.inj hmod)
        subst hwm_eq_mx
        peelu
        have hw0 : Verity.EVM.Uint256.sub wm.word wm.word = 0 :=
          Verity.Core.Uint256.ext (by
            show (wm.word - wm.word).val = 0
            rw [Verity.Core.Uint256.sub_eq_of_le (le_refl _)]
            omega)
        have hsub0 : Verity.Core.Int256.ofUint256
            (Verity.EVM.Uint256.sub (Verity.Core.Int256.toUint256 wm) (Verity.Core.Int256.toUint256 wm)) =
            Verity.toInt256 0 := by
          change Verity.toInt256 (Verity.EVM.Uint256.sub wm.word wm.word) = Verity.toInt256 0
          rw [hw0]
        rw [hsub0] at h
        peel z sz hz
        rw [subU_success] at hz
        obtain ⟨hz1, rfl⟩ := hz
        have hz0 : z = 0 := Verity.Core.Uint256.ext (by have := (safeSubU_some hz1).2; simp [this, hbf0])
        subst hz0
        peelu
        peel af saf haf
        rw [subI_success] at haf
        obtain ⟨haf1, rfl⟩ := haf
        have hafv := safeSub_some haf1
        rw [toInt_toInt256_of_lt 0 (by decide)] at hafv
        norm_num at hafv
        exact tail_ge hltnb (by omega) h

end ParetoCreditVault.Audit.Verity.Source.Guarantees
