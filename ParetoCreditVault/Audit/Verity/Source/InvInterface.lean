import ParetoCreditVault.Audit.Verity.Source.InvariantEpochEnd

/-!
# Frozen inductive-invariant interface (PAR-PLAN wave 0)

`InvFacts s` lists exactly the transaction-boundary state facts consumed by
the open obligations of APR0-1, LOSS-1, RECOVERY-1, CLAIM-1, PRICE-1 (episode
composition) and INTEREST-1. Downstream theorems are stated
`∀ s, InvFacts s → ...` under assumption A-INV-FACTS (temporary).

Fields 1-20 are clauses of the merged `ClosureInvD`; each has a projection
lemma `closureInvD_<field>`. Fields 21-23 are not yet consequences of merged
results and are INV-1 obligations (see `audit/missions/INV-FACTS-MAP.md`):
* `running_end_date`  — `RunningEndDate`, track I-a;
* `pending_ledger`    — `PendingLedger` (new), tracks I-a/I-b/I-d;
* `collected_backing` — `GuardedCollectedBacking` (= `CollectedInstantReserveBacking`
  while the strategy default recovery is not finalized), track I-c.

Amendment (controller, after PR #43): field 23 was originally the unguarded
`CollectedInstantReserveBacking`, which the generated `finalizeDefault` does not
preserve (`FinalizeCollectedCE.collected_backing_not_preserved`: the prefunded
instant cash is booked into reserve slot 222, so the clause counts it twice).
The clause is now guarded by strategy slot 225 (`defaultRecoveryFinalized`) = 0;
after finalization field 15 `ReserveBound` carries the backing.

All predicates read the generated storage (`Source/Cdo`, `Source/Strategy`,
`Source/Tokens`). This file is FROZEN after wave 0; changes go through the
controller.
-/

namespace ParetoCreditVault.Audit.Verity.Source.InvInterface
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Invariant
open Cdo Strategy
open scoped BigOperators

/-- Sum of current-epoch open APR0 principal (219/0 stamped with the current
strategy epoch 216) over the full address domain `Fin (2^160)`. -/
def openAPR0Sum (s : ContractState) : Nat :=
  ∑ u : Fin (2 ^ 160), openAPR0Principal s (Core.Address.ofNat u.val)

/-- NEW ledger fact, to be established by INV-1 (I-a stop, I-b requests,
I-d deposits/frames). While the pool is open (CDO `epochEndDate ≠ 0`) and not
defaulted, strategy `pendingWithdraws` (slot 211) equals the current-epoch
normal receipt bucket (mapChain 226 at epoch 216, all users) plus the
current-epoch open APR0 principal. Source: IdleCreditVault.sol L277-293
(requests add to both sides), L413-425 (collection zeroes 211 and the stop
advances the epoch), L535 (APR0 net interest is added only inside stopEpoch). -/
def PendingLedger (s : ContractState) : Prop :=
  s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 →
  s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 →
    (s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.pendingWithdraws.slot)).val =
      normalEpochBucket s
          (s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.epochNumber.slot)) +
        openAPR0Sum s

/-- Field 23 (amended): collected instant reserve backing, required only before
the strategy default recovery is finalized (slot 225 = 0). Slot 225 is written
only by `finalizeDefaultRecovery` (to 1), so the guard is vacuous afterwards. -/
def GuardedCollectedBacking (s : ContractState) : Prop :=
  s.storageWords (.contractSlot (strategyOf s).toNat 225) = 0 →
    CollectedInstantReserveBacking s

/-- The frozen interface. Every field is a named predicate on generated state. -/
structure InvFacts (s : ContractState) : Prop where
  /-- (1) Deployment wiring: CDO/strategy/token/tranche addresses, minters,
  `isProgrammableBorrower = 0`, fresh tranche addresses (A-DEPLOY-FRESH-ADDR). -/
  deployment : DeploymentWiring s
  /-- (2) A-TOK-1 for the underlying ERC-20 (slots 0/2). -/
  underlying_tokens : TokenConsistency s (tokenOf s)
    Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot
  /-- (3) A-TOK-1 for strategy shares (slots 101/103). -/
  strategy_tokens : TokenConsistency s (strategyOf s)
    ERC20Upgradeable._balances.slot ERC20Upgradeable._totalSupply.slot
  /-- (4) Token consistency of both AA and BB tranche worlds (slots 0/2). -/
  tranche_tokens : TrancheConsistency s
  /-- (5) Strategy `defaultRecoveryInitialized ≠ 0`. -/
  recovery_initialized : RecoveryInitialized s
  /-- (6) Deployment MAX approvals CDO → strategy; no strategy → CDO approval. -/
  allowances : DeploymentAllowances s
  /-- (7) AA tranche is empty or checkpoint-coherent (A-P1). -/
  checkpoint_aa : EmptyOrCheckpoint s (aaOf s)
    IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot
  /-- (8) BB tranche is empty or checkpoint-coherent (A-P1). -/
  checkpoint_bb : EmptyOrCheckpoint s (bbOf s)
    IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot
  /-- (9) Fee bound (A-P3). -/
  fee : FeeBound s
  /-- (10) APR0 open-principal accounting: equality (218 = open sum) when not
  defaulted, `≤` after default preparation. -/
  apr0_accounting : PhaseAPR0Accounting s
  /-- (11) APR0 stamps are not in the future; zero principal has zero stamp. -/
  apr0_stamps : APR0StampRange s
  /-- (12) Closed non-defaulted pool has no APR0 aggregate or open principal. -/
  apr0_closed : ClosedPoolAPR0 s
  /-- (13) Every receipt basis is covered by the holder's strategy shares. -/
  no_orphans : NoOrphanReceipts s
  /-- (14) Instant bucket equality: 229[e] = Σ_u 228[u][e] over all users. -/
  instant_bucket : ∀ e : Uint256,
    (s.storageWords (.scoped (strategyOf s).toNat (.mapUint 229 e))).val = instantEpochBucket s e
  /-- (15) Reserve backing: recovery reserve 222 ≤ strategy underlying balance. -/
  reserve : ReserveBound s
  /-- (16) The CDO itself holds no receipt basis. -/
  cdo_no_receipts : CdoNoReceipts s
  /-- (17) A running epoch implies the CDO is paused for ordinary deposits. -/
  running_paused : RunningPaused s
  /-- (18) AA and BB tranche addresses are distinct. -/
  tranches_distinct : aaOf s ≠ bbOf s
  /-- (19) Default phase: finalization epoch/defaulted coherence, defaulted ⇒
  stopped, defaulted ∧ unfinalized ⇒ open end date. -/
  default_phase : DefaultPhase s
  /-- (20) Loss prices only for strictly completed strategy epochs. -/
  loss_price_epochs : LossPriceEpochs s
  /-- (21) INV-1 (I-a): a running epoch has a nonzero end date. -/
  running_end_date : RunningEndDate s
  /-- (22) INV-1 (I-a/I-b/I-d), NEW: pending normal/APR0 receipt ledger. -/
  pending_ledger : PendingLedger s
  /-- (23) INV-1 (I-c), = A-INV-COLLECTED-1 guarded by slot 225 = 0 (amended). -/
  collected_backing : GuardedCollectedBacking s

section Projections
variable {s : ContractState} (h : ClosureInvD s)
include h

theorem closureInvD_deployment : DeploymentWiring s := h.1.1.1.1.deployment
theorem closureInvD_underlying_tokens : TokenConsistency s (tokenOf s)
    Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot := h.1.1.1.1.underlying
theorem closureInvD_strategy_tokens : TokenConsistency s (strategyOf s)
    ERC20Upgradeable._balances.slot ERC20Upgradeable._totalSupply.slot := h.1.1.1.1.strategy
theorem closureInvD_tranche_tokens : TrancheConsistency s := h.1.1.2
theorem closureInvD_recovery_initialized : RecoveryInitialized s := h.1.1.1.1.initialized
theorem closureInvD_allowances : DeploymentAllowances s := h.1.1.1.1.allowances
theorem closureInvD_checkpoint_aa : EmptyOrCheckpoint s (aaOf s)
    IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot := h.1.1.1.2.aa
theorem closureInvD_checkpoint_bb : EmptyOrCheckpoint s (bbOf s)
    IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot := h.1.1.1.2.bb
theorem closureInvD_fee : FeeBound s := h.1.1.1.2.fee
theorem closureInvD_apr0_accounting : PhaseAPR0Accounting s := h.1.1.1.2.apr0
theorem closureInvD_apr0_stamps : APR0StampRange s := h.1.1.1.2.stamp_range
theorem closureInvD_apr0_closed : ClosedPoolAPR0 s := h.1.1.1.2.closed_pool
theorem closureInvD_no_orphans : NoOrphanReceipts s := h.1.1.1.2.no_orphans
theorem closureInvD_instant_bucket : ∀ e : Uint256,
    (s.storageWords (.scoped (strategyOf s).toNat (.mapUint 229 e))).val = instantEpochBucket s e :=
  h.1.1.1.2.instant_epochs
theorem closureInvD_reserve : ReserveBound s := h.1.1.1.2.reserve
theorem closureInvD_cdo_no_receipts : CdoNoReceipts s := h.1.1.1.2.cdo_no_receipts
theorem closureInvD_running_paused : RunningPaused s := h.1.1.1.2.running_paused
theorem closureInvD_tranches_distinct : aaOf s ≠ bbOf s := h.1.1.1.2.tranches_distinct
theorem closureInvD_default_phase : DefaultPhase s := h.1.2
theorem closureInvD_loss_price_epochs : LossPriceEpochs s := h.2

end Projections

/-- `ClosureInvD` supplies fields 1-20; the three remaining fields are exactly
the INV-1 obligations, passed as explicit hypotheses. -/
theorem closureInvD_facts_partial {s : ContractState} (h : ClosureInvD s)
    (hend : RunningEndDate s) (hledger : PendingLedger s)
    (hcollected : CollectedInstantReserveBacking s) : InvFacts s :=
  ⟨closureInvD_deployment h, closureInvD_underlying_tokens h, closureInvD_strategy_tokens h,
    closureInvD_tranche_tokens h, closureInvD_recovery_initialized h, closureInvD_allowances h,
    closureInvD_checkpoint_aa h, closureInvD_checkpoint_bb h, closureInvD_fee h,
    closureInvD_apr0_accounting h, closureInvD_apr0_stamps h, closureInvD_apr0_closed h,
    closureInvD_no_orphans h, closureInvD_instant_bucket h, closureInvD_reserve h,
    closureInvD_cdo_no_receipts h, closureInvD_running_paused h, closureInvD_tranches_distinct h,
    closureInvD_default_phase h, closureInvD_loss_price_epochs h, hend, hledger,
    fun _ => hcollected⟩

/-- Same, from the existing `EpochClosureInvD` (= ClosureInvD ∧ RunningEndDate). -/
theorem epochClosureInvD_facts_partial {s : ContractState} (h : EpochClosureInvD s)
    (hledger : PendingLedger s) (hcollected : CollectedInstantReserveBacking s) : InvFacts s :=
  closureInvD_facts_partial h.1 h.2 hledger hcollected

/-- Variant taking the guarded field 23 directly. -/
theorem closureInvD_facts_guarded {s : ContractState} (h : ClosureInvD s)
    (hend : RunningEndDate s) (hledger : PendingLedger s)
    (hcollected : GuardedCollectedBacking s) : InvFacts s :=
  ⟨closureInvD_deployment h, closureInvD_underlying_tokens h, closureInvD_strategy_tokens h,
    closureInvD_tranche_tokens h, closureInvD_recovery_initialized h, closureInvD_allowances h,
    closureInvD_checkpoint_aa h, closureInvD_checkpoint_bb h, closureInvD_fee h,
    closureInvD_apr0_accounting h, closureInvD_apr0_stamps h, closureInvD_apr0_closed h,
    closureInvD_no_orphans h, closureInvD_instant_bucket h, closureInvD_reserve h,
    closureInvD_cdo_no_receipts h, closureInvD_running_paused h, closureInvD_tranches_distinct h,
    closureInvD_default_phase h, closureInvD_loss_price_epochs h, hend, hledger, hcollected⟩

/-- Converse projection: `InvFacts` recovers the full `ClosureInvD` candidate,
so downstream proofs may reuse every merged `ClosureInvD` lemma. -/
theorem InvFacts.closureInvD {s : ContractState} (h : InvFacts s) : ClosureInvD s :=
  ⟨⟨⟨⟨⟨h.deployment, h.underlying_tokens, h.strategy_tokens, h.recovery_initialized, h.allowances⟩,
    ⟨⟨h.checkpoint_aa, h.checkpoint_bb, h.fee, h.apr0_accounting, h.no_orphans, h.instant_bucket,
      h.reserve, h.cdo_no_receipts, h.apr0_stamps, h.apr0_closed⟩,
      h.running_paused, h.tranches_distinct⟩⟩, h.tranche_tokens⟩, h.default_phase⟩,
    h.loss_price_epochs⟩

theorem InvFacts.epochClosureInvD {s : ContractState} (h : InvFacts s) : EpochClosureInvD s :=
  ⟨h.closureInvD, h.running_end_date⟩

end ParetoCreditVault.Audit.Verity.Source.InvInterface
