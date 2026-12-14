import ParetoCreditVault.Audit.Verity.Source.G2Loss

/-! Joint non-vacuity on a repaired registered-loss witness. This is an
interface-admitted state, not a claim of a generated deployment history.
All 23 fields are discharged through `closureInvD_facts_partial`.
-/
namespace ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness
open _root_.Verity
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open Cdo Strategy Steps
open Steps.StopWitness
open Steps.StopFundedWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 200000
set_option Elab.async false
set_option linter.unusedSimpArgs false
abbrev user : Address := 11
abbrev ctx := Links.paretoCtx cdoAddr stratAddr tokAddr

/-- Sparse storage for the repaired registered-loss witness. These are
initial values in the generated storage channels, not replacement step bodies.
The registered-loss stages below reuse StopRegisteredLossWitness's factors. -/
def words : StorageKey → Uint256
  | .slot 51 => 1
  | .slot 209 => 1000000000000000000
  | .slot 218 => 100000
  | .slot 220 => 1000000000000000000
  | .slot 222 => 100
  | .slot 227 => 10000
  | .slot 233 => 50000
  | .slot 286 => 1
  | .slot 287 => 1
  | .slot 289 => 100
  | .slot 290 => 1
  | .slot 294 => 10
  | .addr 101 => 9
  | .addr 207 => 4
  | .addr 212 => 3
  | .addr 213 => 3
  | .addr 214 => 5
  | .addr 215 => 6
  | .addr 228 => 8
  | .contractSlot 3 103 => 120
  | .contractSlot 3 211 => 20
  | .contractSlot 3 231 => 1
  | .contractSlot 4 2 => 1000
  | .contractSlot 5 2 => 100
  | .scoped 3 (.addr 201) => 4
  | .scoped 3 (.addr 204) => 4
  | .scoped 3 (.addr 205) => 7
  | .scoped 3 (.addr 207) => 10
  | .scoped 3 (.addr 208) => 9
  | .scoped 5 (.addr 5) => 7
  | .scoped 6 (.addr 5) => 7
  | .scoped 3 (.map 101 u) => if u = cdoAddr then 100 else if u = user then 20 else 0
  | .scoped 3 (.map 209 u) => if u = user then 20 else 0
  | .scoped 4 (.map 0 u) => if u = borrowerAddr then 1000 else 0
  | .scoped 5 (.map 0 u) => if u = user then 100 else 0
  | .scoped 3 (.map2 102 a b) => if a = cdoAddr ∧ b = stratAddr then ERC20Upgradeable.MAX_UINT256 else 0
  | .scoped 4 (.map2 1 a b) =>
      if a = cdoAddr ∧ b = stratAddr then Tokens.ERC20.MAX_UINT256 else
        if a = borrowerAddr ∧ b = cdoAddr then 1000 else 0
  | .scoped 3 (.mapChain 226 ks 0) => if ks = [user.toNat, 0] then 20 else 0
  | _ => 0

def before : ContractState :=
  { defaultState with
    thisAddress := cdoAddr
    sender := ownerAddr
    blockTimestamp := 1
    storageWords := words }

theorem cdo_nat : cdoAddr.toNat = 7 := by decide +kernel
theorem strat_nat : stratAddr.toNat = 3 := by decide +kernel
theorem tok_nat : tokAddr.toNat = 4 := by decide +kernel
theorem aa_nat : aaAddr.toNat = 5 := by decide +kernel
theorem bb_nat : bbAddr.toNat = 6 := by decide +kernel
theorem user_nat : user.toNat = 11 := by decide +kernel
theorem borrower_nat : borrowerAddr.toNat = 10 := by decide +kernel
theorem val20 : (20 : Uint256).val = 20 := by decide +kernel
theorem val100 : (100 : Uint256).val = 100 := by decide +kernel
theorem val1000 : (1000 : Uint256).val = 1000 := by decide +kernel

-- Concrete storage normalization, without enumerating the address domain.
macro "g2_words" : tactic => `(tactic| simp [*, before, words,
  strategyOf, tokenOf, aaOf, bbOf, ContractState.readAddrSlot, ContractState.storageAddr,
  cdo_nat, strat_nat, tok_nat, aa_nat, bb_nat, user_nat, borrower_nat,
  val20, val100, val1000, ERC20Upgradeable._balances,
  IdleCDOEpochVariant.strategy, IdleCDOEpochVariant.token,
  IdleCDOEpochVariant.AATranche, IdleCDOEpochVariant.BBTranche])

theorem underlying : TokenConsistency before tokAddr 0 2 := by
  apply tokenConsistency_of_single_balance (addressIndex borrowerAddr) 1000
  · intro u
    have hi := address_eq_index u borrowerAddr
    g2_words
  · decide +kernel

theorem strategy : TokenConsistency before stratAddr 101 103 := by
  apply tokenConsistency_of_two_balances (addressIndex cdoAddr) (addressIndex user) 100 20
  · intro u
    have hc := address_eq_index u cdoAddr
    have hu := address_eq_index u user
    by_cases h1 : u = addressIndex cdoAddr
    · subst u; decide +kernel
    · by_cases h2 : u = addressIndex user
      · subst u; decide +kernel
      · g2_words
  · decide +kernel

theorem aa : TokenConsistency before aaAddr 0 2 := by
  apply tokenConsistency_of_single_balance (addressIndex user) 100
  · intro u
    have hu := address_eq_index u user
    g2_words
  · decide +kernel

theorem bb : TokenConsistency before bbAddr 0 2 := by
  constructor
  · have hz (u : Fin (2 ^ 160)) :
        (before.storageWords (.scoped bbAddr.toNat (.map 0 (Core.Address.ofNat u.val)))).val = 0 := by
      g2_words
    simp_rw [hz]
    simp
  · exact (before.storageWords (.contractSlot bbAddr.toNat 2)).isLt

theorem deployment : DeploymentWiring before := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · constructor <;> (try constructor) <;> decide +kernel

theorem apr0_zero (u : Address) :
    before.storageWords (.scoped stratAddr.toNat (.mapChain 219 [u.toNat] 0)) = 0 ∧
    before.storageWords (.scoped stratAddr.toNat (.mapChain 219 [u.toNat] 1)) = 0 ∧
    before.storageWords (.scoped stratAddr.toNat (.mapChain 219 [u.toNat] 2)) = 0 := by
  g2_words

theorem apr0_sum_zero : openAPR0Sum before = 0 := by
  unfold openAPR0Sum openAPR0Principal
  have hs : strategyOf before = stratAddr := by decide +kernel
  rw [hs]
  simp only [(apr0_zero _).1]
  simp

theorem phase4 : Phase4InvD before := by
  refine ⟨⟨deployment, underlying, strategy, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · apply phaseAPR0Accounting_of_identity
    change (before.storageWords (.contractSlot (strategyOf before).toNat 218)).val = openAPR0Sum before
    rw [apr0_sum_zero]
    decide +kernel
  · intro u
    unfold receiptShareBasis
    have hs : strategyOf before = stratAddr := by decide +kernel
    rw [hs]
    by_cases h : u = cdoAddr
    · subst u; decide +kernel
    · g2_words
  · intro e
    have hz (u : Address) : before.storageWords (.scoped stratAddr.toNat (.mapChain 228 [u.toNat, e.val] 0)) = 0 := by
      g2_words
    have hs : strategyOf before = stratAddr := by decide +kernel
    unfold instantEpochBucket instantReceipt
    rw [hs]
    simp only [hz]
    simp
    g2_words
  · unfold ReserveBound; decide +kernel
  · unfold CdoNoReceipts receiptShareBasis; decide +kernel
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hs : strategyOf before = stratAddr := by decide +kernel
    rw [hs]
    exact (apr0_zero u).2.1
  · intro he _
    have hn : before.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 := by decide +kernel
    exact (hn he).elim

theorem closure : ClosureInvD before := by
  have hD : InvD before := InvD.ofPhase4 phase4
    (by intro _; decide +kernel) (by decide +kernel)
  have hd : before.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
  have hf : ¬ recoveryFinalized before := by unfold recoveryFinalized; decide +kernel
  refine ⟨⟨⟨hD, ⟨aa, bb⟩⟩, ⟨fun h => (hf h).elim, fun h => (hf h).elim,
    fun h => (h hd).elim, fun h _ => (h hd).elim⟩⟩, ?_⟩
  intro e hn
  have hz : before.storageWords (.scoped (strategyOf before).toNat (.mapUint 230 e)) = 0 := by
    g2_words
  exact (hn hz).elim

theorem receipt (u : Fin (2 ^ 160)) :
    (normalReceipt before (Core.Address.ofNat u.val) 0).val =
      if u = addressIndex user then 20 else 0 := by
  have hu := address_eq_index u user
  have hs : strategyOf before = stratAddr := by decide +kernel
  have hk : (Core.Address.ofNat u.val).toNat = u.val := by
    exact Nat.mod_eq_of_lt u.isLt
  have he : u.val = user.toNat ↔ u = addressIndex user := by
    constructor
    · intro h; apply Fin.ext; exact h
    · intro h; rw [h]; rfl
  unfold normalReceipt
  rw [hs]
  simp [before, words, strat_nat, hk, List.cons.injEq, he, val20]

theorem normal_bucket : normalEpochBucket before 0 = 20 := by
  unfold normalEpochBucket
  simp_rw [receipt]
  simp

theorem ledger : PendingLedger before := by
  intro _ _
  have he : before.storageWords (.contractSlot (strategyOf before).toNat IdleCreditVault.epochNumber.slot) = 0 := by decide +kernel
  rw [he, apr0_sum_zero, normal_bucket, Nat.add_zero]
  change (20 : Uint256).val = 20
  exact val20

theorem running_end : RunningEndDate before := by
  intro _
  change (1 : Uint256) ≠ 0
  decide +kernel

theorem collected : CollectedInstantReserveBacking before := by
  intro h
  have hz : (before.storageWords (.contractSlot (strategyOf before).toNat 212)).val = 0 := rfl
  exact (h hz).elim

theorem facts : InvFacts before :=
  closureInvD_facts_partial closure running_end ledger collected

/-- Single-tranche fixed-rate variant of `before`: sets `strategy.unscaledApr = 5`
(slot `217` of `stratAddr`), leaving every slot read by `InvFacts` untouched. -/
def fixedWords : StorageKey → Uint256
  | .contractSlot c n => if n == 217 && c == 3 then 5 else words (.contractSlot c n)
  | k => words k

def fixedBefore : ContractState :=
  { before with storageWords := fixedWords }

theorem fixed_normal_bucket : normalEpochBucket fixedBefore 0 = 20 :=
  normal_bucket

theorem fixed_deployment : DeploymentWiring fixedBefore := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · constructor <;> (try constructor) <;> decide +kernel

theorem fixed_ledger : PendingLedger fixedBefore := by
  intro _ _
  have he : fixedBefore.storageWords (.contractSlot (strategyOf fixedBefore).toNat IdleCreditVault.epochNumber.slot) = 0 := by decide +kernel
  have ha : openAPR0Sum fixedBefore = openAPR0Sum before := rfl
  have hn : normalEpochBucket fixedBefore 0 = normalEpochBucket before 0 := rfl
  rw [he, ha, apr0_sum_zero, hn, normal_bucket, Nat.add_zero]
  change (20 : Uint256).val = 20
  exact val20

theorem fixed_collected : CollectedInstantReserveBacking fixedBefore := by
  intro h
  have hz : (fixedBefore.storageWords (.contractSlot (strategyOf fixedBefore).toNat 212)).val = 0 := by decide +kernel
  exact (h hz).elim

theorem fixed_facts : InvFacts fixedBefore where
  deployment := fixed_deployment
  underlying_tokens := ⟨facts.underlying_tokens.1, facts.underlying_tokens.2⟩
  strategy_tokens := ⟨facts.strategy_tokens.1, facts.strategy_tokens.2⟩
  tranche_tokens := ⟨⟨facts.tranche_tokens.aa.1, facts.tranche_tokens.aa.2⟩,
    ⟨facts.tranche_tokens.bb.1, facts.tranche_tokens.bb.2⟩⟩
  recovery_initialized := facts.recovery_initialized
  allowances := ⟨facts.allowances.1, facts.allowances.2, facts.allowances.3⟩
  checkpoint_aa := facts.checkpoint_aa
  checkpoint_bb := facts.checkpoint_bb
  fee := facts.fee
  apr0_accounting := facts.apr0_accounting
  apr0_stamps := facts.apr0_stamps
  apr0_closed := facts.apr0_closed
  no_orphans := facts.no_orphans
  instant_bucket := facts.instant_bucket
  reserve := facts.reserve
  cdo_no_receipts := facts.cdo_no_receipts
  running_paused := facts.running_paused
  tranches_distinct := facts.tranches_distinct
  default_phase := ⟨facts.default_phase.1, facts.default_phase.2,
    facts.default_phase.3, facts.default_phase.4⟩
  loss_price_epochs := facts.loss_price_epochs
  running_end_date := facts.running_end_date
  pending_ledger := fixed_ledger
  collected_backing := fun _ => fixed_collected

end ParetoCreditVault.Audit.Verity.Source.G2Loss.Witness
