import ParetoCreditVault.Audit.Verity.Source.G2LossCombined

/-! Joint non-vacuity with nonzero APR0 principal on a repaired loss witness. This is an
interface-admitted state, not a claim of a generated deployment history.
All 23 fields are discharged through `closureInvD_facts_partial`.
-/
namespace ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness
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
  | .contractSlot 3 218 => 20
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
  | .scoped 3 (.map 209 _) => 0
  | .scoped 4 (.map 0 u) => if u = borrowerAddr then 1000 else 0
  | .scoped 5 (.map 0 u) => if u = user then 100 else 0
  | .scoped 3 (.map2 102 a b) => if a = cdoAddr ∧ b = stratAddr then ERC20Upgradeable.MAX_UINT256 else 0
  | .scoped 4 (.map2 1 a b) =>
      if a = cdoAddr ∧ b = stratAddr then Tokens.ERC20.MAX_UINT256 else
        if a = borrowerAddr ∧ b = cdoAddr then 1000 else 0
  | .scoped 3 (.mapChain 219 ks 0) => if ks = [user.toNat] then 20 else 0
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
macro "g2_apr_words" : tactic => `(tactic| simp [*, before, words,
  strategyOf, tokenOf, aaOf, bbOf, ContractState.readAddrSlot, ContractState.storageAddr,
  cdo_nat, strat_nat, tok_nat, aa_nat, bb_nat, user_nat, borrower_nat,
  val20, val100, val1000, ERC20Upgradeable._balances,
  IdleCDOEpochVariant.strategy, IdleCDOEpochVariant.token,
  IdleCDOEpochVariant.AATranche, IdleCDOEpochVariant.BBTranche])

theorem underlying : TokenConsistency before tokAddr 0 2 := by
  apply tokenConsistency_of_single_balance (addressIndex borrowerAddr) 1000
  · intro u
    have hi := address_eq_index u borrowerAddr
    g2_apr_words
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
      · g2_apr_words
  · decide +kernel

theorem aa : TokenConsistency before aaAddr 0 2 := by
  apply tokenConsistency_of_single_balance (addressIndex user) 100
  · intro u
    have hu := address_eq_index u user
    g2_apr_words
  · decide +kernel

theorem bb : TokenConsistency before bbAddr 0 2 := by
  constructor
  · have hz (u : Fin (2 ^ 160)) :
        (before.storageWords (.scoped bbAddr.toNat (.map 0 (Core.Address.ofNat u.val)))).val = 0 := by
      g2_apr_words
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

theorem stamp_zero (u : Address) :
    before.storageWords (.scoped stratAddr.toNat (.mapChain 219 [u.toNat] 1)) = 0 := by
  g2_apr_words

theorem apr0_principal (u : Fin (2 ^ 160)) :
    (before.storageWords (.scoped stratAddr.toNat
      (.mapChain 219 [(Core.Address.ofNat u.val).toNat] 0))).val =
      if u = addressIndex user then 20 else 0 := by
  have hk : (Core.Address.ofNat u.val).toNat = u.val := Nat.mod_eq_of_lt u.isLt
  have he : u.val = user.toNat ↔ u = addressIndex user := by
    constructor
    · intro h; apply Fin.ext; exact h
    · intro h; rw [h]; rfl
  simp [before, words, strat_nat, hk, List.cons.injEq, he, val20]

theorem apr0_sum : openAPR0Sum before = 20 := by
  unfold openAPR0Sum openAPR0Principal
  have hs : strategyOf before = stratAddr := by decide +kernel
  have he : before.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.epochNumber.slot) = 0 := rfl
  rw [hs]
  simp only [stamp_zero, he, if_pos (show (0 : Uint256) = 0 from rfl)]
  simp_rw [apr0_principal]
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
    rw [apr0_sum]
    decide +kernel
  · intro u
    unfold receiptShareBasis
    have hs : strategyOf before = stratAddr := by decide +kernel
    rw [hs]
    by_cases h : u = user
    · subst u; decide +kernel
    · have hn : u.toNat ≠ user.toNat := natne h
      rw [user_nat] at hn
      g2_apr_words
  · intro e
    have hz (u : Address) : before.storageWords (.scoped stratAddr.toNat (.mapChain 228 [u.toNat, e.val] 0)) = 0 := by
      g2_apr_words
    have hs : strategyOf before = stratAddr := by decide +kernel
    unfold instantEpochBucket instantReceipt
    rw [hs]
    simp only [hz]
    simp
    g2_apr_words
  · unfold ReserveBound; decide +kernel
  · unfold CdoNoReceipts receiptShareBasis; decide +kernel
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hs : strategyOf before = stratAddr := by decide +kernel
    rw [hs]
    exact stamp_zero u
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
    g2_apr_words
  exact (hn hz).elim

theorem receipt_zero (u : Fin (2 ^ 160)) :
    normalReceipt before (Core.Address.ofNat u.val) 0 = 0 := by
  have hs : strategyOf before = stratAddr := by decide +kernel
  unfold normalReceipt
  rw [hs]
  g2_apr_words

theorem normal_bucket : normalEpochBucket before 0 = 0 := by
  unfold normalEpochBucket
  simp only [receipt_zero]
  simp

theorem ledger : PendingLedger before := by
  intro _ _
  have he : before.storageWords (.contractSlot (strategyOf before).toNat IdleCreditVault.epochNumber.slot) = 0 := rfl
  rw [he, apr0_sum, normal_bucket]
  change (20 : Uint256).val = 0 + 20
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

end ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness
