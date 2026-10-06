import ParetoCreditVault.Audit.Verity.Source.G1Apr0Nonvacuity
import ParetoCreditVault.Audit.Verity.Source.G1Apr0Deltas

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0PastWitness
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant InvInterface G1Apr0 Apr0Full Steps Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
open Steps.StopWitness

/-- Coherent support fixture for historical principal, not a deployment trace.
The holder's existing strategy shares back both 50 open and 7 settled principal.
The support fixture advances the epoch to one, clears current aggregate/pending
words, and replaces the holder receipt by a backed historical principal.
This storage patch is not a claimed generated stop or deployment reachability. -/
def before := { G1Apr0Nonvacuity.requested with storageWords := fun (k : StorageKey) =>
  if (k = StorageKey.contractSlot (strategyOf G1Apr0Nonvacuity.requested).toNat 216) then 1
  else if (k = StorageKey.contractSlot (strategyOf G1Apr0Nonvacuity.requested).toNat 218) then 0
  else if (k = StorageKey.contractSlot (strategyOf G1Apr0Nonvacuity.requested).toNat 211) then 0
  else
  if (k = StorageKey.scoped (strategyOf G1Apr0Nonvacuity.requested).toNat (.mapChain 219 [(8 : Address).toNat] 0))
  then 50
  else if (k = StorageKey.scoped (strategyOf G1Apr0Nonvacuity.requested).toNat (.mapChain 219 [(8 : Address).toNat] 2))
  then 7 else G1Apr0Nonvacuity.requested.storageWords k }

theorem stamp_zero (u : Address) :
    before.storageWords (.scoped (strategyOf before).toNat (.mapChain 219 [u.toNat] 1)) = 0 := by
  have hs := (G1Apr0Nonvacuity.requested_facts.apr0_stamps u).1
  have he : G1Apr0Nonvacuity.requested.storageWords
    (.contractSlot (strategyOf G1Apr0Nonvacuity.requested).toNat 216) = 0 := by decide +kernel
  rw [he] at hs
  have hz : G1Apr0Nonvacuity.requested.storageWords
    (.scoped (strategyOf G1Apr0Nonvacuity.requested).toNat (.mapChain 219 [u.toNat] 1)) = 0 :=
    Core.Uint256.ext (by change _ = 0; change _ ≤ 0 at hs; omega)
  simpa [before, strategyOf, ContractState.readAddrSlot, ContractState.storageAddr] using hz

theorem open_zero (u : Address) : openAPR0Principal before u = 0 := by
  unfold openAPR0Principal
  rw [stamp_zero]
  have he : before.storageWords (.contractSlot (strategyOf before).toNat 216) = 1 := by decide +kernel
  change (if 0 = before.storageWords (.contractSlot (strategyOf before).toNat 216)
    then _ else 0) = 0
  rw [he]
  simp [show (0 : Uint256) ≠ 1 by decide +kernel]

theorem receipt_other (u : Address) (hu : u ≠ (8 : Address)) :
    receiptShareBasis before u = receiptShareBasis G1Apr0Nonvacuity.requested u := by
  have hn : u.toNat ≠ (8 : Address).toNat := fun h => hu (Core.Address.toNat_injective _ _ h)
  simp [receiptShareBasis, before, strategyOf, ContractState.readAddrSlot,
    ContractState.storageAddr, hn]

theorem normal_zero (u : Address) (e : Uint256) : normalReceipt before u e = 0 := by
  have hz := G1Apr0Nonvacuity.normal_zero u e
  simpa [normalReceipt, before, strategyOf, ContractState.readAddrSlot,
    ContractState.storageAddr] using hz

theorem ledger_zero_of_words (p e : Uint256) (f : Uint256 → Nat) (g : Nat)
    (hp : p = 0) (he : e = 1) (hf : f 1 = 0) (hg : g = 0) :
    p.val = f e + g := by
  subst p
  subst e
  rw [hf,hg]
  rfl

theorem before_facts : InvFacts before := by
  have hi := G1Apr0Nonvacuity.requested_facts
  refine {
    deployment := by
      have ha : AddrKeep G1Apr0Nonvacuity.requested before := by
        refine ⟨rfl, rfl, ?_⟩
        intro k hk
        cases k <;> simp [IsAddrKey] at hk <;> simp [before]
        all_goals (rename_i c k; cases k <;> simp [IsAddrKey] at hk <;> simp [before])
      exact deployment_of_keep hi.deployment ha (by decide +kernel)
    underlying_tokens := by
      constructor
      · simpa [before, strategyOf, tokenOf, aaOf, bbOf, parkedAddr, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot, ContractState.storage, Tokens.ERC20._totalSupply] using hi.underlying_tokens.balances_le_supply
      · exact (before.storageWords _).isLt
    strategy_tokens := by
      constructor
      · simpa [before, strategyOf, tokenOf, aaOf, bbOf, parkedAddr, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot, ContractState.storage, ERC20Upgradeable._totalSupply] using hi.strategy_tokens.balances_le_supply
      · exact (before.storageWords _).isLt
    tranche_tokens := by
      constructor <;> constructor
      · simpa [before, strategyOf, tokenOf, aaOf, bbOf, parkedAddr, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot, ContractState.storage] using hi.tranche_tokens.aa.balances_le_supply
      · exact (before.storageWords _).isLt
      · simpa [before, strategyOf, tokenOf, aaOf, bbOf, parkedAddr, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot, ContractState.storage] using hi.tranche_tokens.bb.balances_le_supply
      · exact (before.storageWords _).isLt
    recovery_initialized := hi.recovery_initialized
    allowances := by
      constructor
      · simpa [before, strategyOf, tokenOf, aaOf, bbOf, parkedAddr, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot, ContractState.storage] using hi.allowances.underlying_to_strategy
      · simpa [before, strategyOf, tokenOf, aaOf, bbOf, parkedAddr, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot, ContractState.storage] using hi.allowances.shares_to_strategy
      · simpa [before, strategyOf, tokenOf, aaOf, bbOf, parkedAddr, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot, ContractState.storage] using hi.allowances.no_reverse_underlying
    checkpoint_aa := hi.checkpoint_aa
    checkpoint_bb := hi.checkpoint_bb
    fee := hi.fee
    apr0_accounting := ?_
    apr0_stamps := ?_
    apr0_closed := ?_
    no_orphans := ?_
    instant_bucket := hi.instant_bucket
    reserve := hi.reserve
    cdo_no_receipts := ?_
    running_paused := hi.running_paused
    tranches_distinct := hi.tranches_distinct
    default_phase := by
      have hf : ¬ recoveryFinalized before := by unfold recoveryFinalized; decide +kernel
      have hn : before.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
      exact ⟨fun h => False.elim (hf h), fun h => False.elim (hf h),
        fun h => False.elim (h hn), fun h _ => False.elim (h hn)⟩
    loss_price_epochs := by
      intro e hp
      have hpf : G1Apr0Nonvacuity.requested.storageWords
        (.scoped (strategyOf G1Apr0Nonvacuity.requested).toNat (.mapUint 230 e)) ≠ 0 := by
        simpa [before, strategyOf, tokenOf, aaOf, bbOf, parkedAddr, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot, ContractState.storage] using hp
      have h := hi.loss_price_epochs e hpf
      have hz : G1Apr0Nonvacuity.requested.storageWords
        (.contractSlot (strategyOf G1Apr0Nonvacuity.requested).toNat 216) = 0 := by decide +kernel
      rw [hz] at h
      exact False.elim (Nat.not_lt_zero _ h)
    running_end_date := hi.running_end_date
    pending_ledger := ?_
    collected_backing := hi.collected_backing }
  · apply phaseAPR0Accounting_of_identity
    unfold OpenAPR0Accounting
    simp_rw [open_zero]
    have hz : before.storageWords (.contractSlot (strategyOf before).toNat 218) = 0 := by decide +kernel
    simp [IdleCreditVault.apr0TotalPrincipal, hz]
  · intro u
    rw [stamp_zero]
    exact ⟨Nat.zero_le _, fun _ => rfl⟩
  · intro he
    have hn : before.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 := by decide +kernel
    exact False.elim (hn he)
  · intro u
    by_cases hu : u = (8 : Address)
    · subst u; decide +kernel
    · rw [receipt_other u hu]
      exact hi.no_orphans u
  · unfold CdoNoReceipts
    rw [receipt_other _ (by decide +kernel)]
    exact hi.cdo_no_receipts
  · intro _ _
    have hq : before.storageWords (.contractSlot (strategyOf before).toNat 211) = 0 := by decide +kernel
    have he : before.storageWords (.contractSlot (strategyOf before).toNat 216) = 1 := by decide +kernel
    have hn : normalEpochBucket before 1 = 0 := by
      unfold normalEpochBucket
      simp_rw [normal_zero]
      exact Finset.sum_const_zero
    have ho : openAPR0Sum before = 0 := by
      unfold openAPR0Sum
      simp_rw [open_zero]
      exact Finset.sum_const_zero
    exact ledger_zero_of_words _ _ (normalEpochBucket before) (openAPR0Sum before)
      hq he hn ho

def settled := runStagePost (IdleCreditVault._settleApr0 (8 : Address)) (strategyView before)

theorem settle_check : runStageCheck (IdleCreditVault._settleApr0 (8 : Address)) ()
    (strategyView before) = true := by decide +kernel

/-- All generated_principal_delta hypotheses jointly, including a positive
past principal and a positive prior settled principal word. -/
theorem generated_principal_delta_nonvacuous :
    InvFacts before ∧ principal (strategyView before) 8 = 50 ∧
    settledPrincipal (strategyView before) 8 = 7 ∧
    principal (strategyView before) 8 ≠ 0 ∧
    requestEpoch (strategyView before) 8 ≠ epoch (strategyView before) ∧
    IdleCreditVault._settleApr0 (8 : Address) (strategyView before) = .success () settled ∧
    (settledPrincipal settled 8).val - (settledPrincipal (strategyView before) 8).val = 50 ∧
    principal settled 8 = 0 ∧ requestEpoch settled 8 = 0 := by
  have hp : principal (strategyView before) 8 ≠ 0 := by decide +kernel
  have he : requestEpoch (strategyView before) 8 ≠ epoch (strategyView before) := by decide +kernel
  have hc := runStage_success settle_check
  have hd := G1Apr0.generated_principal_delta before_facts hp he hc
  refine ⟨before_facts, by decide +kernel, by decide +kernel, hp, he, hc, ?_⟩
  simpa only [settled, show principal (strategyView before) 8 = 50 by decide +kernel,
    show (50 : Uint256).val = 50 by decide +kernel] using hd

end ParetoCreditVault.Audit.Verity.Source.G1Apr0PastWitness
