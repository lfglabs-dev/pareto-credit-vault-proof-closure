import ParetoCreditVault.Audit.Verity.Source.G1Apr0Nonvacuity
import ParetoCreditVault.Audit.Verity.Source.G1Apr0StopSettlement

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0JointWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Steps.StopWitness
open Invariant InvInterface G1Apr0 Apr0Full Steps Cdo Strategy

/-- Operational support fixture based on the generated positive request.
Borrower funding and running/pause fields are patched explicitly. This is
not a deployment reachability or full InvFacts witness. -/
abbrev borrower := wordToAddress (G1Apr0Nonvacuity.requested.storageWords (.scoped 3 (.addr 207)))
def funded := (Links.writeKey
  (Links.writeKey G1Apr0Nonvacuity.requested (.scoped 4 (.map 0 borrower)) 2000000)
  (.scoped 4 (.map2 1 borrower G1Apr0Nonvacuity.requested.thisAddress)) 2000000).writeContractSlot 4 2 102000000

def beforeStop : ContractState :=
  let q := (funded.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 1).writeSlot IdleCDOEpochVariant._paused.slot 1
  { q with blockTimestamp := 100, sender := (match IdleCDOEpochVariant.owner funded with | .success a _ => a | .revert _ _ => 0) }
abbrev ctx := G1Apr0Nonvacuity.ctx
def finished := runStagePost (IdleCDOEpochVariant.stopEpoch ctx 0 100) beforeStop
def beforeSettle := strategyView finished
def settled := runStagePost (IdleCreditVault._settleApr0 (8 : Address)) beforeSettle

/-- Actual successful generated public stop and immediate helper settlement,
with positive original principal and exact credited principal. This operational
witness does not assert the full InvFacts or freshness hypotheses. -/
theorem operational_episode_nonvacuous :
    IdleCDOEpochVariant.stopEpoch ctx 0 100 beforeStop = .success () finished ∧
    finished.readSlot IdleCDOEpochVariant.defaulted.slot = 0 ∧
    (strategyView beforeStop).readSlot 218 = 1000000 ∧
    principal (strategyView beforeStop) 8 = 1000000 ∧
    requestEpoch (strategyView beforeStop) 8 = epoch (strategyView beforeStop) ∧
    IdleCreditVault._settleApr0 (8 : Address) beforeSettle = .success () settled ∧
    principal settled 8 = 0 ∧ requestEpoch settled 8 = 0 ∧
    (settledPrincipal settled 8).val - (settledPrincipal beforeSettle 8).val = 1000000 := by
  refine ⟨runStage_success (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    runStage_success (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩

open scoped BigOperators

/-- A single funded address adds at most its allowance to the full balance sum. -/
theorem single_balance_patch_bound {s t : ContractState}
    (hold : (∑ a : Fin (2 ^ 160),
      (s.storageWords (.scoped 4 (.map 0 (Core.Address.ofNat a.val)))).val) ≤ 100000000)
    (hword : ∀ a : Address, (t.storageWords (.scoped 4 (.map 0 a))).val ≤
      (s.storageWords (.scoped 4 (.map 0 a))).val +
        (if a = (11 : Address) then 2000000 else 0)) :
    (∑ a : Fin (2 ^ 160),
      (t.storageWords (.scoped 4 (.map 0 (Core.Address.ofNat a.val)))).val) ≤ 102000000 := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 ^ 160))))
    (fun a _ => hword (Core.Address.ofNat a.val))
  rw [Finset.sum_add_distrib] at hsum
  have hdelta : (∑ a : Fin (2 ^ 160), if Core.Address.ofNat a.val = (11 : Address) then 2000000 else 0) = (2000000 : Nat) := by
    let b : Fin (2 ^ 160) := ⟨11, by decide⟩
    rw [Finset.sum_eq_single b]
    · decide +kernel
    · intro a _ hab
      have hne : Core.Address.ofNat a.val ≠ (11 : Address) := by
        intro heq
        have hv := congrArg Core.Address.toNat heq
        change a.val % (2 ^ 160) = 11 at hv
        rw [Nat.mod_eq_of_lt a.isLt] at hv
        exact hab (Fin.ext hv)
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ b))
  have hbound : (∑ a : Fin (2 ^ 160),
      (t.storageWords (.scoped 4 (.map 0 (Core.Address.ofNat a.val)))).val) ≤ 102000000 := by
    calc
      _ ≤ _ := hsum
      _ ≤ 100000000 + 2000000 := Nat.add_le_add hold (Nat.le_of_eq hdelta)
      _ = _ := rfl
  exact hbound

/-- The funded fixture budgets the added borrower balance in total supply. -/
theorem underlying_token_consistency : TokenConsistency beforeStop (tokenOf beforeStop) 0 2 := by
  have ht : tokenOf beforeStop = (4 : Address) := by decide +kernel
  rw [ht]
  constructor
  · have hold := G1Apr0Nonvacuity.requested_facts.underlying_tokens.balances_le_supply
    have htok : tokenOf G1Apr0Nonvacuity.requested = (4 : Address) := by decide +kernel
    rw [htok] at hold
    have hsupply : G1Apr0Nonvacuity.requested.storageWords (.contractSlot 4 2) = 100000000 := by decide +kernel
    change (∑ a : Fin (2 ^ 160), (G1Apr0Nonvacuity.requested.storageWords (.scoped 4 (.map 0 (Core.Address.ofNat a.val)))).val) ≤ (G1Apr0Nonvacuity.requested.storageWords (.contractSlot 4 2)).val at hold
    rw [hsupply] at hold
    have hborrower : borrower = (11 : Address) := by decide +kernel
    have hword (a : Address) :
        (beforeStop.storageWords (.scoped 4 (.map 0 a))).val ≤
          (G1Apr0Nonvacuity.requested.storageWords (.scoped 4 (.map 0 a))).val +
            (if a = (11 : Address) then 2000000 else 0) := by
      have hb : wordToAddress (G1Apr0Nonvacuity.requested.storageWords (.scoped 3 (.addr 207))) = (11 : Address) := hborrower
      simp only [beforeStop, funded, Links.writeKey, ContractState.writeSlot,
        ContractState.writeContractSlot, ContractState.withStorageWords]
      simp only [hb]
      by_cases ha : a = (11 : Address)
      · simp only [ha, if_true]
        exact Nat.le_add_left 2000000 _
      · simp [ha]
    have hbound := single_balance_patch_bound hold hword
    have hs : beforeStop.storageWords (.contractSlot 4 2) = 102000000 := by decide +kernel
    change (∑ a : Fin (2 ^ 160), (beforeStop.storageWords (.scoped 4 (.map 0 (Core.Address.ofNat a.val)))).val) ≤ (beforeStop.storageWords (.contractSlot 4 2)).val
    exact hbound.trans_eq (congrArg Core.Uint256.val hs.symm)
  · exact (beforeStop.storageWords (.contractSlot (4 : Address).toNat 2)).isLt

/-- Funding/control support patches preserve the complete strategy world. -/
theorem strategy_words (k : StorageKey) :
    beforeStop.storageWords (.scoped 3 k) = G1Apr0Nonvacuity.requested.storageWords (.scoped 3 k) := by
  simp [beforeStop, funded, Links.writeKey, ContractState.writeSlot,
    ContractState.writeContractSlot, ContractState.withStorageWords]

theorem strategy_slots (n : Nat) :
    beforeStop.storageWords (.contractSlot 3 n) = G1Apr0Nonvacuity.requested.storageWords (.contractSlot 3 n) := by
  simp [beforeStop, funded, Links.writeKey, ContractState.writeSlot,
    ContractState.writeContractSlot, ContractState.withStorageWords]

/-- The full-domain APR0 bucket/stamp facts hold on the funded support state. -/
theorem apr0_support_facts : PhaseAPR0Accounting beforeStop ∧ APR0StampRange beforeStop := by
  have hs : strategyOf beforeStop = (3 : Address) := by decide +kernel
  have ho : strategyOf G1Apr0Nonvacuity.requested = (3 : Address) := by decide +kernel
  have hz : beforeStop.readSlot IdleCDOEpochVariant.defaulted.slot =
      G1Apr0Nonvacuity.requested.readSlot IdleCDOEpochVariant.defaulted.slot := rfl
  constructor
  · have h := G1Apr0Nonvacuity.requested_facts.apr0_accounting
    unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal at h ⊢
    simp only [hs,ho, show (3 : Address).toNat = 3 from rfl] at h ⊢
    simpa only [strategy_words,strategy_slots,hz] using h
  · have h := G1Apr0Nonvacuity.requested_facts.apr0_stamps
    unfold APR0StampRange at h ⊢
    simp only [hs,ho, show (3 : Address).toNat = 3 from rfl] at h ⊢
    simpa only [strategy_words,strategy_slots] using h

/-- Deployment links hold on the funded operational fixture. -/
theorem deployment_wiring : DeploymentWiring beforeStop := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

/-- All APR0/normal/instant receipt share bases remain backed on the funded state. -/
theorem no_orphan_receipts : NoOrphanReceipts beforeStop := by
  have hs : strategyOf beforeStop = (3 : Address) := by decide +kernel
  have ho : strategyOf G1Apr0Nonvacuity.requested = (3 : Address) := by decide +kernel
  have h := G1Apr0Nonvacuity.requested_facts.no_orphans
  unfold NoOrphanReceipts receiptShareBasis at h ⊢
  simp only [hs,ho,show (3 : Address).toNat = 3 from rfl] at h ⊢
  simpa only [strategy_words] using h

/-- Strategy-world and guard equality transport the full-address pending ledger. -/
theorem ledger_of_strategy_frame {s t : ContractState}
    (hs : strategyOf s = (3 : Address)) (ht : strategyOf t = (3 : Address))
    (hw : ∀ k, t.storageWords (.scoped 3 k) = s.storageWords (.scoped 3 k))
    (hslots : ∀ n, t.storageWords (.contractSlot 3 n) = s.storageWords (.contractSlot 3 n))
    (hz : t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot)
    (hend : t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot)
    (h : PendingLedger s) : PendingLedger t := by
  unfold PendingLedger openAPR0Sum openAPR0Principal normalEpochBucket normalReceipt at h ⊢
  simp only [hs,ht,show (3 : Address).toNat = 3 from rfl] at h ⊢
  simpa only [hw,hslots,hz,hend] using h

/-- Strategy-world equality transports all instant request bucket equations. -/
theorem instant_bucket_of_strategy_frame {s t : ContractState}
    (hs : strategyOf s = (3 : Address)) (ht : strategyOf t = (3 : Address))
    (hw : ∀ k, t.storageWords (.scoped 3 k) = s.storageWords (.scoped 3 k))
    (h : ∀ e : Uint256, (s.storageWords (.scoped (strategyOf s).toNat (.mapUint 229 e))).val = instantEpochBucket s e) :
    ∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e := by
  unfold instantEpochBucket instantReceipt at h ⊢
  simp only [hs,ht,show (3 : Address).toNat = 3 from rfl] at h ⊢
  simpa only [hw] using h

/-- Both ledger facts hold on the same operational witness. -/
theorem ledger_support_facts : PendingLedger beforeStop ∧
    (∀ e : Uint256,
      (beforeStop.storageWords (.scoped (strategyOf beforeStop).toNat (.mapUint 229 e))).val =
        instantEpochBucket beforeStop e) := by
  have hs : strategyOf G1Apr0Nonvacuity.requested = (3 : Address) := by decide +kernel
  have ht : strategyOf beforeStop = (3 : Address) := by decide +kernel
  exact ⟨ledger_of_strategy_frame hs ht strategy_words strategy_slots rfl rfl
    G1Apr0Nonvacuity.requested_facts.pending_ledger,
    instant_bucket_of_strategy_frame hs ht strategy_words G1Apr0Nonvacuity.requested_facts.instant_bucket⟩

end ParetoCreditVault.Audit.Verity.Source.G1Apr0JointWitness
