import ParetoCreditVault.Audit.Verity.Source.G1Apr0PublicHistory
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
a support fixture with full initial InvFacts, not a deployment reachability proof. -/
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

/-- Finite control/recovery/reserve obligations hold jointly on beforeStop. -/
theorem control_support_facts :
    RecoveryInitialized beforeStop ∧ DeploymentAllowances beforeStop ∧
    EmptyOrCheckpoint beforeStop (aaOf beforeStop)
      IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot ∧
    EmptyOrCheckpoint beforeStop (bbOf beforeStop)
      IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot ∧
    FeeBound beforeStop ∧ ReserveBound beforeStop ∧ CdoNoReceipts beforeStop ∧
    RunningPaused beforeStop ∧ aaOf beforeStop ≠ bbOf beforeStop ∧
    DefaultPhase beforeStop ∧ RunningEndDate beforeStop ∧
    CollectedInstantReserveBacking beforeStop := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel
  · unfold EmptyOrCheckpoint Checkpoint; decide +kernel
  · unfold EmptyOrCheckpoint Checkpoint; decide +kernel
  · unfold FeeBound; decide +kernel
  · unfold ReserveBound; decide +kernel
  · unfold CdoNoReceipts; decide +kernel
  · unfold RunningPaused; decide +kernel
  · decide +kernel
  · constructor
    · unfold recoveryFinalized; decide +kernel
    · unfold recoveryFinalized; decide +kernel
    · decide +kernel
    · unfold recoveryFinalized; decide +kernel
  · unfold RunningEndDate; decide +kernel
  · exact collectedInstantReserveBacking_of_zero_pending (by decide +kernel)

/-- Full-world frames transport token consistency without enumerating addresses. -/
theorem token_consistency_of_frame {s t : ContractState} {a : Address} {b n : Nat}
    (hw : ∀ k, t.storageWords (.scoped a.toNat k) = s.storageWords (.scoped a.toNat k))
    (hn : t.storageWords (.contractSlot a.toNat n) = s.storageWords (.contractSlot a.toNat n))
    (h : TokenConsistency s a b n) : TokenConsistency t a b n := by
  constructor
  · simpa only [hw, hn] using h.balances_le_supply
  · exact (t.storageWords (.contractSlot a.toNat n)).isLt

/-- Strategy token consistency holds on the same funded support state. -/
theorem strategy_token_consistency : TokenConsistency beforeStop (strategyOf beforeStop) 101 103 := by
  have hs : strategyOf beforeStop = (3 : Address) := by decide +kernel
  have ho : strategyOf G1Apr0Nonvacuity.requested = (3 : Address) := by decide +kernel
  rw [hs]
  apply token_consistency_of_frame strategy_words (strategy_slots 103)
  simpa only [ho, ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply] using G1Apr0Nonvacuity.requested_facts.strategy_tokens

/-- Closed-pool accounting is guarded off by this fixture's open end date. -/
theorem closed_pool_support : ClosedPoolAPR0 beforeStop := by
  intro he
  have hn : beforeStop.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 := by decide +kernel
  exact False.elim (hn he)

/-- The funded fixture retains every historical loss-price epoch restriction. -/
theorem loss_price_support : LossPriceEpochs beforeStop := by
  have hs : strategyOf beforeStop = (3 : Address) := by decide +kernel
  have ho : strategyOf G1Apr0Nonvacuity.requested = (3 : Address) := by decide +kernel
  have h := G1Apr0Nonvacuity.requested_facts.loss_price_epochs
  unfold LossPriceEpochs at h ⊢
  simp only [hs, ho, show (3 : Address).toNat = 3 from rfl] at h ⊢
  simpa only [strategy_words, strategy_slots] using h

/-- Borrower funding changes no tranche balance or supply word. -/
theorem tranche_world_frame (a : Address) (ha : a.toNat ≠ 4) (k : StorageKey) :
    beforeStop.storageWords (.scoped a.toNat k) = G1Apr0Nonvacuity.requested.storageWords (.scoped a.toNat k) := by
  simp [beforeStop, funded, Links.writeKey, ContractState.writeSlot,
    ContractState.writeContractSlot, ContractState.withStorageWords, ha]

/-- Both tranche token bounds hold over the full address domain. -/
theorem tranche_token_consistency : TrancheConsistency beforeStop := by
  have haa : aaOf beforeStop = aaOf G1Apr0Nonvacuity.requested := by decide +kernel
  have hbb : bbOf beforeStop = bbOf G1Apr0Nonvacuity.requested := by decide +kernel
  have ht (a : Address) (ha : a.toNat ≠ 4)
      (h : TokenConsistency G1Apr0Nonvacuity.requested a 0 2) :
      TokenConsistency beforeStop a 0 2 := by
    apply token_consistency_of_frame (tranche_world_frame a ha) ?_ h
    simp [beforeStop, funded, Links.writeKey, ContractState.writeSlot,
      ContractState.writeContractSlot, ContractState.withStorageWords, ha]
  constructor
  · rw [haa]; exact ht _ (by decide +kernel) G1Apr0Nonvacuity.requested_facts.tranche_tokens.aa
  · rw [hbb]; exact ht _ (by decide +kernel) G1Apr0Nonvacuity.requested_facts.tranche_tokens.bb

/-- All twenty-three frozen interface facts hold jointly on the funded input.
This support theorem asserts no deployment reachability. -/
theorem beforeStop_facts : InvFacts beforeStop := by
  rcases control_support_facts with ⟨hr, ha, haa, hbb, hf, hv, hc, hp, hd, hdf, he, hb⟩
  exact {
    deployment := deployment_wiring
    underlying_tokens := underlying_token_consistency
    strategy_tokens := strategy_token_consistency
    tranche_tokens := tranche_token_consistency
    recovery_initialized := hr
    allowances := ha
    checkpoint_aa := haa
    checkpoint_bb := hbb
    fee := hf
    apr0_accounting := apr0_support_facts.1
    apr0_stamps := apr0_support_facts.2
    apr0_closed := closed_pool_support
    no_orphans := no_orphan_receipts
    instant_bucket := ledger_support_facts.2
    reserve := hv
    cdo_no_receipts := hc
    running_paused := hp
    tranches_distinct := hd
    default_phase := hdf
    loss_price_epochs := loss_price_support
    running_end_date := he
    pending_ledger := ledger_support_facts.1
    collected_backing := hb }

/-- Every rate key remains zero after the fixture's generated public request. -/
theorem requested_rate_zero (e : Uint256) :
    (strategyView G1Apr0Nonvacuity.requested).readMapUint 220 e = 0 := by
  have hf := generated_public_strategy_request_history_frame G1Apr0Nonvacuity.before_facts
    (by
      have hc : G1Apr0Nonvacuity.before.thisAddress = Steps.Witness.cdo := by decide +kernel
      have hs : strategyOf G1Apr0Nonvacuity.before = Steps.Witness.strat := by decide +kernel
      have ht : tokenOf G1Apr0Nonvacuity.before = Steps.Witness.tok := by decide +kernel
      rw [hc, hs, ht]; exact pareto_refines _ _ _)
    (runStage_success G1Apr0Nonvacuity.request_check)
  have hview : (strategyView G1Apr0Nonvacuity.requested).readMapUint 220 e =
      G1Apr0Nonvacuity.requestOutput.readMapUint 220 e := by
    rfl
  rw [hview]
  have hframe : G1Apr0Nonvacuity.requestOutput.readMapUint 220 e =
      (strategyView G1Apr0Nonvacuity.before).readMapUint 220 e := hf.1 e
  rw [hframe]
  change G1Apr0Nonvacuity.before.storageWords (.scoped 3 (.mapUint 220 e)) = 0
  simp [show (3 : Address).toNat = 3 from rfl, show (4 : Address).toNat = 4 from rfl,
    show (7 : Address).toNat = 7 from rfl, show (1 : Address).toNat = 1 from rfl,
    show (2 : Address).toNat = 2 from rfl, strategyView, G1Apr0Nonvacuity.before, G1Apr0Nonvacuity.requestInput,
    DepositNonvacuity.before, CE4Deployed.before, CE4.before,
    Steps.Witness.epochDD, Steps.Witness.epochBase, Steps.Witness.cdoBase,
    Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
    ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
    ContractState.readMapUint, ContractState.storageMapUint,
    ContractState.enterHop, ContractState.switchSlotWorld, StorageKey.isPlainNonSlot,
    strategyOf, ContractState.readAddrSlot, ContractState.storageAddr, Verity.defaultState,
    Tokens.ERC20._totalSupply, Tokens.ERC20._allowances, ERC20Upgradeable._allowances,
    IdleCreditVault.defaultRecoveryInitialized, Steps.Witness.strat, Steps.Witness.tok,
    Steps.Witness.cdo, Steps.Witness.aa, Steps.Witness.bb, Steps.Witness.user, Steps.Witness.borrower,
    IdleCreditVault.token, IdleCreditVault.lastApr, IdleCreditVault.unscaledApr]

/-- Initial freshness holds on the same input as all frozen interface facts. -/
theorem beforeStop_fresh : Apr0RateFresh beforeStop := by
  intro _ e _
  have hs : strategyOf beforeStop = (3 : Address) := by decide +kernel
  have ho : strategyOf G1Apr0Nonvacuity.requested = (3 : Address) := by decide +kernel
  have h := requested_rate_zero e
  simpa only [strategyView, ContractState.readMapUint, ContractState.storageMapUint,
    ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
    StorageKey.isPlainNonSlot, hs, ho, show (3 : Address).toNat = 3 from rfl,
    strategy_words] using h

/-- Joint witness for every hypothesis of the immediate actual-stop theorem.
The allocation is the actual preparation net over the original stop bucket;
this is a support episode, not an arbitrary-history or deployment proof. -/
theorem direct_episode_joint_nonvacuous :
    InvFacts beforeStop ∧ Apr0RateFresh beforeStop ∧
    IdleCDOEpochVariant.stopEpoch ctx 0 100 beforeStop = .success () finished ∧
    IdleCreditVault._settleApr0 (8 : Address) (strategyView finished) = .success () settled ∧
    ∃ (v z : ContractState),
      Jrnl (skimState beforeStop (tokenOf beforeStop)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf beforeStop) 100 v =
        .success ((stopPrepareApr0HopValues v (strategyOf beforeStop) (tokenOf beforeStop) 100).2.2,
          (stopPrepareApr0HopValues v (strategyOf beforeStop) (tokenOf beforeStop) 100).2.1) z ∧
      ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
        (principal (strategyView beforeStop) 8).val
        ((settledPrincipal settled 8).val - (settledPrincipal (strategyView finished) 8).val)
        ((settledInterest settled 8).val - (settledInterest (strategyView finished) 8).val)
        ((principal (strategyView beforeStop) 8).val *
          (stopPrepareApr0HopValues v (strategyOf beforeStop) (tokenOf beforeStop) 100).1.val /
          epochPrincipalSum (strategyView beforeStop) (epoch (strategyView beforeStop))) ∧
      principal settled 8 = 0 ∧ requestEpoch settled 8 = 0 := by
  have hstop := operational_episode_nonvacuous.1
  have hsettle := operational_episode_nonvacuous.2.2.2.2.2.1
  refine ⟨beforeStop_facts, beforeStop_fresh, hstop, hsettle, ?_⟩
  apply public_stop_immediate_settlement_under_facts_fresh beforeStop_facts
    (by decide +kernel) (by decide +kernel) beforeStop_fresh ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hstop hsettle
  have hc : beforeStop.thisAddress = Steps.Witness.cdo := by decide +kernel
  have hs : strategyOf beforeStop = Steps.Witness.strat := by decide +kernel
  have ht : tokenOf beforeStop = Steps.Witness.tok := by decide +kernel
  rw [hc, hs, ht]; exact pareto_refines _ _ _

/-- Actual public stop preserves freshness on this same joint episode. -/
theorem finished_fresh : Apr0RateFresh finished := by
  apply public_override_nonempty_cash_preserves_Apr0RateFresh beforeStop_facts beforeStop_fresh
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) operational_episode_nonvacuous.1
  have hc : beforeStop.thisAddress = Steps.Witness.cdo := by decide +kernel
  have hs : strategyOf beforeStop = Steps.Witness.strat := by decide +kernel
  have ht : tokenOf beforeStop = Steps.Witness.tok := by decide +kernel
  rw [hc, hs, ht]; exact pareto_refines _ _ _

/-- Joint instantiation of the epoch-history variant on the checked direct
episode (reflexive intervening history). Nontrivial later histories are
covered universally by the theorem, not asserted in this support witness. -/
theorem epoch_history_joint_nonvacuous :
    InvFacts beforeStop ∧ Apr0RateFresh beforeStop ∧
    IdleCDOEpochVariant.stopEpoch ctx 0 100 beforeStop = .success () finished ∧
    IdleCreditVault._settleApr0 (8 : Address) (strategyView finished) = .success () settled ∧
    ∃ (v z : ContractState),
      Jrnl (skimState beforeStop (tokenOf beforeStop)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf beforeStop) 100 v =
        .success ((stopPrepareApr0HopValues v (strategyOf beforeStop) (tokenOf beforeStop) 100).2.2,
          (stopPrepareApr0HopValues v (strategyOf beforeStop) (tokenOf beforeStop) 100).2.1) z ∧
      ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
        (principal (strategyView beforeStop) 8).val
        ((settledPrincipal settled 8).val - (settledPrincipal (strategyView finished) 8).val)
        ((settledInterest settled 8).val - (settledInterest (strategyView finished) 8).val)
        ((principal (strategyView beforeStop) 8).val *
          (stopPrepareApr0HopValues v (strategyOf beforeStop) (tokenOf beforeStop) 100).1.val /
          epochPrincipalSum (strategyView beforeStop) (epoch (strategyView beforeStop))) ∧
      principal settled 8 = 0 ∧ requestEpoch settled 8 = 0 := by
  have hstop := operational_episode_nonvacuous.1
  have hsettle := operational_episode_nonvacuous.2.2.2.2.2.1
  refine ⟨beforeStop_facts, beforeStop_fresh, hstop, hsettle, ?_⟩
  apply public_stop_epoch_history_settlement_under_facts_fresh beforeStop_facts
    (by decide +kernel) (by decide +kernel) beforeStop_fresh ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hstop (.refl finished) hsettle
  have hc : beforeStop.thisAddress = Steps.Witness.cdo := by decide +kernel
  have hs : strategyOf beforeStop = Steps.Witness.strat := by decide +kernel
  have ht : tokenOf beforeStop = Steps.Witness.tok := by decide +kernel
  rw [hc, hs, ht]; exact pareto_refines _ _ _


/-- Finite interface obligations at the actual public-stop output. Full final InvFacts still requires the remaining full-domain obligations. -/
theorem finished_control_support_facts :
    RecoveryInitialized finished ∧ DeploymentAllowances finished ∧
    EmptyOrCheckpoint finished (aaOf finished)
      IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot ∧
    EmptyOrCheckpoint finished (bbOf finished)
      IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot ∧
    FeeBound finished ∧ ReserveBound finished ∧ CdoNoReceipts finished ∧
    RunningPaused finished ∧ aaOf finished ≠ bbOf finished ∧
    DefaultPhase finished ∧ RunningEndDate finished ∧
    CollectedInstantReserveBacking finished := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel
  · unfold EmptyOrCheckpoint Checkpoint; decide +kernel
  · unfold EmptyOrCheckpoint Checkpoint; decide +kernel
  · unfold FeeBound; decide +kernel
  · unfold ReserveBound; decide +kernel
  · unfold CdoNoReceipts; decide +kernel
  · unfold RunningPaused; decide +kernel
  · decide +kernel
  · constructor
    · unfold recoveryFinalized; decide +kernel
    · unfold recoveryFinalized; decide +kernel
    · decide +kernel
    · unfold recoveryFinalized; decide +kernel
  · unfold RunningEndDate; decide +kernel
  · exact collectedInstantReserveBacking_of_zero_pending (by decide +kernel)


end ParetoCreditVault.Audit.Verity.Source.G1Apr0JointWitness
