import ParetoCreditVault.Audit.Verity.Source.Invariant

/-! MU: implementation-swap states and the generated lazy migration.
Upstream history establishes the append-only legacy layout in range
33420548..03b99a01. A-UPG-LAYOUT retains only live-bytecode identity (CQ-3).
Legacy APR0 user principal is deliberately retained (LegacyReset).
-/
namespace ParetoCreditVault.Audit.Verity.Source.Upgrade
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant Strategy Cdo
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Conditional A-UPG-LAYOUT projection. The mapping keys are generated
model keys, not claims about physical Solidity slot numbers. -/
def NewWordsZero (s : ContractState) : Prop :=
  (∀ n ∈ ([222, 223, 224, 225, 1225001, 231] : List Nat),
    s.storageWords (.contractSlot (strategyOf s).toNat n) = 0) ∧
  (∀ u : Address, s.storageWords (.scoped (strategyOf s).toNat (.map 227 u)) = 0) ∧
  (∀ u : Address, ∀ e : Uint256,
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 226 [u.toNat, e.val] 0)) = 0 ∧
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 228 [u.toNat, e.val] 0)) = 0) ∧
  (∀ e : Uint256, ∀ n ∈ ([229, 230] : List Nat),
    s.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) = 0)

/-- A proxy immediately after a compatible swap. Legacy aggregates and
user receipts remain arbitrary; A-TOK-1 does not imply receipt backing. -/
structure LegacyUpgradeState (s : ContractState) : Prop where
  deployment : DeploymentWiring s
  underlying : TokenConsistency s (tokenOf s) 0 2
  strategy : TokenConsistency s (strategyOf s) 101 103
  allowances : DeploymentAllowances s
  newWords : NewWordsZero s

/-- Legacy scope leaves CDO phase/default scalars unconstrained, while
preserving its explicit non-programmable wiring restriction. -/
theorem legacy_cdo_phase_write {s : ContractState} (hl : LegacyUpgradeState s)
    (n : Nat) (v : Uint256) (hn : n ≠ Cdo.IdleCDOEpochVariant.isProgrammableBorrower.slot) :
    LegacyUpgradeState (s.writeSlot n v) := by
  have ha (m : Nat) : (s.writeSlot n v).readAddrSlot m = s.readAddrSlot m := by
    simp [ContractState.writeSlot, ContractState.readAddrSlot, ContractState.storageAddr]
  have hs : strategyOf (s.writeSlot n v) = strategyOf s := ha _
  have ht : tokenOf (s.writeSlot n v) = tokenOf s := ha _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply deployment_of_keep hl.deployment (Steps.AddrKeep.writeSlot s n v)
    exact ContractState.readSlot_writeSlot_other s hn.symm v
  · change TokenConsistency (s.writeSlot n v) ((s.writeSlot n v).readAddrSlot _) 0 2
    rw [ha]; constructor
    · simpa [ContractState.writeSlot] using hl.underlying.balances_le_supply
    · exact ((s.writeSlot n v).storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
  · change TokenConsistency (s.writeSlot n v) ((s.writeSlot n v).readAddrSlot _) 101 103
    rw [ha]; constructor
    · simpa [ContractState.writeSlot] using hl.strategy.balances_le_supply
    · exact ((s.writeSlot n v).storageWords (.contractSlot (strategyOf s).toNat 103)).isLt
  · constructor
    · rw [hs, ht]; simpa [ContractState.writeSlot] using hl.allowances.underlying_to_strategy
    · rw [hs]; simpa [ContractState.writeSlot] using hl.allowances.shares_to_strategy
    · rw [hs, ht]; simpa [ContractState.writeSlot] using hl.allowances.no_reverse_underlying
  · unfold NewWordsZero
    rw [hs]
    simpa [NewWordsZero, ContractState.writeSlot] using hl.newWords

/-- The legacy boundary deliberately imposes no value on the three old
aggregate counters. Changing them preserves all boundary components. -/
theorem legacy_aggregate_write {s : ContractState} (hl : LegacyUpgradeState s)
    (n : Nat) (v : Uint256) (hn : n ∈ ([211, 212, 218] : List Nat)) :
    LegacyUpgradeState (Links.writeKey s (.contractSlot (strategyOf s).toNat n) v) := by
  have hlt (k : StorageKey) :
      ((Links.writeKey s (.contractSlot (strategyOf s).toNat n) v).storageWords k).val < 2 ^ 256 :=
    ((Links.writeKey s (.contractSlot (strategyOf s).toNat n) v).storageWords k).isLt
  have ha : Steps.AddrKeep s (Links.writeKey s (.contractSlot (strategyOf s).toNat n) v) := by
    refine ⟨rfl, rfl, ?_⟩
    intro k hk
    cases k <;> simp [Steps.IsAddrKey] at hk <;> simp [Links.writeKey]
  have hs : strategyOf (Links.writeKey s (.contractSlot (strategyOf s).toNat n) v) = strategyOf s :=
    congrArg wordToAddress (ha.keys (.addr Cdo.IdleCDOEpochVariant.strategy.slot) trivial)
  have ht : tokenOf (Links.writeKey s (.contractSlot (strategyOf s).toNat n) v) = tokenOf s :=
    congrArg wordToAddress (ha.keys (.addr Cdo.IdleCDOEpochVariant.token.slot) trivial)
  have hall : DeploymentAllowances (Links.writeKey s (.contractSlot (strategyOf s).toNat n) v) := by
    constructor
    · simpa [Links.writeKey, ContractState.withStorageWords, tokenOf, strategyOf,
        ContractState.readAddrSlot, ContractState.storageAddr] using hl.allowances.underlying_to_strategy
    · simpa [Links.writeKey, ContractState.withStorageWords, strategyOf,
        ContractState.readAddrSlot, ContractState.storageAddr] using hl.allowances.shares_to_strategy
    · simpa [Links.writeKey, ContractState.withStorageWords, tokenOf, strategyOf,
        ContractState.readAddrSlot, ContractState.storageAddr] using hl.allowances.no_reverse_underlying
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try (solve |
    apply deployment_of_keep hl.deployment ha
    simp [ContractState.readSlot, ContractState.storage, Links.writeKey])
  all_goals try (solve |
    rw [ht]; constructor
    · simpa [Links.writeKey] using hl.underlying.balances_le_supply
    · exact hlt (.contractSlot (tokenOf s).toNat 2))
  all_goals try (solve |
    rw [hs]; constructor
    · simpa [Links.writeKey] using hl.strategy.balances_le_supply
    · exact hlt (.contractSlot (strategyOf s).toNat 103))
  all_goals try exact hall
  all_goals unfold NewWordsZero at *
  all_goals rw [hs]
  all_goals simpa [NewWordsZero, Links.writeKey] using hl.newWords

theorem legacy_not_initialized {s : ContractState} (h : LegacyUpgradeState s) :
    ¬ RecoveryInitialized s := by
  have hz := h.newWords.1 231 (by simp)
  simpa [RecoveryInitialized, IdleCreditVault.defaultRecoveryInitialized, hz]

/-- No implementation swap alone establishes the deployment predicate. -/
theorem legacy_not_deployState {s : ContractState} (h : LegacyUpgradeState s) :
    ¬ DeployState s := fun hd => legacy_not_initialized h hd.initialized

/-- Every successful generated migration initializes recovery, independently
of whether it normalized a closed vault's aggregate counters. -/
theorem migration_initializes {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {v : Unit}
    (h : IdleCreditVault._ensureDefaultRecoveryInitialized ctx s = .success v t) :
    t.readSlot 231 ≠ 0 := by
  change t.storageWords (.slot 231) ≠ 0
  rw [(Steps._ensureDefaultRecoveryInitialized_success h).1]
  exact Invariant.recoveryInitializedWords_flag s

/-- All generated user-receipt keys survive migration, including APR0
principal/settled principal/interest and epoch ownership data. This is a
storage preservation claim; cash backing is a separate obligation. -/
theorem migration_preserves_nonaggregate {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {v : Unit}
    (h : IdleCreditVault._ensureDefaultRecoveryInitialized ctx s = .success v t)
    (k : StorageKey) (h231 : k ≠ .slot 231) (h214 : k ≠ .slot 214)
    (h211 : k ≠ .slot 211) (h218 : k ≠ .slot 218) :
    t.storageWords k = s.storageWords k :=
  Steps._ensureDefaultRecoveryInitialized_frame h k h231 h214 h211 h218

/-- With no unfunded legacy requests, the generated migration body succeeds
without any external observations. The context is arbitrary. -/
theorem migration_zero_pending {ctx : Contracts.ExecutableCallContext} {s : ContractState}
    (hi : s.readSlot 231 = 0) (hn : s.readSlot 211 = 0) (hp : s.readSlot 212 = 0) :
    IdleCreditVault._ensureDefaultRecoveryInitialized ctx s =
      .success () ((s.writeSlot 231 1).writeSlot 214 0) := by
  simp [IdleCreditVault._ensureDefaultRecoveryInitialized,
    IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.pendingWithdraws,
    IdleCreditVault.pendingInstantWithdraws, IdleCreditVault.canTransfer,
    Bind.bind, Pure.pure, getStorage, setStorage, Verity.bind, hi, hn, hp]

/-- The strategy coordinate adapter needs wiring, token consistency and
approvals, but no initialized pre-state when the post-state flag is proved.
-/
theorem legacy_deployState_of_strategyRequest_exit {s t : ContractState}
    (hi : LegacyUpgradeState s)
    (hf : StrategyRequestFrame (s.enterHop s.thisAddress (strategyOf s)) t)
    (ht : ActiveTokenConsistency t 101 103) (hflag : t.readSlot 231 ≠ 0) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  let e := s.exitHop t s.thisAddress (strategyOf s)
  have hne := Steps.natne hi.deployment.cdo.ne_strat
  have hw := strategyRequestFrame_ownWorld hf
  have hcdo (k : StorageKey) (hp : k.isPlainNonSlot = true) : e.storageWords k = s.storageWords k :=
    ClaimCore.exitHop_plainNonSlot s t _ _ hne hw k hp
  have hslot (n : Nat) : e.readSlot n = s.readSlot n :=
    ClaimCore.exitHop_slot s t _ _ hne hw n
  have hst : strategyOf e = strategyOf s := congrArg wordToAddress (hcdo (.addr 212) rfl)
  have htok : tokenOf e = tokenOf s := congrArg wordToAddress (hcdo (.addr IdleCDOEpochVariant.token.slot) rfl)
  have ha : Steps.AddrKeep s e := by
    have hh := Steps.AddrKeep.hop (f := fun _ => t) hne (strategyRequestFrame_addrKeep hf)
    exact ⟨rfl, rfl, hh.keys⟩
  refine ⟨deployment_of_keep hi.deployment ha (hslot _), ?_, ?_, ?_, ?_⟩
  · rw [htok]
    have hct (n : Nat) := ClaimCore.exitHop_contractSlot_other s t s.thisAddress (strategyOf s)
      hne hw (tokenOf s).toNat (Steps.natne hi.deployment.cdo.ne_tok.symm)
      (Steps.natne hi.deployment.cdo.strat_ne_tok.symm) n
    have hcb (a : Address) := ClaimCore.exitHop_scoped_other s t s.thisAddress (strategyOf s)
      hne hw (tokenOf s).toNat (Steps.natne hi.deployment.cdo.ne_tok.symm)
      (Steps.natne hi.deployment.cdo.strat_ne_tok.symm) (.map 0 a)
    constructor
    · change (∑ u : Fin (2 ^ 160), (e.storageWords (.scoped (tokenOf s).toNat
        (.map 0 (Core.Address.ofNat u.val)))).val) ≤
        (e.storageWords (.contractSlot (tokenOf s).toNat 2)).val
      have hbal (u : Fin (2 ^ 160)) : e.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val))) = s.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val))) := hcb (Core.Address.ofNat u.val)
      simp_rw [hbal]
      rw [hct 2]
      exact hi.underlying.balances_le_supply
    · exact (e.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
  · rw [hst]
    exact tokenConsistency_exitHop hne ht
  · unfold RecoveryInitialized
    rw [hst, ClaimCore.exitHop_contractSlot_callee s t _ _ hne]
    exact hflag
  · have hethis : e.thisAddress = s.thisAddress := rfl
    constructor
    · rw [htok, hst, hethis]
      rw [ClaimCore.exitHop_scoped_other s t _ _ hne hw (tokenOf s).toNat
        (Steps.natne hi.deployment.cdo.ne_tok.symm)
        (Steps.natne hi.deployment.cdo.strat_ne_tok.symm)]
      exact hi.allowances.underlying_to_strategy
    · rw [hst, hethis, ClaimCore.exitHop_scoped_callee s t _ _ hne _ rfl]
      rw [hf.keys (.map2 ERC20Upgradeable._allowances.slot s.thisAddress (strategyOf s)) trivial,
        ClaimCore.enterHop_plainNonSlot s s.thisAddress (strategyOf s)
          (.map2 ERC20Upgradeable._allowances.slot s.thisAddress (strategyOf s)) rfl]
      exact hi.allowances.shares_to_strategy
    · rw [htok, hst, hethis]
      rw [ClaimCore.exitHop_scoped_other s t _ _ hne hw (tokenOf s).toNat
        (Steps.natne hi.deployment.cdo.ne_tok.symm)
        (Steps.natne hi.deployment.cdo.strat_ne_tok.symm)]
      exact hi.allowances.no_reverse_underlying

/-- Every successful generated migration hop establishes DeployState,
including the closed aggregate-reset branch. -/
theorem successful_migration_deployState {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {v : Unit} (hl : LegacyUpgradeState s)
    (h : Contract.hopCall (strategyOf s)
      (IdleCreditVault._ensureDefaultRecoveryInitialized ctx) s = .success v t) :
    DeployState t := by
  obtain ⟨a, ha, rfl⟩ := (hopCall_success hl.deployment.cdo.ne_strat).mp h
  have hw := Steps._ensureDefaultRecoveryInitialized_success ha
  have hf : StrategyRequestFrame (s.enterHop s.thisAddress (strategyOf s)) a := by
    refine ⟨hw.2.1, hw.2.2, ?_⟩
    intro k hk
    rw [hw.1]
    cases k <;> simp [StrategyRequestProtected] at hk <;>
      simp [Steps.recoveryInitializedWords]
  apply legacy_deployState_of_strategyRequest_exit hl hf
  · apply activeTokenConsistency_of_storage (tokenConsistency_enterHop hl.strategy)
    · exact migration_preserves_nonaggregate ha (.slot 103) (by decide) (by decide) (by decide) (by decide)
    · intro u
      exact migration_preserves_nonaggregate ha (.map 101 u) (by simp) (by simp) (by simp) (by simp)
  · exact migration_initializes ha

/-- Every successful first normal request establishes DeployState. The
success premise is weaker than zero pending totals: it also permits the
closed nondefaulted legacy reset. No receipt backing is inferred. -/
theorem first_requestWithdraw_deployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount principal : Uint256}
    {user : Address} {v : Unit} (hl : LegacyUpgradeState s)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  have ht := (strategy_requestWithdraw_preserves_activeTokenConsistency ctx amount principal user)
    _ _ _ (tokenConsistency_enterHop hl.strategy) h
  have hf := (strategy_requestWithdraw_protected ctx amount principal user) _ _ _ trivial h
  exact legacy_deployState_of_strategyRequest_exit hl hf.1 ht.2
    (strategy_requestWithdraw_preserves_initialized ctx amount user principal (run_success_iff.mpr h))

/-- Every successful first instant request establishes DeployState, with
no additional accounting hypothesis beyond the legacy boundary. -/
theorem first_requestInstantWithdraw_deployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {user : Address} {v : Unit} (hl : LegacyUpgradeState s)
    (h : IdleCreditVault.requestInstantWithdraw ctx amount user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  have ht := (strategy_requestInstantWithdraw_preserves_activeTokenConsistency ctx amount user)
    _ _ _ (tokenConsistency_enterHop hl.strategy) h
  have hf := (strategy_requestInstantWithdraw_protected ctx amount user) _ _ _ trivial h
  exact legacy_deployState_of_strategyRequest_exit hl hf.1 ht.2
    (requestInstantWithdraw_preserves_initialized ctx amount user (run_success_iff.mpr h))

namespace Scenarios
open Steps.Witness Cdo
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Closed legacy APR0 state from the existing coherent generated witness. -/
def closed : ContractState := LegacyReset.before
def funded : ContractState :=
  Links.writeKey (Links.writeKey closed (.contractSlot strat.toNat 211) 0) (.contractSlot strat.toNat 218) 0
def running : ContractState := closed.writeSlot IdleCDOEpochVariant.epochEndDate.slot 1
def instant : ContractState := Links.writeKey closed (.contractSlot strat.toNat 212) 1
def defaulted : ContractState := closed.writeSlot IdleCDOEpochVariant.defaulted.slot 1
def migrate (s : ContractState) : ContractResult Unit :=
  IdleCreditVault._ensureDefaultRecoveryInitialized ctx (s.enterHop cdo strat)

/-- Non-vacuity: the coherent existing closed APR0 state satisfies the
conditional legacy layout predicate, rather than only a migration guard. -/
theorem closed_legacy : LegacyUpgradeState closed := by
  have hnStrat : strat.toNat = 3 := by decide +kernel
  have hnTok : tok.toNat = 4 := by decide +kernel
  have hnCdo : cdo.toNat = 7 := by decide +kernel
  have hnAa : aa.toNat = 1 := by decide +kernel
  have hnBb : bb.toNat = 2 := by decide +kernel
  refine ⟨LegacyReset.before_deployment, LegacyReset.underlying_consistent,
    LegacyReset.strategy_consistent, LegacyReset.before_allowances, ?_⟩
  have hs : strategyOf closed = strat := by decide +kernel
  unfold NewWordsZero
  rw [hs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro u
    simp [closed, LegacyReset.before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, hnStrat, hnTok, hnCdo, hnAa, hnBb]
  · intro u e
    simp [closed, LegacyReset.before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, hnStrat, hnTok, hnCdo, hnAa, hnBb]
  · intro e n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;>
      simp [closed, LegacyReset.before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
        Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
        ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
        Verity.defaultState, hnStrat, hnTok, hnCdo, hnAa, hnBb]

theorem running_legacy : LegacyUpgradeState running :=
  legacy_cdo_phase_write closed_legacy _ _ (by decide +kernel)

theorem defaulted_legacy : LegacyUpgradeState defaulted :=
  legacy_cdo_phase_write closed_legacy _ _ (by decide +kernel)

theorem funded_legacy : LegacyUpgradeState funded := by
  have hs0 : strategyOf closed = strat := by decide +kernel
  have h1 : LegacyUpgradeState (Links.writeKey closed (.contractSlot strat.toNat 211) 0) := by
    simpa only [hs0] using legacy_aggregate_write closed_legacy 211 0 (by simp)
  have hs : strategyOf (Links.writeKey closed (.contractSlot strat.toNat 211) 0) = strat := by
    decide +kernel
  simpa only [hs, funded] using legacy_aggregate_write h1 218 0 (by simp)

theorem instant_legacy : LegacyUpgradeState instant := by
  have hs : strategyOf closed = strat := by decide +kernel
  simpa only [hs, instant] using legacy_aggregate_write closed_legacy 212 1 (by simp)

theorem funded_migrates : okB (migrate funded) = true := by decide +kernel
theorem closed_migrates : okB (migrate closed) = true := by decide +kernel
theorem running_reverts : okB (migrate running) = false := by decide +kernel
theorem instant_reverts : okB (migrate instant) = false := by decide +kernel
theorem defaulted_pending_reverts : okB (migrate defaulted) = false := by decide +kernel

/-- Default itself is not a migration veto when both pending totals are zero. -/
theorem defaulted_funded_migrates :
    okB (migrate (funded.writeSlot IdleCDOEpochVariant.defaulted.slot 1)) = true := by
  decide +kernel

theorem funded_first_request_succeeds :
    okB ((IdleCreditVault.requestWithdraw ctx 0 user 0).run
      (funded.enterHop cdo strat)) = true := by decide +kernel

/-- A positive request executes the generated migration and request body. -/
theorem funded_first_nonzero_request_succeeds :
    okB ((IdleCreditVault.requestWithdraw ctx 1 user 1).run
      (funded.enterHop cdo strat)) = true := by decide +kernel

theorem closed_first_request_succeeds :
    okB ((IdleCreditVault.requestWithdraw ctx 0 user 0).run
      (closed.enterHop cdo strat)) = true := by decide +kernel

theorem running_request_reverts :
    okB ((IdleCreditVault.requestWithdraw ctx 0 user 0).run
      (running.enterHop cdo strat)) = false := by decide +kernel

theorem running_instant_request_reverts :
    okB ((IdleCreditVault.requestInstantWithdraw ctx 0 user).run
      (running.enterHop cdo strat)) = false := by decide +kernel

theorem instant_request_reverts :
    okB ((IdleCreditVault.requestInstantWithdraw ctx 0 user).run
      (instant.enterHop cdo strat)) = false := by decide +kernel

theorem defaulted_finalize_reverts :
    okB ((IdleCreditVault.finalizeDefaultRecovery ctx 0 user).run
      (defaulted.enterHop cdo strat)) = false := by decide +kernel

theorem running_partial_funding_reverts :
    okB ((IdleCreditVault.collectWithdrawFunds ctx 199).run
      (running.enterHop cdo strat)) = false := by decide +kernel

theorem running_loss_allocation_reverts :
    okB (IdleCreditVault.previewLossAdjustedWithdrawFunds ctx 1
      (running.enterHop cdo strat)) = false := by decide +kernel

/-- Cash is explicitly supplied without silently assuming that closure
alone creates it. User receipts and the recovery flag are unchanged. -/
def backedClosed : ContractState :=
  let s := Links.writeKey LegacyReset.after (.scoped tok.toNat (.map 0 strat)) 200
  Links.writeKey s (.scoped tok.toNat (.map 0 user)) 99999800

def claim : ContractResult Uint256 :=
  (IdleCreditVault.claimWithdrawRequest ctx user).run (backedClosed.enterHop cdo strat)

theorem closed_claim_succeeds : okB claim = true := by decide +kernel

theorem closed_claim_pays_principal :
    (match claim with
    | .success amount t => decide (amount = 200 ∧
        t.storageWords (.scoped tok.toNat (.map 0 user)) = 100000000 ∧
        t.readMap 101 user = 0 ∧ t.readMapChain 219 [user.toNat] 0 = 0)
    | .revert _ _ => false) = true := by decide +kernel

theorem unbacked_closed_claim_reverts :
    okB ((IdleCreditVault.claimWithdrawRequest ctx user).run
      (LegacyReset.after.enterHop cdo strat)) = false := by decide +kernel

/-- Fully funded legacy normal receipt, with no epoch ownership mapping.
Cash is moved from the user's initial balance to the strategy projection. -/
def normalFunded : ContractState :=
  let s := Links.writeKey funded (.scoped strat.toNat (.mapChain 219 [user.toNat] 0)) 0
  let s := Links.writeKey s (.scoped strat.toNat (.map 209 user)) 200
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 200
  Links.writeKey s (.scoped tok.toNat (.map 0 user)) 99999800

def instantFunded : ContractState :=
  let s := Links.writeKey funded (.scoped strat.toNat (.mapChain 219 [user.toNat] 0)) 0
  let s := Links.writeKey s (.scoped strat.toNat (.map 210 user)) 200
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 200
  Links.writeKey s (.scoped tok.toNat (.map 0 user)) 99999800

def normalClaimAfterMigration : ContractResult Uint256 :=
  match (IdleCreditVault.requestWithdraw ctx 0 user 0).run (normalFunded.enterHop cdo strat) with
  | .success _ i => (IdleCreditVault.claimWithdrawRequest ctx user).run i
  | .revert msg i => .revert msg i

def instantClaimAfterMigration : ContractResult Unit :=
  match (IdleCreditVault.requestWithdraw ctx 0 user 0).run (instantFunded.enterHop cdo strat) with
  | .success _ i => (IdleCreditVault.claimInstantWithdrawRequest ctx user).run i
  | .revert msg i => .revert msg i

theorem funded_legacy_normal_claim_pays :
    (match normalClaimAfterMigration with
    | .success amount t => decide (amount = 200 ∧
        t.storageWords (.scoped tok.toNat (.map 0 user)) = 100000000 ∧
        t.readMap 209 user = 0 ∧ t.readMap 101 user = 0)
    | .revert _ _ => false) = true := by decide +kernel

theorem funded_legacy_instant_claim_pays :
    (match instantClaimAfterMigration with
    | .success _ t => decide (
        t.storageWords (.scoped tok.toNat (.map 0 user)) = 100000000 ∧
        t.readMap 210 user = 0 ∧ t.readMap 101 user = 0)
    | .revert _ _ => false) = true := by decide +kernel

/-- Both pending totals are zero and the retained current-stamp APR0
receipt has its cash and shares. Missing historical epoch classification
is deliberately not supplied by LegacyUpgradeState. -/
def defaultedFundedApr0 : ContractState :=
  let s := Links.writeKey funded (.scoped tok.toNat (.map 0 strat)) 200
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 user)) 99999800
  s.writeSlot IdleCDOEpochVariant.defaulted.slot 1

abbrev strategyIndex : Fin (2 ^ 160) := ⟨3, by decide +kernel⟩

theorem strategy_address_index (u : Fin (2 ^ 160)) :
    Core.Address.ofNat u.val = strat ↔ u = strategyIndex := by
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg Core.Address.toNat h
    change u.val % (2 ^ 160) = 3 at hv
    rw [Nat.mod_eq_of_lt u.isLt] at hv
    exact hv
  · intro h; subst u; decide +kernel

theorem defaultedFundedApr0_underlying :
    TokenConsistency defaultedFundedApr0 tok 0 2 := by
  apply tokenConsistency_of_two_balances RequestResetCE.requester strategyIndex 99999800 200
  · intro u
    have hfirst := RequestResetCE.address_index u
    have hsecond := strategy_address_index u
    have hnStrat : strat.toNat = 3 := by decide +kernel
    have hnTok : tok.toNat = 4 := by decide +kernel
    have hnCdo : cdo.toNat = 7 := by decide +kernel
    have hnAa : aa.toNat = 1 := by decide +kernel
    have hnBb : bb.toNat = 2 := by decide +kernel
    by_cases hf : u = RequestResetCE.requester
    · subst u; decide +kernel
    · by_cases hs : u = strategyIndex
      · subst u; decide +kernel
      · simp [defaultedFundedApr0, funded, closed, LegacyReset.before, CE4Deployed.before,
          CE4.before, epochDD, epochBase, cdoBase, Links.writeKey, Links.writeScopedAddr,
          ContractState.writeContractSlot, ContractState.writeSlot, ContractState.writeAddrSlot,
          ContractState.withStorageWords, Verity.defaultState, hfirst, hsecond, hf, hs,
          hnStrat, hnTok, hnCdo, hnAa, hnBb]
  · decide +kernel

/-- The funded default counter-scenario satisfies the same conditional
legacy boundary, including A-TOK-1 in both full address domains. -/
theorem defaultedFundedApr0_legacy : LegacyUpgradeState defaultedFundedApr0 := by
  have hs : strategyOf defaultedFundedApr0 = strat := by decide +kernel
  have ht : tokenOf defaultedFundedApr0 = tok := by decide +kernel
  have hsf : strategyOf funded = strat := by decide +kernel
  have hnStrat : strat.toNat = 3 := by decide +kernel
  have hnTok : tok.toNat = 4 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    all_goals decide +kernel
  · rw [ht]; exact defaultedFundedApr0_underlying
  · rw [hs]; constructor
    · have hm (u : Address) :
        defaultedFundedApr0.storageWords (.scoped strat.toNat (.map 101 u)) =
        LegacyReset.before.storageWords (.scoped strat.toNat (.map 101 u)) := by
        simp [defaultedFundedApr0, funded, closed, Links.writeKey,
          ContractState.writeSlot, hnStrat, hnTok]
      have htotal : defaultedFundedApr0.storageWords (.contractSlot strat.toNat 103) =
          LegacyReset.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
      simpa only [ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply, hm, htotal]
        using LegacyReset.strategy_consistent.balances_le_supply
    · exact (defaultedFundedApr0.storageWords (.contractSlot strat.toNat 103)).isLt
  · constructor <;> decide +kernel
  · have hn := funded_legacy.newWords
    unfold NewWordsZero at hn ⊢
    rw [hs]
    rw [hsf] at hn
    simpa [defaultedFundedApr0, Links.writeKey, ContractState.writeSlot, hnStrat, hnTok] using hn

def fundedDefaultResult : ContractResult Uint256 :=
  (IdleCreditVault.finalizeDefaultRecovery ctx 0 user).run (defaultedFundedApr0.enterHop cdo strat)

def fundedDefaultAfter : ContractState := match fundedDefaultResult with
  | .success _ t => t
  | .revert _ t => t

theorem defaulted_funded_apr0_finalize_succeeds : okB fundedDefaultResult = true := by
  decide +kernel

/-- Finalization classifies current-stamp APR0 as default-epoch principal;
its subsequent subtraction from the zero pending aggregate reverts. -/
theorem defaulted_funded_current_apr0_claim_reverts :
    okB ((IdleCreditVault.claimWithdrawRequest ctx user).run fundedDefaultAfter) = false := by
  decide +kernel

theorem defaulted_funded_current_apr0_backing_remains :
    fundedDefaultAfter.readSlot 231 = 1 ∧ fundedDefaultAfter.readSlot 225 = 1 ∧
    fundedDefaultAfter.readSlot 211 = 0 ∧ fundedDefaultAfter.readSlot 212 = 0 ∧
    fundedDefaultAfter.readMapChain 219 [user.toNat] 0 = 200 ∧
    fundedDefaultAfter.readMap 101 user = 200 ∧
    fundedDefaultAfter.storageWords (.scoped tok.toNat (.map 0 strat)) = 200 := by
  decide +kernel

/-- In the non-defaulted phase, Inv' requires current-epoch APR0 aggregate
equality. The preserved principal defeats that equality after the closed reset.
This is an invariant-statement counterexample, not principal deletion. -/
theorem closed_reset_not_inv' : ¬ Inv' LegacyReset.after := by
  intro hi
  have hsingle := Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin (2 ^ 160))))
    (f := fun u => openAPR0Principal LegacyReset.after (Core.Address.ofNat u.val))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ RequestResetCE.requester)
  have hp : openAPR0Principal LegacyReset.after
      (Core.Address.ofNat RequestResetCE.requester.val) = 200 := by decide +kernel
  have hz : (LegacyReset.after.storageWords (.contractSlot (strategyOf LegacyReset.after).toNat
      IdleCreditVault.apr0TotalPrincipal.slot)).val = 0 := by decide +kernel
  have hdefaulted0 : LegacyReset.after.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
    decide +kernel
  have he := hi.apr0.1 hdefaulted0
  unfold OpenAPR0Accounting at he
  rw [← he, hp, hz] at hsingle
  omega

theorem closed_reset_keeps_principal :
    LegacyReset.after.storageWords (.contractSlot strat.toNat 211) = 0 ∧
    LegacyReset.after.storageWords (.contractSlot strat.toNat 218) = 0 ∧
    LegacyReset.after.storageWords (.scoped strat.toNat (.mapChain 219 [user.toNat] 0)) = 200 ∧
    LegacyReset.after.storageWords (.scoped strat.toNat (.map 101 user)) = 200 := by
  decide +kernel

end Scenarios

end ParetoCreditVault.Audit.Verity.Source.Upgrade
