import ParetoCreditVault.Audit.Verity.Source.InvFinalizeSelfEntries

/-!
INV-1 track I-c, iteration 3, part (3b): public strategy-entry corollaries
of the self-allowance replay. For every generated strategy entry reached by
the CDO hop (deposit/epoch group, request/claim group, finalization group,
collection group), `StrategySelfAllowanceZero` holds after the hop exit.
-/

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem selfTokenState_enter {s : ContractState} (hi : DeployState s) (hz : StrategySelfAllowanceZero s) :
    SelfTokenState s.thisAddress (strategyOf s) (tokenOf s) (s.enterHop s.thisAddress (strategyOf s)) := by
  have h := strategyTokenState_enter hi
  have huc := Steps.natne hi.deployment.cdo.ne_tok.symm
  have hus := Steps.natne hi.deployment.cdo.strat_ne_tok.symm
  refine ⟨h.active, h.underlying, h.shares, h.forward, h.reverse, ?_, h.initialized, h.this_eq,
    h.sender_eq, h.cdo_eq, h.token_eq, h.underlying_eq, h.ne_token⟩
  change (s.enterHop s.thisAddress (strategyOf s)).storageWords
    (.scoped (tokenOf s).toNat (.map2 1 (strategyOf s) (strategyOf s))) = _
  rw [enterHop_scoped_other s _ _ _ _ huc hus]
  exact hz

theorem selfAllowance_exit {s q : ContractState} (hi : DeployState s)
    (hq : SelfTokenState s.thisAddress (strategyOf s) (tokenOf s) q)
    (hf : StrategyTokenFrame (strategyOf s) (tokenOf s) (s.enterHop s.thisAddress (strategyOf s)) q) :
    StrategySelfAllowanceZero (s.exitHop q s.thisAddress (strategyOf s)) := by
  let e := s.exitHop q s.thisAddress (strategyOf s)
  have hne := Steps.natne hi.deployment.cdo.ne_strat
  have huc := Steps.natne hi.deployment.cdo.ne_tok.symm
  have hus := Steps.natne hi.deployment.cdo.strat_ne_tok.symm
  have ha : Steps.AddrKeep s e := by
    have hh := Steps.AddrKeep.hop (f := fun _ => q) hne hf.addr
    exact ⟨rfl, rfl, hh.keys⟩
  have hst : strategyOf e = strategyOf s := congrArg wordToAddress (ha.keys (.addr 212) trivial)
  have htok : tokenOf e = tokenOf s := congrArg wordToAddress
    (ha.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  unfold StrategySelfAllowanceZero
  change e.storageWords _ = 0
  rw [hst, htok]
  rw [exitHop_scoped_other_word s q s.thisAddress (strategyOf s) (tokenOf s).toNat _ huc hus]
  exact hq.self


/-- Generic per-entry lift: any strategy body satisfying the self-allowance
Hoare frame, entered from a deployed CDO state, preserves the clause. -/
theorem selfAllowance_entry {α : Type} {body : Contract α} {s q : ContractState} {v : α}
    (hb : Hoare (selfTokenFrm s.thisAddress (strategyOf s) (tokenOf s)) body)
    (hi : DeployState s) (hz : StrategySelfAllowanceZero s)
    (h : body (s.enterHop s.thisAddress (strategyOf s)) = .success v q) :
    StrategySelfAllowanceZero (s.exitHop q s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, hq⟩ := hb _ _ _ (selfTokenState_enter hi hz) h
  exact selfAllowance_exit hi hq hf

/-- Task 3, all strategy entry groups reachable from the CDO. -/
theorem strategy_entries_preserve_selfAllowance (cdo strat tok : Address)
    (ctx : Contracts.ExecutableCallContext) (amount principal : Uint256) (user src : Address)
    (apr duration buffer : Uint256) :
    -- deposit / epoch group
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.deposit ctx amount) ∧
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.mintStrategyTokens amount) ∧
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.burnStrategyTokens amount) ∧
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.sendInterestAndDeposits ctx amount) ∧
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.setAprsWithBuffer ctx apr duration buffer) ∧
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.prepareStopEpochWithApr0 ctx amount) ∧
    -- collection group
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.collectInstantWithdrawFunds ctx amount) ∧
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.collectWithdrawFunds ctx amount) ∧
    -- claim group
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.claimWithdrawRequest ctx user) ∧
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.claimInstantWithdrawRequest ctx user) ∧
    -- default / finalization group
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.reserveDefaultRecovery amount) ∧
    Hoare (selfTokenFrm cdo strat tok) (IdleCreditVault.finalizeDefaultRecovery ctx amount src) :=
  ⟨selfTokenFrm_deposit _ _ _ _ _, selfTokenFrm_mintStrategyTokens _ _ _ _,
    selfTokenFrm_burnStrategyTokens _ _ _ _, selfTokenFrm_sendInterestAndDeposits _ _ _ _ _,
    selfTokenFrm_setAprsWithBuffer _ _ _ _ _ _ _, selfTokenFrm_prepareStopEpochWithApr0 _ _ _ _ _,
    selfTokenFrm_collectInstantWithdrawFunds _ _ _ _ _, selfTokenFrm_collectWithdrawFunds _ _ _ _ _,
    selfTokenFrm_claimWithdrawRequest _ _ _ _ _, selfTokenFrm_claimInstantWithdrawRequest _ _ _ _ _,
    selfTokenFrm_reserveDefaultRecovery _ _ _ _, selfTokenFrm_finalizeDefaultRecovery _ _ _ _ _ _⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
open ParetoCreditVault.Audit.Common.Exec

/-- Joint non-vacuity of `selfAllowance_entry` for the finalization entry:
all hypotheses on the CE pre-state, with an actual successful strategy hop. -/
theorem selfAllowance_entry_nonvacuous : ∃ s q v,
    DeployState s ∧ StrategySelfAllowanceZero s ∧
    IdleCreditVault.finalizeDefaultRecovery ctx 0 user (s.enterHop s.thisAddress (strategyOf s)) = .success v q ∧
    StrategySelfAllowanceZero (s.exitHop q s.thisAddress (strategyOf s)) := by
  have hok : okB ((IdleCreditVault.finalizeDefaultRecovery ctx 0 user).run
      (before.enterHop before.thisAddress (strategyOf before))) = true := by decide +kernel
  obtain ⟨v,q,hr⟩ := ok_of_okB hok
  have h := run_success_iff.mp hr
  have hD : DeployState before := before_InvD.1
  exact ⟨before, q, v, hD, before_selfAllowance, h,
    selfAllowance_entry (selfTokenFrm_finalizeDefaultRecovery _ _ _ _ _ _) hD before_selfAllowance h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE
