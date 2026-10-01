import ParetoCreditVault.Audit.Verity.Source.InvariantRunning
/-! Full strengthened strategy funding, request and instant-claim laws.
The paused-state construction is a support witness, not a reachability claim. -/
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem invD_of_phase4_addr_scalar {s t : ContractState} (hi : InvD s)
    (hp : Phase4InvD t) (ha : AddrKeep s t)
    (hr : t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = s.readSlot IdleCDOEpochVariant.isEpochRunning.slot)
    (hs : t.readSlot IdleCDOEpochVariant._paused.slot = s.readSlot IdleCDOEpochVariant._paused.slot) : InvD t := by
  apply InvD.ofPhase4 hp (hi.2.running_paused.transport hr hs)
  exact distinct_tranches_of_addrKeep hi ha

theorem invD_addr_scalar_support_nonvacuous : ∃ s t,
    InvD s ∧ Phase4InvD t ∧ AddrKeep s t ∧
    t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ∧
    t.readSlot IdleCDOEpochVariant._paused.slot = s.readSlot IdleCDOEpochVariant._paused.slot ∧ InvD t := by
  have hi := DepositNonvacuity.before_InvD
  exact ⟨DepositNonvacuity.before,DepositNonvacuity.before,hi,hi.phase4,AddrKeep.refl _,rfl,rfl,hi⟩

theorem strategy_requestInstantWithdraw_preserves_InvD {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {user : Address} {v : Unit}
    (hi : InvD s) (hneUser : user ≠ s.thisAddress)
    (h : IdleCreditVault.requestInstantWithdraw ctx amount user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hp := InstantRequestClosure.strategy_requestInstantWithdraw_preserves_Phase4InvD hi.phase4 hneUser h
  have hf := ((strategy_requestInstantWithdraw_protected ctx amount user) _ v t trivial h).1
  have hw := strategyRequestFrame_ownWorld hf
  have ha := strategyRequestFrame_addrKeep hf
  have hn := natne hi.1.deployment.cdo.ne_strat
  have hao : AddrKeep s (s.exitHop t s.thisAddress (strategyOf s)) := by
    refine ⟨rfl,rfl,?_⟩
    intro k hk
    have hh := (AddrKeep.hop (f := fun _ => t) hn ha).keys k hk
    simpa only [hopEffect,withJ_storageWords] using hh
  exact invD_of_phase4_addr_scalar hi hp hao
    (ClaimCore.exitHop_slot s t _ _ hn hw _) (ClaimCore.exitHop_slot s t _ _ hn hw _)

theorem strategy_requestWithdraw_preserves_InvD {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount principal : Uint256} {user : Address} {v : Unit}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : InvD s) (hneUser : user ≠ s.thisAddress)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hp := NormalRequestClosure.strategy_requestWithdraw_preserves_Phase4InvD href hi.phase4 hneUser h
  have hf := ((strategy_requestWithdraw_protected ctx amount principal user) _ v t trivial h).1
  have hw := strategyRequestFrame_ownWorld hf
  have ha := strategyRequestFrame_addrKeep hf
  have hn := natne hi.1.deployment.cdo.ne_strat
  have hao : AddrKeep s (s.exitHop t s.thisAddress (strategyOf s)) := by
    refine ⟨rfl,rfl,?_⟩
    intro k hk
    have hh := (AddrKeep.hop (f := fun _ => t) hn ha).keys k hk
    simpa only [hopEffect,withJ_storageWords] using hh
  exact invD_of_phase4_addr_scalar hi hp hao
    (ClaimCore.exitHop_slot s t _ _ hn hw _) (ClaimCore.exitHop_slot s t _ _ hn hw _)

theorem strategy_claimInstantWithdrawRequest_preserves_InvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Unit}
    (hi : InvD s)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hp := InstantClaimClosure.strategy_claimInstantWithdrawRequest_preserves_Phase4InvD hi.phase4 h
  obtain ⟨hf,_⟩ := strategyTokenFrm_claimInstantWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
    _ v t (strategyTokenState_enter hi.1) h
  have hn := natne hi.1.deployment.cdo.ne_strat
  have hao : AddrKeep s (s.exitHop t s.thisAddress (strategyOf s)) := by
    refine ⟨rfl,rfl,?_⟩
    intro k hk
    have hh := (AddrKeep.hop (f := fun _ => t) hn hf.addr).keys k hk
    simpa only [hopEffect,withJ_storageWords] using hh
  exact invD_of_phase4_addr_scalar hi hp hao
    (strategyToken_exit_callerSlot hi.1 hf _) (strategyToken_exit_callerSlot hi.1 hf _)

theorem cdo_claimInstantWithdrawRequest_preserves_InvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : InvD s)
    (h : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) : InvD t := by
  simp only [IdleCDOEpochVariant.claimInstantWithdrawRequest,
    IdleCDOEpochVariant._strategyClaimInstantWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  peel allowed q1 hAllowed
  obtain ⟨rfl,rfl⟩ := getStorage_inv hAllowed
  peel guard q2 hGuard
  cases guard
  obtain ⟨_,rfl⟩ := Steps.stopEpoch_checkNotAllowed_success _ _ _ hGuard
  peel strat q3 hStrat
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
  peel sender q4 hSender
  obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp h
  exact strategy_claimInstantWithdrawRequest_preserves_InvD hi hq

theorem phase4_pause_repair {s : ContractState} (hi : Phase4InvD s) :
    Phase4InvD (s.writeSlot IdleCDOEpochVariant._paused.slot 1) := by
  let t := s.writeSlot IdleCDOEpochVariant._paused.slot 1
  have hd : DeployState t :=
    (cdoDeployFrm_writeSlot (tokenOf s) (strategyOf s) _ 1 (by decide +kernel) s ⟨hi.1,rfl,rfl⟩).2.1
  have haa : aaOf t = aaOf s := rfl
  have hbb : bbOf t = bbOf s := rfl
  have hst : strategyOf t = strategyOf s := rfl
  have htok : tokenOf t = tokenOf s := rfl
  have hc : t.thisAddress = s.thisAddress := rfl
  have hw (c n : Nat) : t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by simp [t,ContractState.writeSlot]
  have hm (c : Nat) (k : StorageKey) : t.storageWords (.scoped c k) = s.storageWords (.scoped c k) := by simp [t,ContractState.writeSlot]
  have hslot (n : Nat) (hn : n ≠ IdleCDOEpochVariant._paused.slot) : t.readSlot n = s.readSlot n :=
    ContractState.readSlot_writeSlot_other s hn 1
  have hsup (tr : Address) : Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hc]
    split
    · exact hslot _ (by decide +kernel)
    · exact hw _ _
  refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold EmptyOrCheckpoint Checkpoint; rw [haa,hsup,hslot _ (by decide +kernel),hslot _ (by decide +kernel)]; exact hi.2.aa
  · unfold EmptyOrCheckpoint Checkpoint; rw [hbb,hsup,hslot _ (by decide +kernel),hslot _ (by decide +kernel)]; exact hi.2.bb
  · unfold FeeBound; rw [hslot _ (by decide +kernel)]; exact hi.2.fee
  · change PhaseAPR0Accounting t
    have hf := hi.2.apr0
    unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal at hf ⊢
    simp_rw [hst,hm,hw,hslot IdleCDOEpochVariant.defaulted.slot (by decide +kernel)]
    exact hf
  · change NoOrphanReceipts t
    have hf := hi.2.no_orphans
    unfold NoOrphanReceipts receiptShareBasis at hf ⊢
    simp_rw [hst,hm]
    exact hf
  · change ∀ e, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e
    have hf := hi.2.instant_epochs
    unfold instantEpochBucket instantReceipt at hf ⊢
    simp_rw [hst,hm]
    exact hf
  · change ReserveBound t
    have hf := hi.2.reserve
    unfold ReserveBound at hf ⊢
    simp_rw [hst,htok,hm,hw]
    exact hf
  · change CdoNoReceipts t
    have hf := hi.2.cdo_no_receipts
    unfold CdoNoReceipts receiptShareBasis at hf ⊢
    simp_rw [hc,hst,hm]
    exact hf
  · change APR0StampRange t
    have hf := hi.2.stamp_range
    unfold APR0StampRange at hf ⊢
    simp_rw [hst,hm,hw]
    exact hf
  · change ClosedPoolAPR0 t
    have hf := hi.2.closed_pool
    unfold ClosedPoolAPR0 openAPR0Principal at hf ⊢
    simp_rw [hst,hm,hw,hslot IdleCDOEpochVariant.epochEndDate.slot (by decide +kernel),hslot IdleCDOEpochVariant.defaulted.slot (by decide +kernel)]
    exact hf

theorem invD_pause_repair {s : ContractState} (hi : Phase4InvD s) (ht : aaOf s ≠ bbOf s) :
    InvD (s.writeSlot IdleCDOEpochVariant._paused.slot 1) := by
  apply InvD.ofPhase4 (phase4_pause_repair hi)
  · intro _; simp only [ContractState.readSlot_writeSlot_same]; decide +kernel
  · exact ht


theorem strategy_collectWithdrawFunds_preserves_InvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
    (hi : InvD s)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hp := CollectionClosure.strategy_collectWithdrawFunds_preserves_Phase4InvD hi.phase4 h
  obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ := CollectionClosure.normal_collection_frames_repaired hi.phase4 h
  have hn := natne hi.1.deployment.cdo.ne_strat
  have hao : AddrKeep s (s.exitHop t s.thisAddress (strategyOf s)) := by
    refine ⟨rfl,rfl,?_⟩
    intro k hk
    have hh := (AddrKeep.hop (f := fun _ => t) hn ha).keys k hk
    simpa only [hopEffect,withJ_storageWords] using hh
  have hslot (n : Nat) : (s.exitHop t s.thisAddress (strategyOf s)).readSlot n = s.readSlot n := by
    have he := hc n
    change (s.exitHop t s.thisAddress (strategyOf s)).storageWords (.slot n) = s.storageWords (.slot n)
    simp only [ContractState.exitHop,ContractState.switchSlotWorld,ContractState.withStorageWords] at he ⊢
    rw [he]
    simp [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,hn]
  exact invD_of_phase4_addr_scalar hi hp hao (hslot _) (hslot _)

theorem strategy_collectInstantWithdrawFunds_preserves_InvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
    (hi : InvD s)
    (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  by_cases hz : amount = 0
  · subst amount
    have hp := CollectionClosure.strategy_collectInstantWithdrawFunds_preserves_Phase4InvD hi.phase4 h
    rw [CollectionClosure.instant_collect_zero h] at hp ⊢
    have hn := natne hi.1.deployment.cdo.ne_strat
    have hao : AddrKeep s (s.exitHop (s.enterHop s.thisAddress (strategyOf s)) s.thisAddress (strategyOf s)) := by
      refine ⟨rfl,rfl,?_⟩
      intro k hk
      have hh := (AddrKeep.hop (f := fun _ => s.enterHop s.thisAddress (strategyOf s)) hn (AddrKeep.refl _)).keys k hk
      simpa only [hopEffect,withJ_storageWords] using hh
    exact invD_of_phase4_addr_scalar hi hp hao
      (ClaimCore.exitHop_slot s _ _ _ hn (ClaimCore.ownWorld_refl _) _)
      (ClaimCore.exitHop_slot s _ _ _ hn (ClaimCore.ownWorld_refl _) _)
  · have hp := CollectionClosure.strategy_collectInstantWithdrawFunds_preserves_Phase4InvD hi.phase4 h
    obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ := CollectionClosure.instant_collection_frames_repaired hi.phase4 hz h
    have hn := natne hi.1.deployment.cdo.ne_strat
    have hao : AddrKeep s (s.exitHop t s.thisAddress (strategyOf s)) := by
      refine ⟨rfl,rfl,?_⟩
      intro k hk
      have hh := (AddrKeep.hop (f := fun _ => t) hn ha).keys k hk
      simpa only [hopEffect,withJ_storageWords] using hh
    have hslot (n : Nat) : (s.exitHop t s.thisAddress (strategyOf s)).readSlot n = s.readSlot n := by
      have he := hc n
      change (s.exitHop t s.thisAddress (strategyOf s)).storageWords (.slot n) = s.storageWords (.slot n)
      simp only [ContractState.exitHop,ContractState.switchSlotWorld,ContractState.withStorageWords] at he ⊢
      rw [he]
      simp [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,hn]
    exact invD_of_phase4_addr_scalar hi hp hao (hslot _) (hslot _)

theorem pause_repair_support_nonvacuous : ∃ s,
    Phase4InvD s ∧ aaOf s ≠ bbOf s ∧ InvD (s.writeSlot IdleCDOEpochVariant._paused.slot 1) := by
  exact ⟨CE4Deployed.before,CE4Deployed.before_Phase4InvD,by decide +kernel,
    invD_pause_repair CE4Deployed.before_Phase4InvD (by decide +kernel)⟩

theorem strategy_requestWithdraw_strengthened_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    RequestNonvacuity.user ≠ s.thisAddress ∧
    IdleCreditVault.requestWithdraw ctx 1000000 RequestNonvacuity.user 1000000 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  let s := (CE4Deployed.before).writeSlot IdleCDOEpochVariant._paused.slot 1
  have hi : InvD s := invD_pause_repair (CE4Deployed.before_Phase4InvD) (by decide +kernel)
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hok : okB ((IdleCreditVault.requestWithdraw ctx 1000000 RequestNonvacuity.user 1000000).run (s.enterHop s.thisAddress (strategyOf s))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr : IdleCreditVault.requestWithdraw ctx 1000000 RequestNonvacuity.user 1000000 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := run_success_iff.mp h
  exact ⟨s,t,v,hi,href,by decide +kernel,hr,strategy_requestWithdraw_preserves_InvD href hi (by decide +kernel) hr⟩

theorem strategy_requestInstantWithdraw_strengthened_nonvacuous : ∃ s t v,
    InvD s ∧ RequestNonvacuity.user ≠ s.thisAddress ∧
    IdleCreditVault.requestInstantWithdraw ctx 1000000000 RequestNonvacuity.user (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  let s := (CE4Deployed.before).writeSlot IdleCDOEpochVariant._paused.slot 1
  have hi : InvD s := invD_pause_repair (CE4Deployed.before_Phase4InvD) (by decide +kernel)
  have hok : okB ((IdleCreditVault.requestInstantWithdraw ctx 1000000000 RequestNonvacuity.user).run (s.enterHop s.thisAddress (strategyOf s))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr : IdleCreditVault.requestInstantWithdraw ctx 1000000000 RequestNonvacuity.user (s.enterHop s.thisAddress (strategyOf s)) = .success v t := run_success_iff.mp h
  exact ⟨s,t,v,hi,by decide +kernel,hr,strategy_requestInstantWithdraw_preserves_InvD hi (by decide +kernel) hr⟩

theorem strategy_claimInstantWithdrawRequest_strengthened_nonvacuous : ∃ s t v,
    InvD s ∧ 
    IdleCreditVault.claimInstantWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  let s := (ClaimNonvacuity.before true).writeSlot IdleCDOEpochVariant._paused.slot 1
  have hi : InvD s := invD_pause_repair (ClaimNonvacuity.before_Phase4InvD true) (by decide +kernel)
  have hok : okB ((IdleCreditVault.claimInstantWithdrawRequest ctx user).run (s.enterHop s.thisAddress (strategyOf s))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr : IdleCreditVault.claimInstantWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t := run_success_iff.mp h
  exact ⟨s,t,v,hi,hr,strategy_claimInstantWithdrawRequest_preserves_InvD hi hr⟩

theorem strategy_collectWithdrawFunds_strengthened_nonvacuous : ∃ s t v,
    InvD s ∧ 
    IdleCreditVault.collectWithdrawFunds ctx 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  let s := (FundingNonvacuity.before).writeSlot IdleCDOEpochVariant._paused.slot 1
  have hi : InvD s := invD_pause_repair (FundingNonvacuity.before_Phase4InvD) (by decide +kernel)
  have hok : okB ((IdleCreditVault.collectWithdrawFunds ctx 1).run (s.enterHop s.thisAddress (strategyOf s))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr : IdleCreditVault.collectWithdrawFunds ctx 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := run_success_iff.mp h
  exact ⟨s,t,v,hi,hr,strategy_collectWithdrawFunds_preserves_InvD hi hr⟩

theorem strategy_collectInstantWithdrawFunds_strengthened_nonvacuous : ∃ s t v,
    InvD s ∧ 
    IdleCreditVault.collectInstantWithdrawFunds ctx 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  let s := (FundingNonvacuity.before).writeSlot IdleCDOEpochVariant._paused.slot 1
  have hi : InvD s := invD_pause_repair (FundingNonvacuity.before_Phase4InvD) (by decide +kernel)
  have hok : okB ((IdleCreditVault.collectInstantWithdrawFunds ctx 1).run (s.enterHop s.thisAddress (strategyOf s))) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr : IdleCreditVault.collectInstantWithdrawFunds ctx 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := run_success_iff.mp h
  exact ⟨s,t,v,hi,hr,strategy_collectInstantWithdrawFunds_preserves_InvD hi hr⟩

theorem cdo_claimInstantWithdrawRequest_strengthened_nonvacuous : ∃ s t v,
    InvD s ∧ IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t ∧ InvD t := by
  let s := (ClaimNonvacuity.before true).writeSlot IdleCDOEpochVariant._paused.slot 1
  have hi : InvD s := invD_pause_repair (ClaimNonvacuity.before_Phase4InvD true) (by decide +kernel)
  have hok : okB ((IdleCDOEpochVariant.claimInstantWithdrawRequest ctx).run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t := run_success_iff.mp h
  exact ⟨s,t,v,hi,hr,cdo_claimInstantWithdrawRequest_preserves_InvD hi hr⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
