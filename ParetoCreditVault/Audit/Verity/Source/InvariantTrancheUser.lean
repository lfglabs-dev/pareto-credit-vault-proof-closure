import ParetoCreditVault.Audit.Verity.Source.InvariantTrancheGlobal
import ParetoCreditVault.Audit.Verity.Source.InvariantClosureControlFrame
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- User tranche transfers can change tranche balances and allowances, while
all CDO scalars, contract supplies and strategy/underlying worlds stay fixed. -/
structure TrancheUserFrame (s t : ContractState) : Prop where
  addr : AddrKeep s t
  scalar : ∀ n, t.readSlot n = s.readSlot n
  slots : ∀ c n, c ≠ s.thisAddress.toNat → t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)
  strategyMaps : ∀ k, t.storageWords (.scoped (strategyOf s).toNat k) =
    s.storageWords (.scoped (strategyOf s).toNat k)
  tokenMaps : ∀ k, t.storageWords (.scoped (tokenOf s).toNat k) =
    s.storageWords (.scoped (tokenOf s).toNat k)

theorem deployState_of_trancheUserFrame {s t : ContractState} (hi : DeployState s)
    (hf : TrancheUserFrame s t) : DeployState t := by
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hf.addr.keys (.addr 212) trivial)
  have ht : tokenOf t = tokenOf s := congrArg wordToAddress (hf.addr.keys (.addr 207) trivial)
  have htokSlots := hf.slots (tokenOf s).toNat
  have hstrSlots := hf.slots (strategyOf s).toNat
  have hnTok := natne hi.deployment.cdo.ne_tok.symm
  have hnStr := natne hi.deployment.cdo.ne_strat.symm
  refine ⟨deployment_of_keep hi.deployment hf.addr (hf.scalar _),?_,?_,?_,?_⟩
  · rw [ht]
    constructor
    · simpa only [hf.tokenMaps,fun n => htokSlots n hnTok] using hi.underlying.balances_le_supply
    · exact (t.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
  · rw [hs]
    constructor
    · simpa only [hf.strategyMaps,fun n => hstrSlots n hnStr] using hi.strategy.balances_le_supply
    · exact (t.storageWords (.contractSlot (strategyOf s).toNat 103)).isLt
  · unfold RecoveryInitialized; rw [hs,hf.slots _ _ hnStr]; exact hi.initialized
  · constructor
    · rw [ht,hs,hf.addr.this_eq,hf.tokenMaps]; exact hi.allowances.underlying_to_strategy
    · rw [hs,hf.addr.this_eq,hf.strategyMaps]; exact hi.allowances.shares_to_strategy
    · rw [ht,hs,hf.addr.this_eq,hf.tokenMaps]; exact hi.allowances.no_reverse_underlying

theorem phase4InvD_of_trancheUserFrame {s t : ContractState} (hi : Phase4InvD s)
    (hf : TrancheUserFrame s t) : Phase4InvD t := by
  have hd := deployState_of_trancheUserFrame hi.1 hf
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hf.addr.keys (.addr 214) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hf.addr.keys (.addr 215) trivial)
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hf.addr.keys (.addr 212) trivial)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress (hf.addr.keys (.addr 207) trivial)
  have hc : t.thisAddress = s.thisAddress := hf.addr.this_eq
  have hw (n : Nat) := hf.slots (strategyOf s).toNat n (natne hi.1.deployment.cdo.ne_strat.symm)
  have htw (n : Nat) := hf.slots (tokenOf s).toNat n (natne hi.1.deployment.cdo.ne_tok.symm)
  have htm := hf.tokenMaps
  have hm := hf.strategyMaps
  have hslot := hf.scalar
  have hsup (tr : Address) : Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hc]
    split
    · exact hslot _
    · exact hf.slots _ _ (natne (Ne.symm (by assumption : s.thisAddress ≠ tr)))
  refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold EmptyOrCheckpoint Checkpoint; rw [haa,hsup,hslot _,hslot _]; exact hi.2.aa
  · unfold EmptyOrCheckpoint Checkpoint; rw [hbb,hsup,hslot _,hslot _]; exact hi.2.bb
  · unfold FeeBound; rw [hslot _]; exact hi.2.fee
  · change PhaseAPR0Accounting t
    have hf := hi.2.apr0
    unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal at hf ⊢
    simp_rw [hst,hm,hw,hslot IdleCDOEpochVariant.defaulted.slot]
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
    simp_rw [hst,htok,htm,hw]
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
    simp_rw [hst,hm,hw,hslot IdleCDOEpochVariant.epochEndDate.slot,hslot IdleCDOEpochVariant.defaulted.slot]
    exact hf


theorem invD_of_trancheUserFrame {s t : ContractState} (hi : InvD s)
    (hf : TrancheUserFrame s t) : InvD t := by
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hf.addr.keys (.addr 214) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hf.addr.keys (.addr 215) trivial)
  have hr : RunningPaused t := by
    unfold RunningPaused at *
    simpa only [RunningPaused,hf.scalar] using hi.2.running_paused
  exact InvD.ofPhase4 (phase4InvD_of_trancheUserFrame hi.phase4 hf) hr
    (by simpa only [haa,hbb] using hi.2.tranches_distinct)

theorem closureInvD_of_trancheUserFrame {s t : ContractState} (hi : ClosureInvD s)
    (hf : TrancheUserFrame s t) (ht : TrancheConsistency t) : ClosureInvD t := by
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hf.addr.keys (.addr 214) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hf.addr.keys (.addr 215) trivial)
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hf.addr.keys (.addr 212) trivial)
  have hr : RunningPaused t := by
    unfold RunningPaused at *
    simpa only [RunningPaused,hf.scalar] using hi.1.1.1.2.running_paused
  have ho := InvD.ofPhase4 (phase4InvD_of_trancheUserFrame hi.1.1.1.phase4 hf) hr
    (by simpa only [haa,hbb] using hi.1.1.1.2.tranches_distinct)
  have hw (n : Nat) := hf.slots (strategyOf s).toNat n (natne hi.1.1.1.1.deployment.cdo.ne_strat.symm)
  have hp : DefaultPhaseFrame s t :=
    ⟨by simp only [recoveryFinalized,hst,hw],by rw [hst]; exact hw _,
      by rw [hst]; exact hw _,hf.scalar _,hf.scalar _,hf.scalar _⟩
  refine ⟨⟨⟨ho,ht⟩,hi.1.2.transport hp⟩,?_⟩
  apply lossPriceEpochs_transport hi.2
  · intro e; rw [hst]; exact hf.strategyMaps _
  · rw [hst,hw]

/-- A generated tranche user body writes only active balances and allowances. -/
def TrancheUserProtected (k : StorageKey) : Prop :=
  (∀ u, k ≠ .map 0 u) ∧ (∀ u v, k ≠ .map2 1 u v)

structure TrancheUserLocalFrame (s t : ContractState) : Prop where
  addr : AddrKeep s t
  keys : ∀ k, TrancheUserProtected k → t.storageWords k = s.storageWords k

def trancheUserLocalFrm : Frm where
  R := TrancheUserLocalFrame
  I := fun _ => True
  refl := fun s => ⟨AddrKeep.refl s,fun _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h1.addr.trans h2.addr,fun k hk => (h2.keys k hk).trans (h1.keys k hk)⟩

set_option hygiene false in
macro "trancheUserLocal_side" : tactic => `(tactic|
  (all_goals (intros; refine ⟨⟨⟨rfl,rfl,?_⟩,?_⟩,trivial⟩)
   all_goals first
     | (intro k hk; cases k <;> simp [Steps.IsAddrKey] at hk <;>
         simp [ContractState.writeMap,ContractState.writeMap2,withEvent]; done)
     | (intro k hk; simp only [TrancheUserProtected] at hk;
         simp [ContractState.writeMap,ContractState.writeMap2,withEvent,Tokens.IdleCDOTranche._balances,Tokens.IdleCDOTranche._allowances,hk.1,hk.2]; done)))

theorem tranche_approve_userLocalFrame (spender : Address) (amount : Uint256) :
    Hoare trancheUserLocalFrm (Tokens.IdleCDOTranche.approve spender amount) := by
  simp only [Tokens.IdleCDOTranche.approve,Tokens.IdleCDOTranche._approve]
  repeat' hoare_step
  trancheUserLocal_side

theorem tranche_transfer_userLocalFrame (dst : Address) (amount : Uint256) :
    Hoare trancheUserLocalFrm (Tokens.IdleCDOTranche.transfer dst amount) := by
  simp only [Tokens.IdleCDOTranche.transfer,Tokens.IdleCDOTranche._transfer,
    Tokens.IdleCDOTranche._beforeTokenTransfer,Tokens.IdleCDOTranche._afterTokenTransfer]
  repeat' hoare_step
  trancheUserLocal_side

theorem tranche_transferFrom_userLocalFrame (src dst : Address) (amount : Uint256) :
    Hoare trancheUserLocalFrm (Tokens.IdleCDOTranche.transferFrom src dst amount) := by
  simp only [Tokens.IdleCDOTranche.transferFrom,Tokens.IdleCDOTranche._transfer,
    Tokens.IdleCDOTranche._spendAllowance,Tokens.IdleCDOTranche._approve,
    Tokens.IdleCDOTranche._beforeTokenTransfer,Tokens.IdleCDOTranche._afterTokenTransfer]
  repeat' hoare_step
  trancheUserLocal_side

/-- Inspect the tranche world with the actual external caller. The CDO world
is parked under its own address; only msg.sender is the public-entry caller. -/
def trancheEntryState (s : ContractState) (tr caller : Address) : ContractState :=
  { s.enterHop s.thisAddress tr with sender := caller }

/-- The storage frame follows from the generated body, with any caller. -/
theorem tranche_user_exit_frame {s q : ContractState} {tr caller : Address}
    (hd : DeploymentWiring s) (htr : tr = aaOf s ∨ tr = bbOf s)
    (hf : TrancheUserLocalFrame (trancheEntryState s tr caller) q) :
    TrancheUserFrame s (s.exitHop q s.thisAddress tr) := by
  have hn : s.thisAddress ≠ tr := by
    rcases htr with rfl | rfl; exact hd.cdo.ne_aa; exact hd.cdo.ne_bb
  have hne := natne hn
  have hw : ClaimCore.OwnWorld (s.enterHop s.thisAddress tr) q := by
    constructor
    · intro c n; simpa only [trancheEntryState] using hf.keys (.contractSlot c n) (by simp [TrancheUserProtected])
    · intro c k; simpa only [trancheEntryState] using hf.keys (.scoped c k) (by simp [TrancheUserProtected])
  have hk (k : StorageKey) (hp : ClaimCore.NotBalOrAllow k) :
      q.storageWords k = (s.enterHop s.thisAddress tr).storageWords k := by
    apply hf.keys k
    exact hp
  have hh := ClaimCore.tokenHop_of hne hw hk
  have ha : AddrKeep s (s.exitHop q s.thisAddress tr) := by
    have hlocal : AddrKeep (s.enterHop s.thisAddress tr) {q with sender := s.thisAddress} :=
      ⟨hf.addr.this_eq,rfl,hf.addr.keys⟩
    have hhop := AddrKeep.hop (f := fun _ => {q with sender := s.thisAddress}) hne hlocal
    exact ⟨rfl,rfl,hhop.keys⟩
  have hs (c n : Nat) (hc : c ≠ s.thisAddress.toNat) :
      (s.exitHop q s.thisAddress tr).storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
    by_cases ht : c = tr.toNat
    · subst c; exact hh.htc n
    · exact hh.hoc c n hc ht
  have hnt : tokenOf s ≠ tr := by
    rcases htr with rfl | rfl
    · exact hd.tranche_fresh.1.symm
    · exact hd.tranche_fresh.2.2.1.symm
  have hns : strategyOf s ≠ tr := by
    rcases htr with rfl | rfl
    · exact hd.tranche_fresh.2.1.symm
    · exact hd.tranche_fresh.2.2.2.symm
  exact ⟨ha,hh.hslot,hs,
    fun k => hh.hok _ k (natne hd.cdo.ne_strat.symm) (natne hns),
    fun k => hh.hok _ k (natne hd.cdo.ne_tok.symm) (natne hnt)⟩

/-- Both tranche budgets are transported with the generated active-token law. -/
theorem tranche_user_exit_consistency {s q : ContractState} {tr caller : Address}
    (hd : DeploymentWiring s) (ht : TrancheConsistency s) (hdist : aaOf s ≠ bbOf s)
    (htr : tr = aaOf s ∨ tr = bbOf s)
    (hf : TrancheUserLocalFrame (trancheEntryState s tr caller) q)
    (hactive : ActiveTokenConsistency q 0 2) :
    TrancheConsistency (s.exitHop q s.thisAddress tr) := by
  have hn : s.thisAddress ≠ tr := by
    rcases htr with rfl | rfl; exact hd.cdo.ne_aa; exact hd.cdo.ne_bb
  have hne := natne hn
  have hw : ClaimCore.OwnWorld (s.enterHop s.thisAddress tr) q := by
    constructor
    · intro c n; simpa only [trancheEntryState] using hf.keys (.contractSlot c n) (by simp [TrancheUserProtected])
    · intro c k; simpa only [trancheEntryState] using hf.keys (.scoped c k) (by simp [TrancheUserProtected])
  have ha := (tranche_user_exit_frame hd htr hf).addr
  have haa : aaOf (s.exitHop q s.thisAddress tr) = aaOf s := congrArg wordToAddress (ha.keys (.addr 214) trivial)
  have hbb : bbOf (s.exitHop q s.thisAddress tr) = bbOf s := congrArg wordToAddress (ha.keys (.addr 215) trivial)
  have hc (other : Address) (hcaller : s.thisAddress ≠ other) (hother : other ≠ tr)
      (hp : TokenConsistency s other 0 2) : TokenConsistency (s.exitHop q s.thisAddress tr) other 0 2 := by
    have hs := ClaimCore.exitHop_contractSlot_other s q _ _ hne hw other.toNat
      (natne hcaller.symm) (natne hother) 2
    have hm (u : Address) := ClaimCore.exitHop_scoped_other s q _ _ hne hw other.toNat
      (natne hcaller.symm) (natne hother) (.map 0 u)
    constructor
    · simpa only [hs,hm] using hp.balances_le_supply
    · exact ((s.exitHop q s.thisAddress tr).storageWords (.contractSlot other.toNat 2)).isLt
  have hb := tokenConsistency_exitHop (s := s) hne hactive
  constructor
  · rw [haa]
    rcases htr with rfl | rfl
    · exact hb
    · exact hc _ hd.cdo.ne_aa hdist ht.aa
  · rw [hbb]
    rcases htr with rfl | rfl
    · exact hc _ hd.cdo.ne_bb hdist.symm ht.bb
    · exact hb

/-- Full transaction-boundary closure for actual generated user tranche bodies.
The frame and active-budget premises are proved for each public body below. -/
theorem tranche_user_preserves_ClosureInvD {α : Type} {s q : ContractState}
    {tr caller : Address} {body : Contract α} {v : α}
    (hi : ClosureInvD s) (htr : tr = aaOf s ∨ tr = bbOf s)
    (hframe : Hoare trancheUserLocalFrm body)
    (hbudget : ∀ w z r, ActiveTokenConsistency w 0 2 → body w = .success r z → ActiveTokenConsistency z 0 2)
    (h : body (trancheEntryState s tr caller) = .success v q) :
    ClosureInvD (s.exitHop q s.thisAddress tr) := by
  have hd := hi.1.1.1.1.deployment
  have hf := (hframe _ v q trivial h).1
  have hp : ActiveTokenConsistency (trancheEntryState s tr caller) 0 2 := by
    have ht : TokenConsistency s tr 0 2 := by
      rcases htr with rfl | rfl; exact hi.1.1.2.aa; exact hi.1.1.2.bb
    have hp := tokenConsistency_enterHop (caller := s.thisAddress) ht
    exact ⟨hp.balances_le_supply,hp.supply_lt_word⟩
  exact closureInvD_of_trancheUserFrame hi (tranche_user_exit_frame hd htr hf)
    (tranche_user_exit_consistency hd hi.1.1.2 hi.1.1.1.2.tranches_distinct htr hf (hbudget _ _ _ hp h))

/-- Item 1: full TrancheInvD, including deployed allowances, survives approve. -/
theorem tranche_approve_preserves_TrancheInvD {s q : ContractState} {tr caller spender : Address}
    {amount : Uint256} {v : Bool} (hi : TrancheInvD s) (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : Tokens.IdleCDOTranche.approve spender amount (trancheEntryState s tr caller) = .success v q) :
    TrancheInvD (s.exitHop q s.thisAddress tr) := by
  have hd := hi.1.1.deployment
  have hf := (tranche_approve_userLocalFrame spender amount _ v q trivial h).1
  have hp : ActiveTokenConsistency (trancheEntryState s tr caller) 0 2 := by
    have ht : TokenConsistency s tr 0 2 := by
      rcases htr with rfl | rfl; exact hi.2.aa; exact hi.2.bb
    have hp := tokenConsistency_enterHop (caller := s.thisAddress) ht
    exact ⟨hp.balances_le_supply,hp.supply_lt_word⟩
  exact ⟨invD_of_trancheUserFrame hi.1 (tranche_user_exit_frame hd htr hf),
    tranche_user_exit_consistency hd hi.2 hi.1.2.tranches_distinct htr hf
      (tranche_approve_preserves_activeTokenConsistency hp h)⟩

/-- Generated hop-call version, with the CDO as sender. -/
theorem tranche_approve_hop_preserves_TrancheInvD {s t : ContractState} {tr spender : Address}
    {amount : Uint256} {v : Bool} (hi : TrancheInvD s) (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.approve spender amount) s = .success v t) :
    TrancheInvD t := by
  have hn : s.thisAddress ≠ tr := by
    rcases htr with rfl | rfl; exact hi.1.1.deployment.cdo.ne_aa; exact hi.1.1.deployment.cdo.ne_bb
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hn).mp h
  exact tranche_approve_preserves_TrancheInvD hi htr hq

theorem tranche_approve_preserves_ClosureInvD {s q : ContractState} {tr caller spender : Address}
    {amount : Uint256} {v : Bool} (hi : ClosureInvD s) (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : Tokens.IdleCDOTranche.approve spender amount (trancheEntryState s tr caller) = .success v q) :
    ClosureInvD (s.exitHop q s.thisAddress tr) :=
  tranche_user_preserves_ClosureInvD hi htr (tranche_approve_userLocalFrame spender amount)
    (fun _ _ _ hp hs => tranche_approve_preserves_activeTokenConsistency hp hs) h

theorem tranche_transfer_preserves_ClosureInvD {s q : ContractState} {tr caller dst : Address}
    {amount : Uint256} {v : Bool} (hi : ClosureInvD s) (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : Tokens.IdleCDOTranche.transfer dst amount (trancheEntryState s tr caller) = .success v q) :
    ClosureInvD (s.exitHop q s.thisAddress tr) :=
  tranche_user_preserves_ClosureInvD hi htr (tranche_transfer_userLocalFrame dst amount)
    (fun _ _ _ hp hs => tranche_transfer_preserves_activeTokenConsistency hp hs) h

theorem tranche_transferFrom_preserves_ClosureInvD {s q : ContractState} {tr caller src dst : Address}
    {amount : Uint256} {v : Bool} (hi : ClosureInvD s) (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : Tokens.IdleCDOTranche.transferFrom src dst amount (trancheEntryState s tr caller) = .success v q) :
    ClosureInvD (s.exitHop q s.thisAddress tr) :=
  tranche_user_preserves_ClosureInvD hi htr (tranche_transferFrom_userLocalFrame src dst amount)
    (fun _ _ _ hp hs => tranche_transferFrom_preserves_activeTokenConsistency hp hs) h
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheUserWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
abbrev spender : Address := 13
abbrev recipient : Address := 14
abbrev before := DepositNonvacuity.before

def approveEntry := Tokens.IdleCDOTranche.approve spender 1

def approvedActive := match approveEntry (trancheEntryState before aa user) with
  | .success _ t => t | .revert _ _ => trancheEntryState before aa user
def approved := before.exitHop approvedActive before.thisAddress aa

theorem approve_success : approveEntry (trancheEntryState before aa user) = .success true approvedActive := by
  have hok : okB (approveEntry.run (trancheEntryState before aa user)) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  have he : approvedActive = t := by simp [approvedActive,hr]
  have hv : v = true := by
    have hs : (match approveEntry (trancheEntryState before aa user) with | .success r _ => r | .revert _ _ => false) = true := by decide +kernel
    simpa only [hr] using hs
  subst v
  simpa only [he] using hr

attribute [local irreducible] approvedActive

theorem approved_ClosureInvD : ClosureInvD approved :=
  tranche_approve_preserves_ClosureInvD DefaultPhaseWitness.ordinary_ClosureInvD
    (Or.inl (by decide +kernel)) approve_success

theorem approve_nonvacuous : ∃ s q, ClosureInvD s ∧ aa = aaOf s ∧ user ≠ s.thisAddress ∧
    Tokens.IdleCDOTranche.approve spender 1 (trancheEntryState s aa user) = .success true q ∧
    ClosureInvD (s.exitHop q s.thisAddress aa) :=
  ⟨before,approvedActive,DefaultPhaseWitness.ordinary_ClosureInvD,by decide +kernel,
    by decide +kernel,approve_success,approved_ClosureInvD⟩

theorem approve_trancheInvD_nonvacuous : ∃ s q, TrancheInvD s ∧ aa = aaOf s ∧
    Tokens.IdleCDOTranche.approve spender 1 (trancheEntryState s aa user) = .success true q ∧
    TrancheInvD (s.exitHop q s.thisAddress aa) :=
  ⟨before,approvedActive,DefaultPhaseWitness.ordinary_ClosureInvD.1.1,by decide +kernel,
    approve_success,tranche_approve_preserves_TrancheInvD DefaultPhaseWitness.ordinary_ClosureInvD.1.1
      (Or.inl (by decide +kernel)) approve_success⟩

theorem approve_hop_nonvacuous : ∃ s t v, TrancheInvD s ∧ Initialization.Witness.aa = aaOf s ∧
    Contract.hopCall Initialization.Witness.aa (Tokens.IdleCDOTranche.approve spender 1) s = .success v t ∧ TrancheInvD t := by
  let s := Deployment.Witness.after
  have hi : TrancheInvD s := ⟨Deployment.Witness.after_InvD,Deployment.Witness.after_trancheConsistency⟩
  have hok : okB ((Contract.hopCall Initialization.Witness.aa
      (Tokens.IdleCDOTranche.approve spender 1)).run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  -- The deployment witness and the historical Steps witness use different AA addresses.
  have haa : Initialization.Witness.aa = aaOf s := by decide +kernel
  -- Use the deployment AA in the existential result.
  exact ⟨s,t,v,hi,by decide +kernel,hr,
    tranche_approve_hop_preserves_TrancheInvD hi (Or.inl haa) hr⟩

theorem transfer_nonvacuous : ∃ s q v, ClosureInvD s ∧ aa = aaOf s ∧ user ≠ s.thisAddress ∧
    Tokens.IdleCDOTranche.transfer recipient 1 (trancheEntryState s aa user) = .success v q ∧
    ClosureInvD (s.exitHop q s.thisAddress aa) := by
  have hok : okB ((Tokens.IdleCDOTranche.transfer recipient 1).run (trancheEntryState before aa user)) = true := by decide +kernel
  obtain ⟨v,q,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨before,q,v,DefaultPhaseWitness.ordinary_ClosureInvD,by decide +kernel,
    by decide +kernel,hr,tranche_transfer_preserves_ClosureInvD DefaultPhaseWitness.ordinary_ClosureInvD
      (Or.inl (by decide +kernel)) hr⟩

theorem transferFrom_nonvacuous : ∃ s q v, ClosureInvD s ∧ aa = aaOf s ∧ spender ≠ s.thisAddress ∧
    Tokens.IdleCDOTranche.transferFrom user recipient 1 (trancheEntryState s aa spender) = .success v q ∧
    ClosureInvD (s.exitHop q s.thisAddress aa) := by
  have haa : aa = aaOf approved := by decide +kernel
  have hok : okB ((Tokens.IdleCDOTranche.transferFrom user recipient 1).run (trancheEntryState approved aa spender)) = true := by decide +kernel
  obtain ⟨v,q,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨approved,q,v,approved_ClosureInvD,haa,by decide +kernel,hr,
    tranche_transferFrom_preserves_ClosureInvD approved_ClosureInvD (Or.inl haa) hr⟩

/-- One actual external transfer witnesses every frame/transport premise,
including the universally quantified generated-body budget premise. -/
theorem frame_nonvacuous : ∃ s q,
    ClosureInvD s ∧ aa = aaOf s ∧ user ≠ s.thisAddress ∧
    Hoare trancheUserLocalFrm (Tokens.IdleCDOTranche.approve spender 1) ∧
    (∀ w z r, ActiveTokenConsistency w 0 2 → Tokens.IdleCDOTranche.approve spender 1 w = .success r z → ActiveTokenConsistency z 0 2) ∧
    Tokens.IdleCDOTranche.approve spender 1 (trancheEntryState s aa user) = .success true q ∧
    TrancheUserLocalFrame (trancheEntryState s aa user) q ∧ ActiveTokenConsistency q 0 2 ∧
    TrancheUserFrame s (s.exitHop q s.thisAddress aa) ∧
    DeployState (s.exitHop q s.thisAddress aa) ∧ Phase4InvD (s.exitHop q s.thisAddress aa) ∧
    TrancheConsistency (s.exitHop q s.thisAddress aa) ∧ ClosureInvD (s.exitHop q s.thisAddress aa) := by
  have hi := DefaultPhaseWitness.ordinary_ClosureInvD
  have htr : aa = aaOf before ∨ aa = bbOf before := Or.inl (by decide +kernel)
  have hf := (tranche_approve_userLocalFrame spender 1 _ true approvedActive trivial approve_success).1
  have hp : ActiveTokenConsistency (trancheEntryState before aa user) 0 2 := by
    have ha : aaOf before = aa := by decide +kernel
    have htc := hi.1.1.2.aa
    rw [ha] at htc
    have hp := tokenConsistency_enterHop (caller := before.thisAddress) htc
    exact ⟨hp.balances_le_supply,hp.supply_lt_word⟩
  have ht := tranche_approve_preserves_activeTokenConsistency hp approve_success
  have ho := tranche_user_exit_frame hi.1.1.1.1.deployment htr hf
  have hc := tranche_user_exit_consistency hi.1.1.1.1.deployment hi.1.1.2 hi.1.1.1.2.tranches_distinct htr hf ht
  exact ⟨before,approvedActive,hi,by decide +kernel,by decide +kernel,
    tranche_approve_userLocalFrame spender 1,
    fun _ _ _ hp hs => tranche_approve_preserves_activeTokenConsistency hp hs,
    approve_success,hf,ht,ho,deployState_of_trancheUserFrame hi.1.1.1.1 ho,
    phase4InvD_of_trancheUserFrame hi.1.1.1.phase4 ho,hc,approved_ClosureInvD⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheUserWitness
