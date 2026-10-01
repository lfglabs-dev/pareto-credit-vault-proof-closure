import ParetoCreditVault.Audit.Verity.Source.InvariantClosureCollection
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

structure TrancheBudgetFrame (s t : ContractState) : Prop where
  addr : AddrKeep s t
  own : ClaimCore.OwnWorld s t

def trancheBudgetFrm : Frm where
  R := TrancheBudgetFrame
  I := fun _ => True
  refl := fun s => ⟨AddrKeep.refl s,ClaimCore.ownWorld_refl s⟩
  trans := fun h1 h2 => ⟨h1.addr.trans h2.addr,ClaimCore.ownWorld_trans h1.own h2.own⟩

set_option hygiene false in
macro "trancheBudgetFrame_side" : tactic => `(tactic|
  (all_goals (intros; refine ⟨⟨⟨rfl,rfl,?_⟩,⟨?_,?_⟩⟩,trivial⟩)
   all_goals first
     | (intros; simp [ContractState.writeSlot,ContractState.writeMap,ContractState.writeMap2,withEvent]; done)
     | (intro k hk; cases k <;> simp [Steps.IsAddrKey] at hk <;>
         simp [ContractState.writeSlot,ContractState.writeMap,ContractState.writeMap2,withEvent])) )

theorem tranche_transfer_budgetFrame (dst : Address) (amount : Uint256) :
    Hoare trancheBudgetFrm (Tokens.IdleCDOTranche.transfer dst amount) := by
  simp only [Tokens.IdleCDOTranche.transfer,Tokens.IdleCDOTranche._transfer,Tokens.IdleCDOTranche._beforeTokenTransfer,Tokens.IdleCDOTranche._afterTokenTransfer]
  repeat' hoare_step
  trancheBudgetFrame_side

theorem tranche_transferFrom_budgetFrame (src dst : Address) (amount : Uint256) :
    Hoare trancheBudgetFrm (Tokens.IdleCDOTranche.transferFrom src dst amount) := by
  simp only [Tokens.IdleCDOTranche.transferFrom,Tokens.IdleCDOTranche._transfer,Tokens.IdleCDOTranche._spendAllowance,Tokens.IdleCDOTranche._approve,Tokens.IdleCDOTranche._beforeTokenTransfer,Tokens.IdleCDOTranche._afterTokenTransfer]
  repeat' hoare_step
  trancheBudgetFrame_side

theorem tranche_approve_budgetFrame (spender : Address) (amount : Uint256) :
    Hoare trancheBudgetFrm (Tokens.IdleCDOTranche.approve spender amount) := by
  simp only [Tokens.IdleCDOTranche.approve,Tokens.IdleCDOTranche._approve]
  repeat' hoare_step
  trancheBudgetFrame_side

theorem tranche_mint_budgetFrame (dst : Address) (amount : Uint256) :
    Hoare trancheBudgetFrm (Tokens.IdleCDOTranche.mint dst amount) := by
  simp only [Tokens.IdleCDOTranche.mint,Tokens.IdleCDOTranche._mint,Tokens.IdleCDOTranche._beforeTokenTransfer,Tokens.IdleCDOTranche._afterTokenTransfer]
  repeat' hoare_step
  trancheBudgetFrame_side

theorem tranche_burn_budgetFrame (dst : Address) (amount : Uint256) :
    Hoare trancheBudgetFrm (Tokens.IdleCDOTranche.burn dst amount) := by
  simp only [Tokens.IdleCDOTranche.burn,Tokens.IdleCDOTranche._burn,Tokens.IdleCDOTranche._beforeTokenTransfer,Tokens.IdleCDOTranche._afterTokenTransfer]
  repeat' hoare_step
  trancheBudgetFrame_side

/-- Global transport of both tranche budgets through an actual generated
tranche operation. The non-target budget is protected even when the target
aliases the strategy or underlying token world. -/
theorem tranche_entry_preserves_TrancheConsistency {α : Type} {s t : ContractState}
    {tr : Address} {body : Contract α} {v : α}
    (hd : DeploymentWiring s) (ht : TrancheConsistency s) (hdist : aaOf s ≠ bbOf s)
    (htr : tr = aaOf s ∨ tr = bbOf s)
    (hframe : Hoare trancheBudgetFrm body)
    (hbudget : ∀ q w r, ActiveTokenConsistency q 0 2 → body q = .success r w →
      ActiveTokenConsistency w 0 2)
    (h : Contract.hopCall tr body s = .success v t) : TrancheConsistency t := by
  have hn : s.thisAddress ≠ tr := by
    rcases htr with rfl | rfl; exact hd.cdo.ne_aa; exact hd.cdo.ne_bb
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hn).mp h
  have hf := (hframe _ v q trivial hq).1
  have hne := natne hn
  have ha : AddrKeep s (s.exitHop q s.thisAddress tr) := by
    have hh := AddrKeep.hop (f := fun _ => q) hne hf.addr
    exact ⟨rfl,rfl,hh.keys⟩
  have haa : aaOf (s.exitHop q s.thisAddress tr) = aaOf s := congrArg wordToAddress (ha.keys (.addr 214) trivial)
  have hbb : bbOf (s.exitHop q s.thisAddress tr) = bbOf s := congrArg wordToAddress (ha.keys (.addr 215) trivial)
  have hc (other : Address) (hcaller : s.thisAddress ≠ other) (hother : other ≠ tr)
      (hp : TokenConsistency s other 0 2) : TokenConsistency (s.exitHop q s.thisAddress tr) other 0 2 := by
    have hs := ClaimCore.exitHop_contractSlot_other s q _ _ hne hf.own other.toNat
      (natne hcaller.symm) (natne hother) 2
    have hm (u : Address) := ClaimCore.exitHop_scoped_other s q _ _ hne hf.own other.toNat
      (natne hcaller.symm) (natne hother) (.map 0 u)
    constructor
    · simpa only [hs,hm] using hp.balances_le_supply
    · exact ((s.exitHop q s.thisAddress tr).storageWords (.contractSlot other.toNat 2)).isLt
  have hb (hp : TokenConsistency s tr 0 2) : TokenConsistency (s.exitHop q s.thisAddress tr) tr 0 2 :=
    tokenConsistency_exitHop hne (hbudget _ _ _ (tokenConsistency_enterHop hp) hq)
  constructor
  · rw [haa]
    rcases htr with rfl | rfl
    · exact hb ht.aa
    · exact hc _ hd.cdo.ne_aa hdist ht.aa
  · rw [hbb]
    rcases htr with rfl | rfl
    · exact hc _ hd.cdo.ne_bb hdist.symm ht.bb
    · exact hb ht.bb

theorem tranche_transfer_preserves_TrancheConsistency {s t : ContractState}
    {dst : Address} {amount : Uint256} {tr : Address} {v : Bool}
    (hd : DeploymentWiring s) (ht : TrancheConsistency s) (hdist : aaOf s ≠ bbOf s)
    (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.transfer dst amount) s = .success v t) :
    TrancheConsistency t :=
  tranche_entry_preserves_TrancheConsistency hd ht hdist htr (tranche_transfer_budgetFrame dst amount)
    (fun _ _ _ hi hs => tranche_transfer_preserves_activeTokenConsistency hi hs) h

theorem tranche_transferFrom_preserves_TrancheConsistency {s t : ContractState}
    {src dst : Address} {amount : Uint256} {tr : Address} {v : Bool}
    (hd : DeploymentWiring s) (ht : TrancheConsistency s) (hdist : aaOf s ≠ bbOf s)
    (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.transferFrom src dst amount) s = .success v t) :
    TrancheConsistency t :=
  tranche_entry_preserves_TrancheConsistency hd ht hdist htr (tranche_transferFrom_budgetFrame src dst amount)
    (fun _ _ _ hi hs => tranche_transferFrom_preserves_activeTokenConsistency hi hs) h

theorem tranche_approve_preserves_TrancheConsistency {s t : ContractState}
    {spender : Address} {amount : Uint256} {tr : Address} {v : Bool}
    (hd : DeploymentWiring s) (ht : TrancheConsistency s) (hdist : aaOf s ≠ bbOf s)
    (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.approve spender amount) s = .success v t) :
    TrancheConsistency t :=
  tranche_entry_preserves_TrancheConsistency hd ht hdist htr (tranche_approve_budgetFrame spender amount)
    (fun _ _ _ hi hs => tranche_approve_preserves_activeTokenConsistency hi hs) h

theorem tranche_mint_preserves_TrancheConsistency {s t : ContractState}
    {dst : Address} {amount : Uint256} {tr : Address} {v : Unit}
    (hd : DeploymentWiring s) (ht : TrancheConsistency s) (hdist : aaOf s ≠ bbOf s)
    (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t) :
    TrancheConsistency t :=
  tranche_entry_preserves_TrancheConsistency hd ht hdist htr (tranche_mint_budgetFrame dst amount)
    (fun _ _ _ hi hs => tranche_mint_preserves_activeTokenConsistency hi hs) h

theorem tranche_burn_preserves_TrancheConsistency {s t : ContractState}
    {dst : Address} {amount : Uint256} {tr : Address} {v : Unit}
    (hd : DeploymentWiring s) (ht : TrancheConsistency s) (hdist : aaOf s ≠ bbOf s)
    (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t) :
    TrancheConsistency t :=
  tranche_entry_preserves_TrancheConsistency hd ht hdist htr (tranche_burn_budgetFrame dst amount)
    (fun _ _ _ hi hs => tranche_burn_preserves_activeTokenConsistency hi hs) h

end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheGlobalWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Deployment Initialization.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def emptyBefore := Deployment.Witness.after
def mintEntry := Contract.hopCall aa (Tokens.IdleCDOTranche.mint cdo 2000)
def minted := Deployment.resultState mintEntry emptyBefore

theorem mint_success : mintEntry emptyBefore = .success () minted := by
  have hok : Steps.Witness.okB (mintEntry.run emptyBefore) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  have ht : minted = t := by simp [minted,Deployment.resultState,hr]
  cases v
  simpa only [ht] using hr

attribute [local irreducible] minted

theorem minted_deployState : DeployState minted :=
  tranche_mint_hop_preserves_DeployState Deployment.Witness.after_InvD.1 (by decide +kernel) mint_success

theorem minted_TrancheConsistency : TrancheConsistency minted :=
  tranche_mint_preserves_TrancheConsistency Deployment.Witness.after_InvD.1.deployment
    Deployment.Witness.after_trancheConsistency Deployment.Witness.after_InvD.2.tranches_distinct
    (Or.inl (by decide +kernel)) mint_success

theorem minted_distinct : aaOf minted ≠ bbOf minted := by
  have ha := tranche_mint_hop_addrKeep (by decide +kernel : emptyBefore.thisAddress ≠ aa) mint_success
  exact distinct_tranches_of_addrKeep Deployment.Witness.after_InvD ha

theorem minted_aa : aaOf minted = aa := by decide +kernel

theorem mint_nonvacuous : ∃ s t, DeploymentWiring s ∧ TrancheConsistency s ∧
    aaOf s ≠ bbOf s ∧ aa = aaOf s ∧
    Contract.hopCall aa (Tokens.IdleCDOTranche.mint cdo 2000) s = .success () t ∧
    TrancheConsistency t ∧ t.storageWords (.scoped aa.toNat (.map 0 1)) = 1000 ∧
    t.storageWords (.scoped aa.toNat (.map 0 cdo)) = 1000 :=
  ⟨emptyBefore,minted,Deployment.Witness.after_InvD.1.deployment,
    Deployment.Witness.after_trancheConsistency,Deployment.Witness.after_InvD.2.tranches_distinct,
    by decide +kernel,mint_success,minted_TrancheConsistency,by decide +kernel,by decide +kernel⟩

def transferEntry := Contract.hopCall aa (Tokens.IdleCDOTranche.transfer owner 1)

theorem transfer_nonvacuous : ∃ s t v, DeploymentWiring s ∧ TrancheConsistency s ∧
    aaOf s ≠ bbOf s ∧ aa = aaOf s ∧
    Contract.hopCall aa (Tokens.IdleCDOTranche.transfer owner 1) s = .success v t ∧
    TrancheConsistency t := by
  have hok : Steps.Witness.okB (transferEntry.run minted) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨minted,t,v,minted_deployState.deployment,minted_TrancheConsistency,minted_distinct,
    minted_aa.symm,hr,tranche_transfer_preserves_TrancheConsistency minted_deployState.deployment
      minted_TrancheConsistency minted_distinct (Or.inl minted_aa.symm) hr⟩

def approveEntry := Contract.hopCall aa (Tokens.IdleCDOTranche.approve cdo 1)

theorem approve_nonvacuous : ∃ s t v, DeploymentWiring s ∧ TrancheConsistency s ∧
    aaOf s ≠ bbOf s ∧ aa = aaOf s ∧
    Contract.hopCall aa (Tokens.IdleCDOTranche.approve cdo 1) s = .success v t ∧
    TrancheConsistency t := by
  have hok : Steps.Witness.okB (approveEntry.run minted) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨minted,t,v,minted_deployState.deployment,minted_TrancheConsistency,minted_distinct,
    minted_aa.symm,hr,tranche_approve_preserves_TrancheConsistency minted_deployState.deployment
      minted_TrancheConsistency minted_distinct (Or.inl minted_aa.symm) hr⟩

def burnEntry := Contract.hopCall aa (Tokens.IdleCDOTranche.burn cdo 1)

theorem burn_nonvacuous : ∃ s t v, DeploymentWiring s ∧ TrancheConsistency s ∧
    aaOf s ≠ bbOf s ∧ aa = aaOf s ∧
    Contract.hopCall aa (Tokens.IdleCDOTranche.burn cdo 1) s = .success v t ∧
    TrancheConsistency t := by
  have hok : Steps.Witness.okB (burnEntry.run minted) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨minted,t,v,minted_deployState.deployment,minted_TrancheConsistency,minted_distinct,
    minted_aa.symm,hr,tranche_burn_preserves_TrancheConsistency minted_deployState.deployment
      minted_TrancheConsistency minted_distinct (Or.inl minted_aa.symm) hr⟩

def approved : ContractState := match approveEntry minted with
  | .success _ t => t | .revert _ _ => minted

theorem approve_success : ∃ v, approveEntry minted = .success v approved := by
  have hok : Steps.Witness.okB (approveEntry.run minted) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  have ht : approved = t := by simp [approved,hr]
  exact ⟨v,by simpa only [ht] using hr⟩

attribute [local irreducible] approved

theorem approved_wiring : DeploymentWiring approved := by
  obtain ⟨v,h⟩ := approve_success
  obtain ⟨q,hq,he⟩ := (hopCall_success (by decide +kernel : minted.thisAddress ≠ aa)).mp h
  rw [he]
  have hf := (tranche_approve_budgetFrame cdo 1 _ v q trivial hq).1
  have ha : Steps.AddrKeep minted (minted.exitHop q minted.thisAddress aa) := by
    have hh := Steps.AddrKeep.hop (f := fun _ => q) (Steps.natne (by decide +kernel : minted.thisAddress ≠ aa)) hf.addr
    exact ⟨rfl,rfl,hh.keys⟩
  exact deployment_of_keep minted_deployState.deployment ha
    (ClaimCore.exitHop_slot minted q _ _ (Steps.natne (by decide +kernel : minted.thisAddress ≠ aa)) hf.own _)

theorem approved_TrancheConsistency : TrancheConsistency approved := by
  obtain ⟨v,h⟩ := approve_success
  exact tranche_approve_preserves_TrancheConsistency minted_deployState.deployment
    minted_TrancheConsistency minted_distinct (Or.inl minted_aa.symm) h

theorem transferFrom_nonvacuous : ∃ s t v, DeploymentWiring s ∧ TrancheConsistency s ∧
    aaOf s ≠ bbOf s ∧ aa = aaOf s ∧
    Contract.hopCall aa (Tokens.IdleCDOTranche.transferFrom cdo owner 1) s = .success v t ∧
    TrancheConsistency t := by
  have hdist : aaOf approved ≠ bbOf approved := by decide +kernel
  have haa : aa = aaOf approved := by decide +kernel
  have hok : Steps.Witness.okB ((Contract.hopCall aa (Tokens.IdleCDOTranche.transferFrom cdo owner 1)).run approved) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨approved,t,v,approved_wiring,approved_TrancheConsistency,hdist,haa,hr,
    tranche_transferFrom_preserves_TrancheConsistency approved_wiring approved_TrancheConsistency hdist (Or.inl haa) hr⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheGlobalWitness

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheGlobalWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Deployment Initialization.Witness

theorem budgetFrame_nonvacuous : ∃ s q t,
    DeploymentWiring s ∧ TrancheConsistency s ∧ aaOf s ≠ bbOf s ∧ aa = aaOf s ∧
    Hoare trancheBudgetFrm (Tokens.IdleCDOTranche.mint cdo 2000) ∧
    (∀ w z r, ActiveTokenConsistency w 0 2 → Tokens.IdleCDOTranche.mint cdo 2000 w = .success r z →
      ActiveTokenConsistency z 0 2) ∧
    Tokens.IdleCDOTranche.mint cdo 2000 (s.enterHop s.thisAddress aa) = .success () q ∧
    TrancheBudgetFrame (s.enterHop s.thisAddress aa) q ∧
    Contract.hopCall aa (Tokens.IdleCDOTranche.mint cdo 2000) s = .success () t ∧
    TrancheConsistency t := by
  obtain ⟨q,hq,he⟩ := (hopCall_success (by decide +kernel : emptyBefore.thisAddress ≠ aa)).mp mint_success
  exact ⟨emptyBefore,q,minted,Deployment.Witness.after_InvD.1.deployment,
    Deployment.Witness.after_trancheConsistency,Deployment.Witness.after_InvD.2.tranches_distinct,
    by decide +kernel,tranche_mint_budgetFrame cdo 2000,
    (fun _ _ _ hi h => tranche_mint_preserves_activeTokenConsistency hi h),hq,
    (tranche_mint_budgetFrame cdo 2000 _ () q trivial hq).1,mint_success,minted_TrancheConsistency⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheGlobalWitness
