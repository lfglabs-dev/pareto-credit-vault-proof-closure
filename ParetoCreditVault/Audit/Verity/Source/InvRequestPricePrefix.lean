import ParetoCreditVault.Audit.Verity.Source.InvRequestPricePair
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem request_checkpointPair_withJ {s : ContractState} e c r (hi : CheckpointPair s) :
    CheckpointPair (withJ s e c r) := by
  simpa only [CheckpointPair,aaOf,bbOf,withJ_readAddrSlot,withJ_readSlot,supplyAt,
    withJ_thisAddress,withJ_storageWords] using hi

theorem request_checkpointPair_of_withJ {s : ContractState} e c r
    (hi : CheckpointPair (withJ s e c r)) : CheckpointPair s := by
  simpa only [CheckpointPair,aaOf,bbOf,withJ_readAddrSlot,withJ_readSlot,supplyAt,
    withJ_thisAddress,withJ_storageWords] using hi

/-- Donated underlying transfers leave the saved prices, NAVs and both tranche
supplies intact, so the request skim prefix preserves both raw checkpoints. -/
theorem request_skimState_preserves_checkpointPair {s : ContractState}
    (hw : DeploymentWiring s) (hi : CheckpointPair s) :
    CheckpointPair (skimState s (tokenOf s)) := by
  have hk : AddrKeep s (skimState s (tokenOf s)) := keep_underlyingsTo s _ _ (natne hw.cdo.ne_tok)
  have ha : aaOf (skimState s (tokenOf s)) = aaOf s :=
    congrArg wordToAddress (hk.keys (.addr aaTrancheSlot) trivial)
  have hb : bbOf (skimState s (tokenOf s)) = bbOf s :=
    congrArg wordToAddress (hk.keys (.addr bbTrancheSlot) trivial)
  have hp (n : Nat) : (skimState s (tokenOf s)).readSlot n = s.readSlot n := by
    unfold skimState
    exact underlyingsTo_frame s _ _ (.slot n) (by simp [OwnAlias]) (by simp [WfKey]) (by simp)
  have hs (tr : Address) (hne : s.thisAddress ≠ tr) :
      supplyAt (skimState s (tokenOf s)) tr = supplyAt s tr := by
    simp only [supplyAt,hk.this_eq,if_neg hne]
    unfold skimState
    exact underlyingsTo_frame s _ _ (.contractSlot tr.toNat 2)
      (by simp [OwnAlias,natne hne.symm]) (by simp [WfKey]) (by simp)
  unfold CheckpointPair
  rw [ha,hb,hp,hp,hp,hp,hs (aaOf s) hw.cdo.ne_aa,hs (bbOf s) hw.cdo.ne_bb]
  exact hi

/-- The actual generated skim call preserves the pair, including its journal. -/
theorem request_skim_preserves_checkpointPair {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hw : DeploymentWiring s) (hi : CheckpointPair s)
    (h : IdleCDOEpochVariant._skimDonatedAssets ctx s = .success v t) : CheckpointPair t := by
  have hj := skim_success href hw.cdo h
  obtain ⟨e,c,r,rfl⟩ := hj.exists'
  exact request_checkpointPair_withJ e c r (request_skimState_preserves_checkpointPair hw hi)

/-- The actual skim and accounting calls at the start of a public request
preserve both checkpoints from the unchanged full incoming candidate. -/
theorem request_accountingPrefix_preserves_checkpointPair {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Bool}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s)
    (h : (do
      IdleCDOEpochVariant._skimDonatedAssets ctx
      IdleCDOEpochVariant._updateAccounting ctx : Contract Bool) s = .success v t) :
    CheckpointPair t := by
  have hw := hi.1.1.1.1.deployment
  have hp := checkpointPair_of_InvD hi.1.1.1
  peel _sk u hskim
  have hj := skim_success href hw.cdo hskim
  have hk : AddrKeep s u := (keep_underlyingsTo s _ _ (natne hw.cdo.ne_tok)).of_jrnl hj
  have hprog : u.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot =
      s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot := by
    rw [readSlot_eq_sw,hj.sw,← readSlot_eq_sw]
    unfold skimState
    exact underlyingsTo_frame s _ _ _ (by simp [OwnAlias]) (by simp [WfKey]) (by simp)
  have hwU := deployment_of_keep hw hk hprog
  have hadr (n : Nat) : u.readAddrSlot n = s.readAddrSlot n := congrArg wordToAddress (hk.keys (.addr n) trivial)
  have hrefU : RefinesPareto ctx u.thisAddress (strategyOf u) (tokenOf u) := by
    simpa only [strategyOf,tokenOf,hadr] using href_of_keep href hk
  have htU : aaOf u ≠ bbOf u := by
    simpa only [aaOf,bbOf,hadr] using hi.1.1.1.2.tranches_distinct
  exact epoch_accounting_preserves_checkpoints hrefU hwU.cdo htU
    (request_skim_preserves_checkpointPair href hw hp hskim) h

namespace InvRequestPricePrefixWitness
open Steps.Witness

/-- Full-domain, nonzero public-request support for the skim frame. -/
theorem skim_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    DeploymentWiring s ∧ CheckpointPair s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    CheckpointPair (skimState s (tokenOf s)) := by
  obtain ⟨s,t,v,hi,href,hk,hself,hn,h,_,_,_⟩ := InvRequestWitness.request_phaseLoss_nonvacuous
  have hw := hi.1.1.1.1.deployment
  have hp := checkpointPair_of_InvD hi.1.1.1
  exact ⟨s,t,v,hi,href,hw,hp,hn,h,request_skimState_preserves_checkpointPair hw hp⟩
theorem journal_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ CheckpointPair s ∧ (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    CheckpointPair (withJ s [] [] []) := by
  obtain ⟨s,t,v,hi,href,hw,hp,hn,h,hpost⟩ := skim_nonvacuous
  exact ⟨s,t,v,hi,hp,hn,h,request_checkpointPair_withJ [] [] [] hp⟩

theorem actual_skim_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    DeploymentWiring s ∧ CheckpointPair s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    (∃ q w, IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success q w) ∧
    IdleCDOEpochVariant._skimDonatedAssets ctx s = .success v t ∧ CheckpointPair t := by
  let s := InvRequestWitness.before
  have hi := InvRequestWitness.before_ClosureInvD
  have hc : s.thisAddress = cdo := by decide +kernel
  have hs : strategyOf s = strat := by decide +kernel
  have ht : tokenOf s = tok := by decide +kernel
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  have hp := checkpointPair_of_InvD hi.1.1.1
  have hw := hi.1.1.1.1.deployment
  have hok : okB ((IdleCDOEpochVariant._skimDonatedAssets ctx).run s) = true := by decide +kernel
  obtain ⟨v,t,hv⟩ := ok_of_okB hok
  have h := run_success_iff.mp hv
  have hreq : okB ((IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa).run s) = true := by
    decide +kernel
  obtain ⟨q,w,hq⟩ := ok_of_okB hreq
  exact ⟨s,t,v,hi,href,hw,hp,by decide +kernel,⟨q,w,run_success_iff.mp hq⟩,h,
    request_skim_preserves_checkpointPair href hw hp h⟩
theorem accounting_prefix_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    (∃ q w, IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success q w) ∧
    (do
      IdleCDOEpochVariant._skimDonatedAssets ctx
      IdleCDOEpochVariant._updateAccounting ctx : Contract Bool) s = .success v t ∧
    CheckpointPair t := by
  let s := InvRequestWitness.before
  have hi := InvRequestWitness.before_ClosureInvD
  have hc : s.thisAddress = cdo := by decide +kernel
  have hs : strategyOf s = strat := by decide +kernel
  have ht : tokenOf s = tok := by decide +kernel
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  have hok : okB ((do
      IdleCDOEpochVariant._skimDonatedAssets ctx
      IdleCDOEpochVariant._updateAccounting ctx : Contract Bool).run s) = true := by decide +kernel
  obtain ⟨v,t,hv⟩ := ok_of_okB hok
  have h := run_success_iff.mp hv
  have hreq : okB ((IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa).run s) = true := by
    decide +kernel
  obtain ⟨q,w,hq⟩ := ok_of_okB hreq
  exact ⟨s,t,v,hi,href,by decide +kernel,⟨q,w,run_success_iff.mp hq⟩,h,
    request_accountingPrefix_preserves_checkpointPair href hi h⟩
end InvRequestPricePrefixWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
