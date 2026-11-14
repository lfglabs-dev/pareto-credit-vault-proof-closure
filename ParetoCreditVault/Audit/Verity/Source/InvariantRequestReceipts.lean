import ParetoCreditVault.Audit.Verity.Source.InvariantPreLoss

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CdoRequestClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem cdo_requestWithdraw_preserves_cdoNoReceipts {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (hself : CdoDoesNotRequestItself s)
 (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
 CdoNoReceipts t := by
 have hj := (cdo_requestWithdraw_success href hi.1.deployment.cdo hkey h).2.2.2.1
 have hf := cdo_requestWithdraw_frame href hi.1.deployment.cdo hkey h
 have hc := requestWithdrawState_this_sender (tr := tr) hi.1.deployment.cdo amount
 have hthis : t.thisAddress = s.thisAddress := by rw [hj]; exact hc.1
 have hst : strategyOf t = strategyOf s := by
   have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
   exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
 have hn : s.thisAddress ≠ s.sender := Ne.symm hself
 have hnu : s.thisAddress.toNat ≠ s.sender.toNat := Steps.natne hn
 have hns : (strategyOf s).toNat ≠ s.thisAddress.toNat := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have hm (n : Nat) (h209 : n = 209 ∨ n = 210 ∨ n = 227) :
   t.storageWords (.scoped (strategyOf s).toNat (.map n s.thisAddress)) =
   s.storageWords (.scoped (strategyOf s).toNat (.map n s.thisAddress)) := by
   rcases h209 with rfl | rfl | rfl
   all_goals
     exact hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
       (by simp [RequestW,AccW,SkimW,BurnW,StratReqW,hn])
 have hp (n : Nat) (h0 : n = 0 ∨ n = 2) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [s.thisAddress.toNat] n)) =
   s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [s.thisAddress.toNat] n)) := by
   rcases h0 with rfl | rfl
   all_goals
     exact hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
       (by simp [RequestW,AccW,SkimW,BurnW,StratReqW,hnu])
 unfold CdoNoReceipts receiptShareBasis
 rw [hthis,hst,hm 209 (by simp),hm 210 (by simp),hm 227 (by simp),hp 0 (by simp),hp 2 (by simp)]
 exact hi.2.cdo_no_receipts

theorem cdo_requestWithdraw_preserves_foreign_stampRange {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr u : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s) (hu : u ≠ s.sender)
 (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 1))).val ≤
   (t.storageWords (.contractSlot (strategyOf t).toNat 216)).val ∧
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 0)) = 0 →
   t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 1)) = 0) := by
 have hf := cdo_requestWithdraw_frame href hi.1.deployment.cdo hkey h
 have hst : strategyOf t = strategyOf s := by
   have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
   exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
 have hnu := Steps.natne hu
 have hns := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have he : t.storageWords (.contractSlot (strategyOf s).toNat 216) =
   s.storageWords (.contractSlot (strategyOf s).toNat 216) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey])
     (by simp [RequestW,AccW,SkimW,BurnW,StratReqW])
 have hp (n : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] n)) =
   s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] n)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
     (by simp [RequestW,AccW,SkimW,BurnW,StratReqW,hnu])
 rw [hst,he,hp 0,hp 1]
 exact hi.2.stamp_range u

theorem cdo_requestWithdraw_receipt_nonvacuous : ∃ s t v, Phase4InvD s ∧
 RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
 s.readAddrSlot keyringSlot = 0 ∧ CdoDoesNotRequestItself s ∧
 IdleCDOEpochVariant.requestWithdraw Steps.Witness.ctx 1000000000000000000 Steps.Witness.aa s = .success v t ∧
 CdoNoReceipts t ∧
 ((t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 1))).val ≤
   (t.storageWords (.contractSlot (strategyOf t).toNat 216)).val ∧
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 0)) = 0 →
   t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 1)) = 0)) := by
 obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB CdoRequestNonvacuity.succeeds
 have hc : CdoRequestNonvacuity.before.thisAddress = Steps.Witness.cdo := by decide +kernel
 have hs : strategyOf CdoRequestNonvacuity.before = Steps.Witness.strat := by decide +kernel
 have ht : tokenOf CdoRequestNonvacuity.before = Steps.Witness.tok := by decide +kernel
 have href : RefinesPareto Steps.Witness.ctx CdoRequestNonvacuity.before.thisAddress
   (strategyOf CdoRequestNonvacuity.before) (tokenOf CdoRequestNonvacuity.before) := by
   rw [hc,hs,ht]
   exact pareto_refines _ _ _
 have hkey : CdoRequestNonvacuity.before.readAddrSlot keyringSlot = 0 := by decide +kernel
 have hself : CdoDoesNotRequestItself CdoRequestNonvacuity.before := by unfold CdoDoesNotRequestItself; decide +kernel
 have hrun := run_success_iff.mp h
 exact ⟨CdoRequestNonvacuity.before,t,v,CdoRequestNonvacuity.before_Phase4InvD,href,hkey,hself,hrun,
   cdo_requestWithdraw_preserves_cdoNoReceipts href hkey CdoRequestNonvacuity.before_Phase4InvD hself hrun,
   cdo_requestWithdraw_preserves_foreign_stampRange href hkey CdoRequestNonvacuity.before_Phase4InvD (Ne.symm hself) hrun⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.CdoRequestClosure


