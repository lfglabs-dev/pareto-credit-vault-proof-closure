import ParetoCreditVault.Audit.Verity.Source.InvClaimsReceipts
import ParetoCreditVault.Audit.Verity.Source.InvClaimsStampClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsReceipts
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps InstantRequestClosure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- All actual generated strategy claim arms preserve both receipt clauses. -/
theorem claim_preserves_receipts {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user cdo : Address} {amount : Uint256}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hi : ReceiptInv s cdo)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) : ReceiptInv t cdo := by
  simp only [IdleCreditVault.claimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  claims_run
  all_goals
    have ho := _onlyIdleCDO_success (h := by assumption)
    obtain ⟨_,rfl⟩ := ho
  · exact postDefault_preserves_receipts
      (_claimPostDefaultWithdrawRequest_success hSU (h := by assumption)) hi
  · have hp := _claimPostDefaultWithdrawRequest_success hSU (h := by assumption)
    have hp0 := postDefaultClaimPost_zero_branch hp (by assumption)
    obtain ⟨rfl,_⟩ := hp0
    have hD := _claimDefaultedWithdrawRequest_success hSU (h := by assumption)
    have hiD := generated_defaulted_preserves_receipts hSU hi (h := by assumption)
    have wd := defaultedClaimPost_wiring hD
    have hSUd : _ := hSU
    rw [← wd.1,← wd.2.2 204] at hSUd
    have hL := _claimLossAdjustedWithdrawRequest_success hSUd (h := by assumption)
    have hiL := generated_loss_preserves_receipts hSUd hiD (h := by assumption)
    have wl := lossAdjustedClaimPost_wiring hL
    have hSUl : _ := hSUd
    rw [← wl.1,← wl.2.2 204] at hSUl
    exact funded_preserves_receipts (_claimFundedWithdrawRequest_success hSUl (h := by assumption)) hiL
  · have hL := _claimLossAdjustedWithdrawRequest_success hSU (h := by assumption)
    have hiL := generated_loss_preserves_receipts hSU hi (h := by assumption)
    have wl := lossAdjustedClaimPost_wiring hL
    have hSUl : _ := hSU
    rw [← wl.1,← wl.2.2 204] at hSUl
    exact funded_preserves_receipts (_claimFundedWithdrawRequest_success hSUl (h := by assumption)) hiL

theorem receiptInv_enter {s : ContractState} (hi : ClosureInvD s) :
    ReceiptInv (s.enterHop s.thisAddress (strategyOf s)) s.thisAddress := by
  have hb (u : Address) : activeReceiptBasis (s.enterHop s.thisAddress (strategyOf s)) u =
      receiptShareBasis s u := by
    unfold activeReceiptBasis receiptShareBasis
    simp only [ContractState.readMap,ContractState.storageMap,
      ContractState.readMapChain,ContractState.storageMapChain,
      ClaimCore.enterHop_plainNonSlot s _ _ (.map 209 u) rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ (.map 210 u) rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ (.map 227 u) rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ (.mapChain 219 [u.toNat] 0) rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ (.mapChain 219 [u.toNat] 2) rfl]
  have hbal (u : Address) : (s.enterHop s.thisAddress (strategyOf s)).readMap 101 u =
      s.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) :=
    ClaimCore.enterHop_plainNonSlot s _ _ _ rfl
  exact ⟨fun u => by rw [hb,hbal]; exact hi.1.1.1.2.no_orphans u,
    by rw [hb]; exact hi.1.1.1.2.cdo_no_receipts⟩

theorem strategy_claim_preserves_receipts {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount : Uint256}
    (hi : ClosureInvD s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount t) :
    NoOrphanReceipts (s.exitHop t s.thisAddress (strategyOf s)) ∧
      CdoNoReceipts (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf,_⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s)
    ctx user _ amount t (strategyTokenState_enter hi.1.1.1.1) h
  have wi := strategyTokenState_enter hi.1.1.1.1
  have hSU : (s.enterHop s.thisAddress (strategyOf s)).thisAddress.toNat ≠
      ((s.enterHop s.thisAddress (strategyOf s)).readAddrSlot 204).toNat := by
    rw [wi.this_eq,wi.underlying_eq]; exact wi.ne_token
  have hout := claim_preserves_receipts hSU (receiptInv_enter hi) h
  have hn := natne hi.1.1.1.1.deployment.cdo.ne_strat
  have ha : AddrKeep s (s.exitHop t s.thisAddress (strategyOf s)) := by
    have hh := AddrKeep.hop (f := fun _ => t) hn hf.addr
    exact ⟨rfl,rfl,hh.keys⟩
  have hs : strategyOf (s.exitHop t s.thisAddress (strategyOf s)) = strategyOf s :=
    congrArg wordToAddress (ha.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  have hb (u : Address) : receiptShareBasis (s.exitHop t s.thisAddress (strategyOf s)) u =
      activeReceiptBasis t u := by
    unfold receiptShareBasis activeReceiptBasis
    rw [hs]
    simp only [ClaimCore.exitHop_scoped_callee s t _ _ hn (.map 209 u) rfl,
      ClaimCore.exitHop_scoped_callee s t _ _ hn (.map 210 u) rfl,
      ClaimCore.exitHop_scoped_callee s t _ _ hn (.map 227 u) rfl,
      ClaimCore.exitHop_scoped_callee s t _ _ hn (.mapChain 219 [u.toNat] 0) rfl,
      ClaimCore.exitHop_scoped_callee s t _ _ hn (.mapChain 219 [u.toNat] 2) rfl,
      ContractState.readMap,ContractState.storageMap,
      ContractState.readMapChain,ContractState.storageMapChain]
  constructor
  · intro u
    rw [hb,hs,ClaimCore.exitHop_scoped_callee s t _ _ hn _ rfl]
    exact hout.1 u
  · unfold CdoNoReceipts
    have ht : (s.exitHop t s.thisAddress (strategyOf s)).thisAddress = s.thisAddress := rfl
    rw [ht,hb]; exact hout.2

theorem cdo_claim_preserves_receipts {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : ClosureInvD s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) :
    NoOrphanReceipts t ∧ CdoNoReceipts t := by
  obtain ⟨amount,q,hq,rfl⟩ := cdo_claimWithdrawRequest_hop hi h
  exact strategy_claim_preserves_receipts hi hq

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsReceipts
