import ParetoCreditVault.Audit.Verity.Source.InvRequestPriceWitness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps DepositClosure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Extract the actual skim call at the start of a successful public request. -/
theorem cdo_requestWithdraw_has_skim {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256} {tr : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (wired : CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    ∃ u, IdleCDOEpochVariant._skimDonatedAssets ctx s = .success () u := by
  let strat := strategyOf s
  let tok := tokenOf s
  let aa := aaOf s
  let bb := bbOf s
  have hw : CdoWired strat tok aa bb s := wired
  unfold IdleCDOEpochVariant.requestWithdraw at h
  peel _c1 s1 hc1
  obtain ⟨htr0, hs1⟩ := checkTranche_success hc1
  obtain rfl := hs1.symm
  have htr : tr = aa ∨ tr = bb := by
    rcases htr0 with e | e
    · exact Or.inl (e.trans hw.aa_eq)
    · exact Or.inr (e.trans hw.bb_eq)
  have hne_tr : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  gaddrK aaT hadr
  ggetK alA hlA
  ggetK alB hlB
  dsimp only at h
  by_cases hT : (tr == aaT) = true
  on_goal 1 =>
    rw [if_pos hT] at h
    peel _y s5 hy
    obtain ⟨hb, hs5⟩ := checkNotAllowed_success hy
    obtain rfl := hs5.symm
    have hg : withdrawAllowed s tr := by
      unfold withdrawAllowed
      have hc0 : tr = s.readAddrSlot IdleCDOEpochVariant.AATranche.slot := by simpa [hadr] using hT
      have hc : tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot := hc0
      rw [if_pos hc]
      simpa [hlA, allowAAWithdrawRequestSlot] using hb
  on_goal 2 =>
    rw [if_neg hT] at h
    peel _y s5 hy
    obtain ⟨hb, hs5⟩ := checkNotAllowed_success hy
    obtain rfl := hs5.symm
    have hg : withdrawAllowed s tr := by
      unfold withdrawAllowed
      have hc0 : ¬ tr = s.readAddrSlot IdleCDOEpochVariant.AATranche.slot := by simpa [hadr] using hT
      have hc : ¬ tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot := hc0
      rw [if_neg hc]
      simpa [hlB, allowBBWithdrawRequestSlot] using hb
  all_goals
    peel snd s6 hsnd
    obtain ⟨rfl, hs6⟩ := msgSender_inv hsnd
    obtain rfl := hs6.symm
    peel al s7 hal
    obtain ⟨hal1, hal2⟩ := isWalletAllowed_true hkey hal
    obtain rfl := hal2.symm
    subst hal1
    rw [if_pos rfl] at h
    peelu
    peel _sk s8 hskim
    cases _sk
    exact ⟨s8,hskim⟩

/-- Accounting, both strategy dispatches and the tranche burn frame underlying
cash held by the strategy. Only the initial skim may change that balance. -/
theorem requestWithdrawState_cash_after_skim {s : ContractState} {tr : Address} (amount : Uint256)
    (hw : DeploymentWiring s) (htr : tr = aaOf s ∨ tr = bbOf s) :
    (requestWithdrawState s (strategyOf s) (tokenOf s) tr amount).storageWords
      (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) =
    (skimState s (tokenOf s)).storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) := by
  have hnt : tokenOf s ≠ tr := by
    rcases htr with rfl | rfl
    · exact hw.tranche_fresh.1.symm
    · exact hw.tranche_fresh.2.2.1.symm
  have hk := epochPrelude_keep hw.cdo
  have hna : ¬ OwnAlias s.thisAddress.toNat (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) := by
    simp [OwnAlias,natne hw.cdo.ne_tok.symm]
  rw [requestWithdrawState_eq_ops]
  rw [withdrawOps_frame _ _ _ _ _
    (by rw [reqHopState_thisAddress,hk.this_eq]; exact hna)
    (by simp [WfKey,StorageKey.isPlainNonSlot])
    (by simp [natne hnt])]
  rw [reqHopState_sw _ _ _ _ _ (by rw [hk.this_eq]; exact hna)
    (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp) (by simp) (by simp [StratReqW])]
  unfold epochPrelude
  exact updateAccounting_sw sdEpoch (fun u k h => sdEpoch_sw u k h) _ _ _ _ (by simp [AccW])

/-- Full public recovery-reserve coverage: the actual skim can increase strategy
cash and every later request step frames it; the reserve word itself is framed. -/
theorem cdo_requestWithdraw_preserves_ReserveBound {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s) (hkey : s.readAddrSlot keyringSlot = 0)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : ReserveBound t := by
  have hw := hi.1.1.1.1.deployment
  obtain ⟨u,hskim⟩ := cdo_requestWithdraw_has_skim href hw.cdo hkey h
  have hc := cashFrm_epoch_skimDonatedAssets (tokenOf s) (strategyOf s) ctx s () u
    ⟨hi.1.1.1.1,rfl,rfl⟩ hskim
  have hj := skim_success href hw.cdo hskim
  have htr := (cdo_requestWithdraw_success href hw.cdo hkey h).1
  have hsel : tr = aaOf s ∨ tr = bbOf s := by
    rcases htr with he | he
    · exact Or.inl he
    · exact Or.inr he
  have hcash : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
      (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
    rw [cdo_requestWithdraw_sw href hw.cdo hkey h,
      requestWithdrawState_cash_after_skim amount hw hsel,← hj.sw]
    exact hc.1.2
  have hf := cdo_requestWithdraw_frame href hw.cdo hkey h
  have hst : strategyOf t = strategyOf s := by
    have hk := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
    exact congrArg wordToAddress (hf _ hk.1 hk.2.1 hk.2.2)
  have htok : tokenOf t = tokenOf s := by
    have hk := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 207) (by trivial)
    exact congrArg wordToAddress (hf _ hk.1 hk.2.1 hk.2.2)
  have hr : t.storageWords (.contractSlot (strategyOf s).toNat 222) =
      s.storageWords (.contractSlot (strategyOf s).toNat 222) := by
    exact hf _ (by simp [OwnAlias,natne hw.cdo.ne_strat.symm]) (by simp [WfKey])
      (by simp [RequestW,AccW,SkimW,BurnW,StratReqW])
  change (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val ≤
    (t.storageWords (.scoped (tokenOf t).toNat (.map 0 (strategyOf t)))).val
  rw [hst,htok,hr]
  exact hi.1.1.1.2.reserve.trans hcash
namespace InvRequestReserveWitness
open Steps.Witness

theorem public_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧ CdoDoesNotRequestItself s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    ReserveBound t := by
  obtain ⟨s,t,v,hi,href,hk,hself,hn,h,_,_,_⟩ := InvRequestWitness.request_phaseLoss_nonvacuous
  exact ⟨s,t,v,hi,href,hk,hself,hn,h,cdo_requestWithdraw_preserves_ReserveBound href hi hk h⟩

theorem skim_nonvacuous : ∃ s t u v,
    ClosureInvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    s.readAddrSlot keyringSlot = 0 ∧ CdoDoesNotRequestItself s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    IdleCDOEpochVariant._skimDonatedAssets ctx s = .success () u := by
  obtain ⟨s,t,v,hi,href,hk,hself,hn,h,hpost⟩ := public_nonvacuous
  have hw := hi.1.1.1.1.deployment.cdo
  obtain ⟨u,hu⟩ := cdo_requestWithdraw_has_skim href hw hk h
  exact ⟨s,t,u,v,hi,href,hw,hk,hself,hn,h,hu⟩

theorem cash_frame_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ DeploymentWiring s ∧ (aa = aaOf s ∨ aa = bbOf s) ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    (requestWithdrawState s (strategyOf s) (tokenOf s) aa 1000000000000000000).storageWords
      (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) =
    (skimState s (tokenOf s)).storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) := by
  let s := InvRequestWitness.before
  have hi := InvRequestWitness.before_ClosureInvD
  have hw := hi.1.1.1.1.deployment
  have ha : aa = aaOf s := by decide +kernel
  have hok : okB ((IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa).run s) = true := by
    decide +kernel
  obtain ⟨v,t,hv⟩ := ok_of_okB hok
  have h := run_success_iff.mp hv
  exact ⟨s,t,v,hi,hw,Or.inl ha,by decide +kernel,h,
    requestWithdrawState_cash_after_skim 1000000000000000000 hw (Or.inl ha)⟩
end InvRequestReserveWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
