import ParetoCreditVault.Audit.Verity.Source.InvRequestKeyringStamp
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestKeyring
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps APR0Closure DepositClosure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem cdo_requestWithdraw_has_skim {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256} {tr : Address} {s t : ContractState}
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (wired : CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    ∃ cg rg u, IdleCDOEpochVariant._skimDonatedAssets (Keyring.context ctx allowed fails)
      (withCallsRd s cg rg) = .success () u := by
  let strat := strategyOf s
  let tok := tokenOf s
  let aa := aaOf s
  let bb := bbOf s
  have hw : CdoWired strat tok aa bb s := wired
  have href := Keyring.context_refines href allowed fails
  unfold IdleCDOEpochVariantKeyring.requestWithdraw at h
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
      have hc0 : tr = s.readAddrSlot IdleCDOEpochVariant.AATranche.slot := by simpa [hadr,IdleCDOEpochVariantKeyring.AATranche,IdleCDOEpochVariant.AATranche] using hT
      have hc : tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot := hc0
      rw [if_pos hc]
      simpa [hlA,allowAAWithdrawRequestSlot,IdleCDOEpochVariantKeyring.allowAAWithdrawRequest,IdleCDOEpochVariant.allowAAWithdrawRequest] using hb
  on_goal 2 =>
    rw [if_neg hT] at h
    peel _y s5 hy
    obtain ⟨hb, hs5⟩ := checkNotAllowed_success hy
    obtain rfl := hs5.symm
    have hg : withdrawAllowed s tr := by
      unfold withdrawAllowed
      have hc0 : ¬ tr = s.readAddrSlot IdleCDOEpochVariant.AATranche.slot := by simpa [hadr,IdleCDOEpochVariantKeyring.AATranche,IdleCDOEpochVariant.AATranche] using hT
      have hc : ¬ tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot := hc0
      rw [if_neg hc]
      simpa [hlB,allowBBWithdrawRequestSlot,IdleCDOEpochVariantKeyring.allowBBWithdrawRequest,IdleCDOEpochVariant.allowBBWithdrawRequest] using hb
  all_goals
    peel snd s6 hsnd
    obtain ⟨rfl, hs6⟩ := msgSender_inv hsnd
    obtain rfl := hs6.symm
    peel al s7 hal
    obtain ⟨ha, hf⟩ := Keyring.wallet_success ctx allowed fails s.sender hal
    obtain ⟨cg, rg, rfl⟩ := hf
    have ht : al = true := by
      cases he : al
      · rw [he, if_neg (by decide)] at h
        peel err se herr
        exact absurd herr revertCustomError_not_success
      · rfl
    rw [ht, if_pos rfl] at h
    peelu
    peel _sk s8 hskim
    cases _sk
    exact ⟨cg,rg,s8,hskim⟩

theorem cdo_requestWithdraw_preserves_ReserveBound {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : ReserveBound t := by
  have hw := hi.1.1.1.1.deployment
  obtain ⟨cg,rg,u,hskim⟩ := cdo_requestWithdraw_has_skim allowed fails href hw.cdo h
  have hiJ : ClosureInvD (withCallsRd s cg rg) := closureInvD_of_words hi (keep_withJ s s.events cg rg) rfl
  have hc := cashFrm_epoch_skimDonatedAssets (tokenOf s) (strategyOf s) (Keyring.context ctx allowed fails) (withCallsRd s cg rg) () u
    ⟨hiJ.1.1.1.1,rfl,rfl⟩ hskim
  have hj := skim_success (s := withCallsRd s cg rg) (Keyring.context_refines href allowed fails)
    (hw.cdo.withJ' (e := s.events) (c := cg) (r := rg)) hskim
  change Jrnl (skimState (withJ s s.events cg rg) (tokenOf s)) u at hj
  rw [skimState_withJ] at hj
  have hj := hj.of_withJ
  have htr := (KeyringBridge.cdo_requestWithdraw_success ctx allowed fails href hw.cdo h).1
  have hsel : tr = aaOf s ∨ tr = bbOf s := by
    rcases htr with he | he
    · exact Or.inl he
    · exact Or.inr he
  have hcash : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
      (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
    have hpost := (KeyringBridge.cdo_requestWithdraw_success ctx allowed fails href hw.cdo h).2.2.2.1
    rw [hpost.sw,
      requestWithdrawState_cash_after_skim amount hw hsel,← hj.sw]
    exact hc.1.2
  have hf := Keyring.cdo_requestWithdraw_frame ctx allowed fails href hw.cdo h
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
end ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestKeyring
