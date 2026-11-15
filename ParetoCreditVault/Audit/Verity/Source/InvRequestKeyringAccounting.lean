import ParetoCreditVault.Audit.Verity.Source.InvRequestKeyringStamp
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestKeyring
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps APR0Closure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem cdo_requestWithdraw_preserves_APR0Domain {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    RequestAPR0Domain (strategyOf s) (s.readSlot IdleCDOEpochVariant.defaulted.slot) (s.readSlot 290) t := by
  let strat := strategyOf s
  let tok := tokenOf s
  let aa := aaOf s
  let bb := bbOf s
  have hw : CdoWired strat tok aa bb s := hi.1.1.1.1.deployment.cdo
  have hip := epochPrelude_preserves_APR0Domain hi.1.1.1.1.deployment (requestAPR0Domain_of_closure hi)
  have hipJ (ev ca rd) : RequestAPR0Domain strat
      (s.readSlot IdleCDOEpochVariant.defaulted.slot) (s.readSlot 290)
      (withJ (epochPrelude s strat tok) ev ca rd) := by
    apply requestAPR0Domain_of_frame hip
    · intros; rw [withJ_storageWords]
    · intros; rw [withJ_storageWords]
  have heprefix : s.readSlot 290 = (epochPrelude s strat tok).readSlot 290 := by
    symm
    exact prelude_frame hw _ (by simp [OwnAlias]) (by simp [WfKey]) (by simp [AccW] <;> decide +kernel) (by simp [SkimW])
  have hne : strat ≠ s.thisAddress := hw.ne_strat.symm
  have hinit : (epochPrelude s strat tok).storageWords (.contractSlot strat.toNat 231) ≠ 0 := by
    rw [prelude_frame hw _ (by simp [OwnAlias,hne])
      (by simp [WfKey]) (by simp [AccW] <;> decide +kernel) (by simp [SkimW])]
    exact hi.1.1.1.1.initialized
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
    have hJs := skim_success (s := withCallsRd s cg rg) href
      (hw.withJ' (e := s.events) (c := cg) (r := rg)) hskim
    change Jrnl (skimState (withJ s s.events cg rg) tok) s8 at hJs
    rw [skimState_withJ] at hJs
    have hJs := hJs.of_withJ
    obtain ⟨e0, c0, r0, rfl⟩ := hJs.exists'
    have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := fun e =>
      hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
    have hkS : AddrKeep s (skimState s tok) := keep_underlyingsTo s _ _ hAB
    have hw1 := (hw.of_keep hkS).withJ' (e := e0) (c := c0) (r := r0)
    peel acc s9 hacc
    obtain ⟨-, -, hJu⟩ := epochUpdateAccounting_success (cdo := s.thisAddress) href hw1.ne_strat hw1.ne_tok
      hw1.strat_ne_tok hw1.stratTok_eq hw1.tok_eq hacc
    rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hJu
    have hJu' : Jrnl (epochPrelude s strat tok) s9 := hJu.of_withJ
    obtain ⟨e1, c1, r1, rfl⟩ := hJu'.exists'
    have hkU : AddrKeep s (epochPrelude s strat tok) :=
      hkS.trans (keep_updateAccounting sdEpoch keep_sdEpoch _ strat tok)
    have hwU := (hw.of_keep hkU).withJ' (e := e1) (c := c1) (r := r1)
    gaddrK cv hcv
    have hcv' : cv = strat := hcv.trans hwU.strat_eq
    rw [hcv'] at h
    clear hcv hwU
    by_cases hz : (amount == 0) = true
    on_goal 1 =>
      rw [if_pos hz] at h
      have hwU := (hw.of_keep hkU).withJ' (e := e1) (c := c1) (r := r1)
      peel bal s10 hbal
      obtain ⟨hbalv, hj⟩ := userTrancheBal_value (by
        rw [withJ_thisAddress, hkU.this_eq]
        exact hne_tr) hbal
      obtain ⟨e1, c1, r1, rfl⟩ := hj.of_withJ.exists'
      peelu
      obtain ⟨am, hgen⟩ : ∃ am, bal = am := ⟨_, rfl⟩
      rw [hgen] at h
      have ham : am = reqAmount (epochPrelude s strat tok) tr amount := by
        rw [← hgen, hbalv]
        unfold reqAmount
        rw [if_pos hz]
        simp only [trancheBalanceValue_withJ]
        have : (epochPrelude s strat tok).sender = s.sender := hkU.sender_eq
        rw [this]
    on_goal 2 =>
      rw [if_neg hz] at h
      peelu
      obtain ⟨am, hgen⟩ : ∃ am, amount = am := ⟨_, rfl⟩
      rw [hgen] at h
      have ham : am = reqAmount (epochPrelude s strat tok) tr amount := by
        rw [← hgen]
        unfold reqAmount
        rw [if_neg hz]
    all_goals
      have hwU := (hw.of_keep hkU).withJ' (e := e1) (c := c1) (r := r1)
      have hrefU := href_of_keep href (hkU.trans (keep_withJ _ e1 c1 r1))
      peel u0 s11 hund
      obtain ⟨hundv, hundf⟩ := trancheToUnderlyings_value hund
      obtain ⟨e1, c1, r1, rfl⟩ := (frame_jrnl hundf).of_withJ.exists'
      have hwU := (hw.of_keep hkU).withJ' (e := e1) (c := c1) (r := r1)
      have hrefU := href_of_keep href (hkU.trans (keep_withJ _ e1 c1 r1))
      have hu0 : u0 = reqUnderlyings (epochPrelude s strat tok) tr amount := by
        rw [hundv, ham]
        simp only [trancheToUnderlyingsValue_withJ, reqUnderlyings]
      peel ie s12 hie
      obtain ⟨hiev, hiet⟩ := isInstantWithdrawEnabled_value hie
      obtain rfl := hiet
      have hthis : (withJ (epochPrelude s strat tok) e1 c1 r1).thisAddress ≠ tr := by
        rw [withJ_thisAddress, hkU.this_eq]; exact hne_tr
      have hsndU : s.sender = (withJ (epochPrelude s strat tok) e1 c1 r1).sender := by
        rw [withJ_sender]; exact hkU.sender_eq.symm
      have hiev' : ie = instantEnabledValue (epochPrelude s strat tok) := by
        rw [hiev, instantEnabledValue_withJ]
      by_cases hI : ie = true
      · rw [if_pos hI] at h
        peel cur s13 hcur
        obtain ⟨hcurv, hcurj⟩ := strategyUnscaledApr_value (by exact hwU.ne_strat) hcur
        obtain ⟨e1, c1, r1, rfl⟩ := hcurj.of_withJ.exists'
        gget lea hlea
        gget dl hdl
        astepE thr hthr
        have hwU' := (hw.of_keep hkU).withJ' (e := e1) (c := c1) (r := r1)
        have hthis' : (withJ (epochPrelude s strat tok) e1 c1 r1).thisAddress ≠ tr := by
          rw [withJ_thisAddress, hkU.this_eq]; exact hne_tr
        have hsndU' : s.sender = (withJ (epochPrelude s strat tok) e1 c1 r1).sender := by
          rw [withJ_sender]; exact hkU.sender_eq.symm
        have hrefU' := href_of_keep href (hkU.trans (keep_withJ _ e1 c1 r1))
        have hcur' : cur = strategyUnscaledAprValue (epochPrelude s strat tok) strat := by
          rw [hcurv]; simp only [strategyUnscaledAprValue_withJ]
        have hlea' : lea = (epochPrelude s strat tok).readSlot lastEpochAprSlot := by
          exact hlea.trans (withJ_readSlot _ _ _ _ _)
        have hdl' : dl = (epochPrelude s strat tok).readSlot instantWithdrawAprDeltaSlot := by
          exact hdl.trans (withJ_readSlot _ _ _ _ _)
        subst ham hu0
        by_cases hgt : lea > thr
        · rw [if_pos hgt] at h
          
          exact reqInstant_preserves_APR0Domain
            (X := withJ (epochPrelude s strat tok) e1 c1 r1)
            (hipJ e1 c1 r1)
            (by simpa only [withJ_storageWords] using hinit) hwU' hthis' hsndU' h
        · rw [if_neg hgt] at h
          peelu
          have hres := reqNormal_preserves_APR0Domain (X := withJ (epochPrelude s strat tok) e1 c1 r1) hrefU' hwU' (hipJ e1 c1 r1) (by simpa only [withJ_readSlot,IdleCDOEpochVariant.epochEndDate] using heprefix) (by simpa only [withJ_storageWords] using hinit) hthis' hsndU' h
          have hI' : ¬ instantTaken (epochPrelude s strat tok) strat := by
            intro hh
            apply hgt
            rw [hlea', hthr, hcur', hdl']
            exact hh.2
          exact hres
      · rw [if_neg hI] at h
        peelu
        have hwU' := (hw.of_keep hkU).withJ' (e := e1) (c := c1) (r := r1)
        have hrefU' := href_of_keep href (hkU.trans (keep_withJ _ e1 c1 r1))
        subst ham hu0
        have hres := reqNormal_preserves_APR0Domain (X := withJ (epochPrelude s strat tok) e1 c1 r1) hrefU' hwU' (hipJ e1 c1 r1) (by simpa only [withJ_readSlot,IdleCDOEpochVariant.epochEndDate] using heprefix) (by simpa only [withJ_storageWords] using hinit) hthis hsndU h
        have hI' : ¬ instantTaken (epochPrelude s strat tok) strat := by
          intro hh
          exact hI (hiev'.trans hh.1)
        exact hres

/-- Aggregate principal accounting and closed-pool clearing are preserved by
both actual public request dispatches on the unchanged closure domain. -/
theorem cdo_requestWithdraw_preserves_APR0Accounting {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    PhaseAPR0Accounting t ∧ ClosedPoolAPR0 t := by
  have hd := cdo_requestWithdraw_preserves_APR0Domain allowed fails href hi h
  have hf := Keyring.cdo_requestWithdraw_frame ctx allowed fails href hi.1.1.1.1.deployment.cdo h
  have hs : strategyOf t = strategyOf s := by
    have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
    exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
  have hc (n : Nat) (hn : n = IdleCDOEpochVariant.defaulted.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot) :
      t.readSlot n = s.readSlot n := by
    apply hf _ (by simp [OwnAlias]) (by simp [WfKey])
    rcases hn with rfl | rfl <;>
      simp [RequestW,AccW,SkimW,BurnW,StratReqW,IdleCDOEpochVariant.defaulted,
        IdleCDOEpochVariant.epochEndDate] <;> decide +kernel
  have ht : RequestAPR0Domain (strategyOf t) (t.readSlot IdleCDOEpochVariant.defaulted.slot)
      (t.readSlot IdleCDOEpochVariant.epochEndDate.slot) t := by
    rw [hs,hc _ (Or.inl rfl),hc _ (Or.inr rfl)]
    exact hd
  have hh := requestAPR0Domain_to_clauses ht
  exact ⟨hh.1,hh.2.2⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestKeyring
