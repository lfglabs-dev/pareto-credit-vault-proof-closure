import ParetoCreditVault.Audit.Verity.Source.InvRequestInstant
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem reqNormal_preserves_scopedStampRange {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amt und : Uint256} {snd : Address} {X t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx X.thisAddress strat tok) (hw : CdoWired strat tok aa bb X)
    (hi : APR0StampRange X)
    (hinit : X.storageWords (.contractSlot strat.toNat 231) ≠ 0)
    (htr : X.thisAddress ≠ tr) (hsnd : snd = X.sender)
    (h : (do
      let __discr ← IdleCDOEpochVariant._calcInterestWithdrawRequest ctx und tr
      let totalFees ← IdleCDOEpochVariant._totalWithdrawFees und __discr.1
      let gross ← Stdlib.Math.addPanic und __discr.1
      let net ← Stdlib.Math.subPanic gross totalFees
      let _pendingWithdrawFees ← getStorage IdleCDOEpochVariant.pendingWithdrawFees
      let feesNext ← Stdlib.Math.addPanic _pendingWithdrawFees totalFees
      setStorage IdleCDOEpochVariant.pendingWithdrawFees feesNext
      let adjustment ← getStorage IdleCDOEpochVariant.interestForOverUnderPerformance
      let adjustmentNext ← Stdlib.Math.addPanic (toInt256 adjustment) __discr.2
      setStorage IdleCDOEpochVariant.interestForOverUnderPerformance (toUint256 adjustmentNext)
      IdleCDOEpochVariant._strategyRequestWithdraw ctx strat net snd und
      IdleCDOEpochVariant._withdrawOps ctx amt und tr
      Pure.pure net : Contract Uint256) X = .success v t) :
    ∀ u : Address,
      (t.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1))).val ≤
        (t.storageWords (.contractSlot strat.toNat 216)).val ∧
      (t.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 →
        t.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0) := by
  subst hsnd
  peel dsc s1 hci
  obtain ⟨hciv, hcij⟩ := calcInterestWithdrawRequest_value href hw hci
  obtain ⟨e1a, c1a, r1a, rfl⟩ := hcij.exists'
  subst hciv
  dsimp only at h
  peel tf s2 htf
  obtain ⟨htfv, htff⟩ := totalWithdrawFees_value htf
  have hjtf : Jrnl (withJ X e1a c1a r1a) s2 := frame_jrnl htff
  have hjX : Jrnl X s2 := by
    unfold Jrnl at hjtf ⊢
    simpa only [withJ] using hjtf
  obtain ⟨e1, c1, r1, rfl⟩ := hjX.exists'
  astepE gross hgross
  astepE net hnet
  gget pw hpw
  astepE fn hfn
  peel _w s3 hst3
  obtain rfl := setStorage_inv hst3
  gget adj hadj
  rw [bindM_success] at h
  obtain ⟨an, _, hsAn, h⟩ := h
  obtain ⟨hchk, rfl⟩ := addI_success.mp hsAn
  have han := accounting_addI_value hchk
  clear hsAn
  peel _w2 s4 hst4
  obtain rfl := setStorage_inv hst4
  peel _r s5 hreq
  have hk : AddrKeep X (((withJ X e1 c1 r1).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot fn).writeSlot
      IdleCDOEpochVariant.interestForOverUnderPerformance.slot (toUint256 an)) :=
    ((keep_withJ X e1 c1 r1).trans (AddrKeep.writeSlot _ _ _)).trans (AddrKeep.writeSlot _ _ _)
  let p := (((withJ X e1 c1 r1).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot fn).writeSlot
      IdleCDOEpochVariant.interestForOverUnderPerformance.slot (toUint256 an))
  have hwP := hw.of_keep hk
  have hsP : strategyOf p = strat := hwP.strat_eq
  have hsX : strategyOf X = strat := hw.strat_eq
  have hrP : APR0StampRange p := by
    intro u
    simp only [hsP]
    simpa [p, ContractState.storageWords_writeSlot, withJ_storageWords, hsX] using hi u
  have htP : p.storageWords (.contractSlot strat.toNat 231) ≠ 0 := by
    simpa [p, ContractState.storageWords_writeSlot, withJ_storageWords] using hinit
  have hstamp := strategyRequestWithdraw_preserves_scopedStampRange
    (href_of_keep href hk) hwP hrP htP hreq
  have hJ := strategyRequestWithdraw_hop (href_of_keep href hk) hwP hreq
  have hs5 : s5.thisAddress = X.thisAddress := by rw [hJ]; rfl
  peel _u s6 hwo
  obtain ⟨_, ht⟩ := pure_success.mp h
  have hJ2 := withdrawOps_success (by simpa only [hs5] using htr) hwo
  have hn : strat.toNat ≠ s5.thisAddress.toNat := natne (by rw [hs5]; exact hw.ne_strat.symm)
  intro u
  have he (k : StorageKey) : t.storageWords k = (withdrawOpsState s5 tr amt und).storageWords k := by
    rw [← ht, hJ2]
  have hf (k : StorageKey) (hk : ¬ OwnAlias s5.thisAddress.toNat k) (hwf : WfKey k)
      (hno : ¬ (k = .contractSlot tr.toNat 2 ∨ k = .scoped tr.toNat (.map 0 s5.sender) ∨
        k = .slot lastNAVAASlot ∨ k = .slot lastNAVBBSlot ∨ k = .slot trancheAPRSplitRatioSlot)) :
      t.storageWords k = s5.storageWords k := (he k).trans (withdrawOps_frame s5 tr amt und k hk hwf hno)
  rw [hf _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp),
    hf _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp),
    hf _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp)]
  exact hstamp u

set_option maxHeartbeats 3000000 in
theorem cdo_requestWithdraw_preserves_scopedStampRange {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    ∀ u : Address,
      (t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1))).val ≤
        (t.storageWords (.contractSlot (strategyOf s).toNat 216)).val ∧
      (t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0)) = 0 →
        t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1)) = 0) := by
  let strat := strategyOf s
  let tok := tokenOf s
  let aa := aaOf s
  let bb := bbOf s
  have hw : CdoWired strat tok aa bb s := hi.1.1.1.1.deployment.cdo
  have hip : APR0StampRange (epochPrelude s strat tok) := epochPrelude_preserves_stampRange hi.1.1.1.1.deployment hi.1.1.1.2.stamp_range
  have hne : strat ≠ s.thisAddress := hw.ne_strat.symm
  have hinit : (epochPrelude s strat tok).storageWords (.contractSlot strat.toNat 231) ≠ 0 := by
    rw [prelude_frame hw _ (by simp [OwnAlias,hne])
      (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])]
    exact hi.1.1.1.1.initialized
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
    have hJs := skim_success href hw hskim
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
          
          exact reqInstant_preserves_scopedStampRange
            (X := withJ (epochPrelude s strat tok) e1 c1 r1)
            (by simpa only [APR0StampRange,strategyOf,ContractState.readAddrSlot,ContractState.storageAddr,withJ_storageWords] using hip)
            hwU' hthis' hsndU' h
        · rw [if_neg hgt] at h
          peelu
          have hres := reqNormal_preserves_scopedStampRange (X := withJ (epochPrelude s strat tok) e1 c1 r1) hrefU' hwU' (by simpa only [APR0StampRange,strategyOf,ContractState.readAddrSlot,ContractState.storageAddr,withJ_storageWords] using hip) (by simpa only [withJ_storageWords] using hinit) hthis' hsndU' h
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
        have hres := reqNormal_preserves_scopedStampRange (X := withJ (epochPrelude s strat tok) e1 c1 r1) hrefU' hwU' (by simpa only [APR0StampRange,strategyOf,ContractState.readAddrSlot,ContractState.storageAddr,withJ_storageWords] using hip) (by simpa only [withJ_storageWords] using hinit) hthis hsndU h
        have hI' : ¬ instantTaken (epochPrelude s strat tok) strat := by
          intro hh
          exact hI (hiev'.trans hh.1)
        exact hres

/-- Complete public request stamp-range preservation, including the requester,
AA/BB gates and normal/instant dispatch. -/
theorem cdo_requestWithdraw_preserves_stampRange {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s) (hkey : s.readAddrSlot keyringSlot = 0)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    APR0StampRange t := by
  have hf := cdo_requestWithdraw_frame href hi.1.1.1.1.deployment.cdo hkey h
  have hs : strategyOf t = strategyOf s := by
    have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
    exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
  intro u
  rw [hs]
  exact cdo_requestWithdraw_preserves_scopedStampRange href hi hkey h u

namespace InvRequestDispatchWitness
open Steps.Witness

theorem normal_nonvacuous : ∃ s t v, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧ CdoDoesNotRequestItself s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    (¬ instantTaken (epochPrelude s (strategyOf s) (tokenOf s)) (strategyOf s)) ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    (∀ u : Address,
      (t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1))).val ≤
        (t.storageWords (.contractSlot (strategyOf s).toNat 216)).val ∧
      (t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0)) = 0 →
        t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1)) = 0)) := by
  have hn : ¬ instantTaken (epochPrelude InvRequestWitness.before
      (strategyOf InvRequestWitness.before) (tokenOf InvRequestWitness.before))
      (strategyOf InvRequestWitness.before) := by decide +kernel
  have hc : InvRequestWitness.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf InvRequestWitness.before = strat := by decide +kernel
  have ht : tokenOf InvRequestWitness.before = tok := by decide +kernel
  have href : RefinesPareto ctx InvRequestWitness.before.thisAddress
      (strategyOf InvRequestWitness.before) (tokenOf InvRequestWitness.before) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  have hk : InvRequestWitness.before.readAddrSlot keyringSlot = 0 := by decide +kernel
  have hself : CdoDoesNotRequestItself InvRequestWitness.before := by unfold CdoDoesNotRequestItself; decide +kernel
  have hok : okB ((IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa).run
      InvRequestWitness.before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨_,t,v,InvRequestWitness.before_ClosureInvD,href,hk,hself,by decide +kernel,hn,hr,
    cdo_requestWithdraw_preserves_scopedStampRange href InvRequestWitness.before_ClosureInvD hk hr⟩

/-- A nonzero public request jointly satisfies every preservation hypothesis,
plus the deployment mission's no-self-request condition. -/
theorem public_nonvacuous : ∃ s t v, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧ CdoDoesNotRequestItself s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    APR0StampRange t := by
  obtain ⟨s,t,v,hi,href,hk,hself,hn,h,_,_,_⟩ := InvRequestWitness.request_phaseLoss_nonvacuous
  exact ⟨s,t,v,hi,href,hk,hself,hn,h,cdo_requestWithdraw_preserves_stampRange href hi hk h⟩

end InvRequestDispatchWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
