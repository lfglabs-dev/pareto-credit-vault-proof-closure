import ParetoCreditVault.Audit.Verity.Source.InvRequestInstantAccounting
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps InstantRequestClosure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem reqNormal_preserves_instantDomain {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amt und : Uint256} {snd : Address} {X t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx X.thisAddress strat tok) (hw : CdoWired strat tok aa bb X)
    (hi : RequestInstantDomain strat X)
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
    RequestInstantDomain strat t := by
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
  have hrP : RequestInstantDomain strat p := by
    apply requestInstantDomain_of_frame hi
    · intro e
      simp [p,ContractState.storageWords_writeSlot,withJ_storageWords]
    · intro u e
      simp [p,ContractState.storageWords_writeSlot,withJ_storageWords]
  have hstamp := strategyRequestWithdraw_preserves_instantDomain (href_of_keep href hk) hwP hrP hreq
  have hJ := strategyRequestWithdraw_hop (href_of_keep href hk) hwP hreq
  have hs5 : s5.thisAddress = X.thisAddress := by rw [hJ]; rfl
  peel _u s6 hwo
  obtain ⟨_, ht⟩ := pure_success.mp h
  have hJ2 := withdrawOps_success (by simpa only [hs5] using htr) hwo
  rw [← ht,hJ2]
  apply requestInstantDomain_of_frame (withdrawOps_preserves_instantDomain tr amt und
    (by rw [hs5]; exact hw.ne_strat) hstamp)
  · intros; rfl
  · intros; rfl

theorem reqInstant_preserves_instantDomain {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amt und : Uint256} {snd : Address} {X t : ContractState} {v : Uint256}
    (hi : RequestInstantDomain strat X)
    (hw : CdoWired strat tok aa bb X) (htr : X.thisAddress ≠ tr) (hsnd : snd = X.sender)
    (h : (do
      IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx strat und snd
      IdleCDOEpochVariant._withdrawOps ctx amt und tr
      Pure.pure und : Contract Uint256) X = .success v t) :
    RequestInstantDomain strat t := by
  subst hsnd
  peel _r s1 hreq
  have hstamp := strategyRequestInstantWithdraw_preserves_instantDomain hw hi hreq
  have hJ := strategyRequestInstantWithdraw_hop hw hreq
  have hs1 : s1.thisAddress = X.thisAddress := by rw [hJ]; rfl
  peel _u s2 hwo
  obtain ⟨_, ht⟩ := pure_success.mp h
  have hJ2 := withdrawOps_success (by simpa only [hs1] using htr) hwo
  rw [← ht,hJ2]
  apply requestInstantDomain_of_frame (withdrawOps_preserves_instantDomain tr amt und
    (by rw [hs1]; exact hw.ne_strat) hstamp)
  · intros; rfl
  · intros; rfl

set_option maxHeartbeats 3000000 in
theorem cdo_requestWithdraw_preserves_instantDomain {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    RequestInstantDomain (strategyOf s) t := by
  let strat := strategyOf s
  let tok := tokenOf s
  let aa := aaOf s
  let bb := bbOf s
  have hw : CdoWired strat tok aa bb s := hi.1.1.1.1.deployment.cdo
  have hip := epochPrelude_preserves_instantDomain hi.1.1.1.1.deployment (requestInstantDomain_of_closure hi)
  have hipJ (ev ca rd) : RequestInstantDomain strat
      (withJ (epochPrelude s strat tok) ev ca rd) := by
    apply requestInstantDomain_of_frame hip
    · intros; rw [withJ_storageWords]
    · intros; rw [withJ_storageWords]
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
          
          exact reqInstant_preserves_instantDomain
            (X := withJ (epochPrelude s strat tok) e1 c1 r1)
            (hipJ e1 c1 r1)
            hwU' hthis' hsndU' h
        · rw [if_neg hgt] at h
          peelu
          have hres := reqNormal_preserves_instantDomain (X := withJ (epochPrelude s strat tok) e1 c1 r1) hrefU' hwU' (hipJ e1 c1 r1) hthis' hsndU' h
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
        have hres := reqNormal_preserves_instantDomain (X := withJ (epochPrelude s strat tok) e1 c1 r1) hrefU' hwU' (hipJ e1 c1 r1) hthis hsndU h
        have hI' : ¬ instantTaken (epochPrelude s strat tok) strat := by
          intro hh
          exact hI (hiev'.trans hh.1)
        exact hres

/-- Complete epoch-bucket accounting for every successful public request,
including the checked instant addition and all historical epochs. -/
theorem cdo_requestWithdraw_preserves_instantEpochs {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s) (hkey : s.readAddrSlot keyringSlot = 0)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : ∀ e : Uint256,
    (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e := by
  have hd := cdo_requestWithdraw_preserves_instantDomain href hi hkey h
  have hf := cdo_requestWithdraw_frame href hi.1.1.1.1.deployment.cdo hkey h
  have hs : strategyOf t = strategyOf s := by
    have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
    exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
  apply requestInstantDomain_to_clause
  rw [hs]
  exact hd

namespace InvRequestInstantAccountingDispatchWitness
open Steps.Witness

theorem public_nonvacuous : ∃ s t v, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧ CdoDoesNotRequestItself s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) := by
  obtain ⟨s,t,v,hi,href,hk,hself,hn,h,_,_,_⟩ := InvRequestWitness.request_phaseLoss_nonvacuous
  exact ⟨s,t,v,hi,href,hk,hself,hn,h,cdo_requestWithdraw_preserves_instantEpochs href hi hk h⟩

end InvRequestInstantAccountingDispatchWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
