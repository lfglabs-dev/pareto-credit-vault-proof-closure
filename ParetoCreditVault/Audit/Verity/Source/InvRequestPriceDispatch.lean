import ParetoCreditVault.Audit.Verity.Source.InvRequestPriceHop
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Compose framed conversion/checkpoint observations with the actual burn. -/
theorem requestPriceFrame_burn {X s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount und : Uint256} {v : Unit}
    (hw : CdoWired strat tok aa bb X) (ht : aa ≠ bb) (htr : tr = aa ∨ tr = bb)
    (hcp : CheckpointPair X)
    (hf : und.val = amount.val * (lastSavedNAVValue X tr).val / (supplyAt X tr).val)
    (hp : RequestPriceFrame aa bb X s) (hthis : s.thisAddress = X.thisAddress)
    (hd : RequestTrancheDomain aa bb s)
    (h : IdleCDOEpochVariant._withdrawOps ctx amount und tr s = .success v t) : CheckpointPair t := by
  have haX : aaOf X = aa := hw.aa_eq
  have hbX : bbOf X = bb := hw.bb_eq
  have hp' : RequestPriceFrame (aaOf X) (bbOf X) X s := by rw [haX,hbX]; exact hp
  have ha : aaOf s = aa := by
    exact (congrArg wordToAddress (hp _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans haX
  have hb : bbOf s = bb := by
    exact (congrArg wordToAddress (hp _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).trans hbX
  have hne : X.thisAddress ≠ tr := by rcases htr with rfl | rfl; exact hw.ne_aa; exact hw.ne_bb
  have hna : s.thisAddress ≠ aaOf s := by rw [hthis,ha]; exact hw.ne_aa
  have hnb : s.thisAddress ≠ bbOf s := by rw [hthis,hb]; exact hw.ne_bb
  have hts : aaOf s ≠ bbOf s := by rw [ha,hb]; exact ht
  have htrs : tr = aaOf s ∨ tr = bbOf s := by rw [ha,hb]; exact htr
  have hds : TrancheConsistency s := ⟨by rw [ha]; exact hd.1,by rw [hb]; exact hd.2⟩
  have hcpS := requestPriceFrame_preserves_checkpointPair hp' hthis (by rw [haX]; exact hw.ne_aa) (by rw [hbX]; exact hw.ne_bb) hcp
  have hfloor : und.val = amount.val * (lastSavedNAVValue s tr).val / (supplyAt s tr).val := by
    rw [requestPriceFrame_lastSavedNAV hp, requestPriceFrame_supplyAt hp hthis hne htr]
    exact hf
  exact withdrawOps_preserves_checkpointPair_of_floor hna hnb hts htrs hds hcpS hfloor h

theorem reqNormal_preserves_checkpointPair {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amt und : Uint256} {snd : Address} {X t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx X.thisAddress strat tok) (hw : CdoWired strat tok aa bb X)
    (hi : RequestTrancheDomain aa bb X)
    (htr : X.thisAddress ≠ tr) (hsnd : snd = X.sender)
    (htab : aa ≠ bb) (hsel : tr = aa ∨ tr = bb) (hcp : CheckpointPair X)
    (hfloor : und.val = amt.val * (lastSavedNAVValue X tr).val / (supplyAt X tr).val)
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
    CheckpointPair t := by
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
  have hrP : RequestTrancheDomain aa bb p := by
    apply requestTrancheDomain_of_frame hi
    · intro tr ht
      simp [p,ContractState.storageWords_writeSlot,withJ_storageWords]
    · intro tr ht u
      simp [p,ContractState.storageWords_writeSlot,withJ_storageWords]
  have hstamp := strategyRequestWithdraw_preserves_trancheDomain (href_of_keep href hk) hwP hrP hreq
  have hJ := strategyRequestWithdraw_hop (href_of_keep href hk) hwP hreq
  have hs5 : s5.thisAddress = X.thisAddress := by rw [hJ]; rfl
  have hp0 : RequestPriceFrame aa bb X p :=
    (requestPriceFrame_trans
      (requestPriceFrame_trans (requestPriceFrame_withJ X aa bb e1 c1 r1)
        (requestPriceFrame_writeSlot fn (by decide)))
      (requestPriceFrame_writeSlot (toUint256 an) (by decide)))
  have hp := requestPriceFrame_trans hp0 (strategyRequestWithdraw_priceFrame (href_of_keep href hk) hwP hreq)
  peel _u s6 hwo
  obtain ⟨_, ht⟩ := pure_success.mp h
  rw [← ht]
  exact requestPriceFrame_burn hw htab hsel hcp hfloor hp hs5 hstamp hwo

theorem reqInstant_preserves_checkpointPair {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amt und : Uint256} {snd : Address} {X t : ContractState} {v : Uint256}
    (hi : RequestTrancheDomain aa bb X)
    (hw : CdoWired strat tok aa bb X) (htr : X.thisAddress ≠ tr) (hsnd : snd = X.sender)
    (htab : aa ≠ bb) (hsel : tr = aa ∨ tr = bb) (hcp : CheckpointPair X)
    (hfloor : und.val = amt.val * (lastSavedNAVValue X tr).val / (supplyAt X tr).val)
    (h : (do
      IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx strat und snd
      IdleCDOEpochVariant._withdrawOps ctx amt und tr
      Pure.pure und : Contract Uint256) X = .success v t) :
    CheckpointPair t := by
  subst hsnd
  peel _r s1 hreq
  have hstamp := strategyRequestInstantWithdraw_preserves_trancheDomain hw hi hreq
  have hJ := strategyRequestInstantWithdraw_hop hw hreq
  have hs1 : s1.thisAddress = X.thisAddress := by rw [hJ]; rfl
  have hp := strategyRequestInstantWithdraw_priceFrame hw hreq
  peel _u s2 hwo
  obtain ⟨_, ht⟩ := pure_success.mp h
  rw [← ht]
  exact requestPriceFrame_burn hw htab hsel hcp hfloor hp hs1 hstamp hwo


set_option maxHeartbeats 3000000 in
theorem cdo_requestWithdraw_preserves_checkpointPair {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    CheckpointPair t := by
  let strat := strategyOf s
  let tok := tokenOf s
  let aa := aaOf s
  let bb := bbOf s
  have hw : CdoWired strat tok aa bb s := hi.1.1.1.1.deployment.cdo
  have hip := epochPrelude_preserves_trancheDomain hi.1.1.1.1.deployment ⟨hi.1.1.2.aa,hi.1.1.2.bb⟩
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
    have hpPre : CheckpointPair s9 := request_accountingPrefix_preserves_checkpointPair href hi (by
      rw [bindM_success]
      exact ⟨_,_,hskim,hacc⟩)
    obtain ⟨-, -, hJu⟩ := epochUpdateAccounting_success (cdo := s.thisAddress) href hw1.ne_strat hw1.ne_tok
      hw1.strat_ne_tok hw1.stratTok_eq hw1.tok_eq hacc
    rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hJu
    have hJu' : Jrnl (epochPrelude s strat tok) s9 := hJu.of_withJ
    obtain ⟨e1, c1, r1, rfl⟩ := hJu'.exists'
    have hpU : CheckpointPair (epochPrelude s strat tok) :=
      request_checkpointPair_of_withJ e1 c1 r1 hpPre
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
      have hfloor := request_trancheToUnderlyings_checked_floor hund
      simp only [lastSavedNAVValue_withJ, supplyAt_withJ] at hfloor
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
          exact reqInstant_preserves_checkpointPair
            (X := withJ (epochPrelude s strat tok) e1 c1 r1)
            (requestTrancheDomain_withJ e1 c1 r1 hip)
            hwU' hthis' hsndU' hi.1.1.1.2.tranches_distinct htr (request_checkpointPair_withJ e1 c1 r1 hpU)
            (by simpa only [lastSavedNAVValue_withJ, supplyAt_withJ] using hfloor) h
        · rw [if_neg hgt] at h
          peelu
          have hres := reqNormal_preserves_checkpointPair (X := withJ (epochPrelude s strat tok) e1 c1 r1) hrefU' hwU' (requestTrancheDomain_withJ e1 c1 r1 hip) hthis' hsndU' hi.1.1.1.2.tranches_distinct htr (request_checkpointPair_withJ e1 c1 r1 hpU) (by simpa only [lastSavedNAVValue_withJ, supplyAt_withJ] using hfloor) h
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
        have hres := reqNormal_preserves_checkpointPair (X := withJ (epochPrelude s strat tok) e1 c1 r1) hrefU' hwU' (requestTrancheDomain_withJ e1 c1 r1 hip) hthis hsndU hi.1.1.1.2.tranches_distinct htr (request_checkpointPair_withJ e1 c1 r1 hpU) (by simpa only [lastSavedNAVValue_withJ, supplyAt_withJ] using hfloor) h
        have hI' : ¬ instantTaken (epochPrelude s strat tok) strat := by
          intro hh
          exact hI (hiev'.trans hh.1)
        exact hres


end ParetoCreditVault.Audit.Verity.Source.Invariant
