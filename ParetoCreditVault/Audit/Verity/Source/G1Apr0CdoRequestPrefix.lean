import ParetoCreditVault.Audit.Verity.Source.G1Apr0StrategyRequestCredit

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Invariant Apr0Full Steps StepsCdo Cdo Strategy

/-- A successful original non-instant CDO request tail contains the actual
strategy-request call, with its computed net and principal, after precisely
the generated fee/adjustment prefix. No free requested net is supplied. -/
theorem generated_cdo_normal_request_strategy_prefix {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amt und : Uint256} {snd : Address} {X t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx X.thisAddress strat tok) (hw : CdoWired strat tok aa bb X)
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
      let adjustmentNext ← Stdlib.Math.addPanic adjustment (Core.Int256.toUint256 __discr.2)
      setStorage IdleCDOEpochVariant.interestForOverUnderPerformance adjustmentNext
      IdleCDOEpochVariant._strategyRequestWithdraw ctx strat net snd und
      IdleCDOEpochVariant._withdrawOps ctx amt und tr
      Pure.pure net : Contract Uint256) X = .success v t) :
    ∃ before after : ContractState,
      Jrnl (reqPreState X strat und tr) before ∧
      IdleCDOEpochVariant._strategyRequestWithdraw ctx strat (reqNet X strat und tr) X.sender und before =
        .success () after := by
  subst hsnd
  peel dsc s1 hci
  obtain ⟨hciv, hcij⟩ := calcInterestWithdrawRequest_value href hw hci
  obtain ⟨e1, c1, r1, rfl⟩ := hcij.exists'
  subst hciv
  dsimp only at h
  peel tf s2 htf
  obtain ⟨htfv, htft⟩ := totalWithdrawFees_value htf
  obtain rfl := htft
  astepE gross hgross
  astepE net hnet
  gget pw hpw
  astepE fn hfn
  peel _w s3 hst3
  obtain rfl := setStorage_inv hst3
  gget adj hadj
  rw [bindM_success] at h
  obtain ⟨an, _, hsAn, h⟩ := h
  obtain ⟨hchk, rfl⟩ := addU_success.mp hsAn
  have han := request_add_value hchk
  clear hsAn
  peel _w2 s4 hst4
  obtain rfl := setStorage_inv hst4
  peel _r s5 hreq
  have hk : AddrKeep X (((withJ X e1 c1 r1).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot fn).writeSlot
      IdleCDOEpochVariant.interestForOverUnderPerformance.slot an) :=
    ((keep_withJ X e1 c1 r1).trans (AddrKeep.writeSlot _ _ _)).trans (AddrKeep.writeSlot _ _ _)
  rw [totalWithdrawFeesValue_withJ] at htfv
  have hadj' : adj = X.readSlot adjustmentSlot := by
    rw [hadj]
    simp only [adjustmentSlot, pendingWithdrawFeesSlot]
    rw [ContractState.readSlot_writeSlot_other _ (by decide)]
    rfl
  have hpw' : pw = X.readSlot pendingWithdrawFeesSlot := by rw [hpw]; rfl
  have hfn' : fn = reqPendingFees X strat und tr := by
    rw [hfn, hpw']; unfold reqPendingFees reqFees reqInterest; rw [htfv]
  have han' : an = reqAdjustment X strat und tr := by rw [han, hadj']; rfl
  have hnet' : net = reqNet X strat und tr := by
    rw [hnet, hgross]; unfold reqNet reqFees reqInterest; rw [htfv]
  have hS : ((((withJ X e1 c1 r1).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot fn).writeSlot
      IdleCDOEpochVariant.interestForOverUnderPerformance.slot an)) = withJ (reqPreState X strat und tr) e1 c1 r1 := by
    rw [hfn', han']; rfl
  rw [hS, hnet'] at hreq
  cases _r
  exact ⟨withJ (reqPreState X strat und tr) e1 c1 r1, s5, jrnl_withJ _ _ _ _, hreq⟩

/-- Success inversion of the complete original public non-instant CDO request
retains its actual strategy call after the skim/accounting/fee prefix. -/
theorem generated_public_cdo_request_strategy_prefix {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (hnormal : ¬ instantTaken (epochPrelude s strat tok) strat)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    ∃ before after : ContractState,
      Jrnl (reqPreState (epochPrelude s strat tok) strat
        (reqUnderlyings (epochPrelude s strat tok) tr amount) tr) before ∧
      IdleCDOEpochVariant._strategyRequestWithdraw ctx strat
        (reqNet (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr)
        s.sender (reqUnderlyings (epochPrelude s strat tok) tr amount) before = .success () after := by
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
    obtain rfl := hcv'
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
      have ham : am = reqAmount (epochPrelude s cv tok) tr amount := by
        rw [← hgen, hbalv]
        unfold reqAmount
        rw [if_pos hz]
        simp only [trancheBalanceValue_withJ]
        have : (epochPrelude s cv tok).sender = s.sender := hkU.sender_eq
        rw [this]
    on_goal 2 =>
      rw [if_neg hz] at h
      peelu
      obtain ⟨am, hgen⟩ : ∃ am, amount = am := ⟨_, rfl⟩
      rw [hgen] at h
      have ham : am = reqAmount (epochPrelude s cv tok) tr amount := by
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
      have hu0 : u0 = reqUnderlyings (epochPrelude s cv tok) tr amount := by
        rw [hundv, ham]
        simp only [trancheToUnderlyingsValue_withJ, reqUnderlyings]
      peel ie s12 hie
      obtain ⟨hiev, hiet⟩ := isInstantWithdrawEnabled_value hie
      obtain rfl := hiet
      have hthis : (withJ (epochPrelude s cv tok) e1 c1 r1).thisAddress ≠ tr := by
        rw [withJ_thisAddress, hkU.this_eq]; exact hne_tr
      have hsndU : s.sender = (withJ (epochPrelude s cv tok) e1 c1 r1).sender := by
        rw [withJ_sender]; exact hkU.sender_eq.symm
      have hiev' : ie = instantEnabledValue (epochPrelude s cv tok) := by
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
        have hthis' : (withJ (epochPrelude s cv tok) e1 c1 r1).thisAddress ≠ tr := by
          rw [withJ_thisAddress, hkU.this_eq]; exact hne_tr
        have hsndU' : s.sender = (withJ (epochPrelude s cv tok) e1 c1 r1).sender := by
          rw [withJ_sender]; exact hkU.sender_eq.symm
        have hrefU' := href_of_keep href (hkU.trans (keep_withJ _ e1 c1 r1))
        have hcur' : cur = strategyUnscaledAprValue (epochPrelude s cv tok) cv := by
          rw [hcurv]; simp only [strategyUnscaledAprValue_withJ]
        have hlea' : lea = (epochPrelude s cv tok).readSlot lastEpochAprSlot := by
          exact hlea.trans (withJ_readSlot _ _ _ _ _)
        have hdl' : dl = (epochPrelude s cv tok).readSlot instantWithdrawAprDeltaSlot := by
          exact hdl.trans (withJ_readSlot _ _ _ _ _)
        subst ham hu0
        by_cases hgt : lea > thr
        · rw [if_pos hgt] at h
          have hres := reqInstant_success hwU' hthis' hsndU' h
          have hI' : instantTaken (epochPrelude s cv tok) cv := by
            refine ⟨hiev'.symm.trans hI, ?_⟩
            have hg' := hgt
            rw [hlea', hthr, hcur', hdl'] at hg'
            exact hg'
          exact False.elim (hnormal hI')
        · rw [if_neg hgt] at h
          peelu
          have hI' : ¬ instantTaken (epochPrelude s cv tok) cv := by
            intro hh
            apply hgt
            rw [hlea', hthr, hcur', hdl']
            exact hh.2
          obtain ⟨before, after, hb, hcall⟩ :=
            generated_cdo_normal_request_strategy_prefix hrefU' hwU' hthis' hsndU' h
          rw [reqPreState_withJ] at hb
          refine ⟨before, after, hb.of_withJ, ?_⟩
          simpa only [reqNet_withJ, withJ_sender, hkU.sender_eq] using hcall
      · rw [if_neg hI] at h
        peelu
        have hwU' := (hw.of_keep hkU).withJ' (e := e1) (c := c1) (r := r1)
        have hrefU' := href_of_keep href (hkU.trans (keep_withJ _ e1 c1 r1))
        subst ham hu0
        have hI' : ¬ instantTaken (epochPrelude s cv tok) cv := by
          intro hh
          exact hI (hiev'.trans hh.1)
        obtain ⟨before, after, hb, hcall⟩ :=
          generated_cdo_normal_request_strategy_prefix hrefU' hwU' hthis hsndU h
        rw [reqPreState_withJ] at hb
        refine ⟨before, after, hb.of_withJ, ?_⟩
        simpa only [reqNet_withJ, withJ_sender, hkU.sender_eq] using hcall

/-- The public CDO prefix yields the actual successful complete generated
strategy request body, not only its post-state summary. -/
theorem generated_public_cdo_request_strategy_body {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (hnormal : ¬ instantTaken (epochPrelude s strat tok) strat)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    ∃ before inner : ContractState,
      Jrnl (reqPreState (epochPrelude s strat tok) strat
        (reqUnderlyings (epochPrelude s strat tok) tr amount) tr) before ∧
      IdleCreditVault.requestWithdraw ctx
        (reqNet (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr)
        s.sender (reqUnderlyings (epochPrelude s strat tok) tr amount) (before.enterHop before.thisAddress strat) = .success () inner := by
  obtain ⟨before, after, hb, hcall⟩ := generated_public_cdo_request_strategy_prefix href hw hkey hnormal h
  have hthis : before.thisAddress = s.thisAddress := by
    obtain ⟨e, c, r, he⟩ := hb.exists'
    rw [he, withJ_thisAddress, reqPreState_thisAddress]
    exact (epochPrelude_keep hw).this_eq
  have hne : before.thisAddress ≠ strat := by rw [hthis]; exact hw.ne_strat
  unfold IdleCDOEpochVariant._strategyRequestWithdraw at hcall
  obtain ⟨inner, hinner, _⟩ := (hopCall_success hne).mp hcall
  exact ⟨before, inner, hb, hinner⟩

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
