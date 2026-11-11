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
      let adjustmentNext ← Stdlib.Math.addPanic (toInt256 adjustment) __discr.2
      setStorage IdleCDOEpochVariant.interestForOverUnderPerformance (toUint256 adjustmentNext)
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
  obtain ⟨e1a, c1a, r1a, rfl⟩ := hcij.exists'
  subst hciv
  dsimp only at h
  peel tf s2 htf
  obtain ⟨htfv, htff⟩ := totalWithdrawFees_value htf
  obtain ⟨e1, c1, r1, rfl⟩ := ((jrnl_withJ X e1a c1a r1a).trans (frame_jrnl htff)).exists'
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
  rw [totalWithdrawFeesValue_withJ] at htfv
  have hadj' : adj = X.readSlot adjustmentSlot := by
    rw [hadj]
    simp only [adjustmentSlot, pendingWithdrawFeesSlot]
    rw [ContractState.readSlot_writeSlot_other _ (by decide)]
    rfl
  have hpw' : pw = X.readSlot pendingWithdrawFeesSlot := by rw [hpw]; rfl
  have hfn' : fn = reqPendingFees X strat und tr := by
    rw [hfn, hpw']; unfold reqPendingFees reqFees reqInterest; rw [htfv]
  have han' : toUint256 an = reqAdjustment X strat und tr := by rw [han, hadj']; rfl
  have hnet' : net = reqNet X strat und tr := by
    rw [hnet, hgross]; unfold reqNet reqFees reqInterest; rw [htfv]
  have hS : ((((withJ X e1 c1 r1).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot fn).writeSlot
      IdleCDOEpochVariant.interestForOverUnderPerformance.slot (toUint256 an))) = withJ (reqPreState X strat und tr) e1 c1 r1 := by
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

/-- The actual CDO skim/accounting/fee prefix preserves the strategy's
APR0 receipt and rate inputs before entering the strategy call. -/
theorem cdo_request_prefix_apr0_inputs {s before : ContractState}
    {strat tok aa bb tr u : Address} {und : Uint256}
    (hw : CdoWired strat tok aa bb s)
    (hb : Jrnl (reqPreState (epochPrelude s strat tok) strat und tr) before) :
    (∀ offset, (before.enterHop before.thisAddress strat).readMapChain 219 [u.toNat] offset =
      (s.enterHop s.thisAddress strat).readMapChain 219 [u.toNat] offset) ∧
    (∀ e, (before.enterHop before.thisAddress strat).readMapUint 220 e =
      (s.enterHop s.thisAddress strat).readMapUint 220 e) := by
  obtain ⟨ev, ca, re, rfl⟩ := hb.exists'
  have hn : strat.toNat ≠ s.thisAddress.toNat := natne hw.ne_strat.symm
  constructor
  · intro offset
    simp only [ContractState.enterHop_readMapChain, withJ_storageWords]
    unfold reqPreState
    rw [ContractState.storageWords_writeSlot, if_neg (by simp only [beq_iff_eq, reduceCtorEq, not_false_eq_true]),
      ContractState.storageWords_writeSlot, if_neg (by simp only [beq_iff_eq, reduceCtorEq, not_false_eq_true])]
    exact prelude_frame hw (.scoped strat.toNat (.mapChain 219 [u.toNat] offset))
      (by exact hn) (by rfl)
      (by simp only [AccW, reduceCtorEq, or_false, not_false_eq_true])
      (by simp only [SkimW, StorageKey.scoped.injEq, reduceCtorEq, and_false, or_false, not_false_eq_true])
  · intro e
    simp only [ContractState.enterHop_readMapUint, withJ_storageWords]
    unfold reqPreState
    rw [ContractState.storageWords_writeSlot, if_neg (by simp only [beq_iff_eq, reduceCtorEq, not_false_eq_true]),
      ContractState.storageWords_writeSlot, if_neg (by simp only [beq_iff_eq, reduceCtorEq, not_false_eq_true])]
    exact prelude_frame hw (.scoped strat.toNat (.mapUint 220 e))
      (by exact hn) (by rfl)
      (by simp only [AccW, reduceCtorEq, or_false, not_false_eq_true])
      (by simp only [SkimW, StorageKey.scoped.injEq, reduceCtorEq, and_false, or_false, not_false_eq_true])

/-- CDO request preparation leaves parked strategy scalar inputs unchanged. -/
theorem cdo_request_prefix_strategy_slot {s before : ContractState}
    {strat tok aa bb tr : Address} {und : Uint256}
    (hw : CdoWired strat tok aa bb s)
    (hb : Jrnl (reqPreState (epochPrelude s strat tok) strat und tr) before) (n : Nat) :
    (before.enterHop before.thisAddress strat).readSlot n =
      (s.enterHop s.thisAddress strat).readSlot n := by
  obtain ⟨ev, ca, re, rfl⟩ := hb.exists'
  have hn : strat.toNat ≠ s.thisAddress.toNat := natne hw.ne_strat.symm
  simp only [ContractState.enterHop_readSlot, withJ_storageWords]
  unfold reqPreState
  rw [ContractState.storageWords_writeSlot, if_neg (by simp only [beq_iff_eq, reduceCtorEq, not_false_eq_true]),
    ContractState.storageWords_writeSlot, if_neg (by simp only [beq_iff_eq, reduceCtorEq, not_false_eq_true])]
  exact prelude_frame hw (.contractSlot strat.toNat n) hn trivial
    (by simp only [AccW, reduceCtorEq, or_false, not_false_eq_true])
    (by simp only [SkimW, reduceCtorEq, or_false, not_false_eq_true])

/-- Connected original public request body and its receipt, epoch and rate
inputs, all derived from the same successful generated execution. -/
theorem generated_public_cdo_request_strategy_inputs {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr u : Address}
    {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (hnormal : ¬ instantTaken (epochPrelude s strat tok) strat)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    ∃ before inner : ContractState,
      IdleCreditVault.requestWithdraw ctx
        (reqNet (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr)
        s.sender (reqUnderlyings (epochPrelude s strat tok) tr amount)
        (before.enterHop before.thisAddress strat) = .success () inner ∧
      (∀ offset, (before.enterHop before.thisAddress strat).readMapChain 219 [u.toNat] offset =
        (s.enterHop s.thisAddress strat).readMapChain 219 [u.toNat] offset) ∧
      (before.enterHop before.thisAddress strat).readSlot 216 = (s.enterHop s.thisAddress strat).readSlot 216 ∧
      (∀ e, (before.enterHop before.thisAddress strat).readMapUint 220 e =
        (s.enterHop s.thisAddress strat).readMapUint 220 e) := by
  obtain ⟨before, inner, hb, hbody⟩ := generated_public_cdo_request_strategy_body href hw hkey hnormal h
  have hf := cdo_request_prefix_apr0_inputs (u := u) hw hb
  exact ⟨before, inner, hbody, hf.1, cdo_request_prefix_strategy_slot hw hb 216, hf.2⟩

/-- The generated CDO request prefix does not close the running epoch. -/
theorem cdo_request_prefix_endDate {s before : ContractState}
    {strat tok aa bb tr : Address} {und : Uint256}
    (hw : CdoWired strat tok aa bb s)
    (hb : Jrnl (reqPreState (epochPrelude s strat tok) strat und tr) before) :
    before.readSlot 290 = s.readSlot 290 := by
  obtain ⟨ev, ca, re, rfl⟩ := hb.exists'
  simp only [withJ_readSlot]
  unfold reqPreState
  rw [ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide)]
  exact prelude_frame hw (.slot 290) (by exact False.elim) (by trivial)
    (by simp only [AccW, StorageKey.slot.injEq]; decide)
    (by simp only [SkimW, reduceCtorEq, or_false, not_false_eq_true])

/-- Actual implicit settlement inside the original public noninstant CDO
request, with every old-episode input derived from the public boundary. -/
theorem generated_public_cdo_apr0_settlement_prefix {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address}
    {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (hnormal : ¬ instantTaken (epochPrelude s strat tok) strat)
    (hi : (s.enterHop s.thisAddress strat).readSlot 231 ≠ 0)
    (hfinal : (s.enterHop s.thisAddress strat).readSlot 225 = 0)
    (hapr : (s.enterHop s.thisAddress strat).readSlot 217 = 0)
    (hnet : reqNet (epochPrelude s strat tok) strat
      (reqUnderlyings (epochPrelude s strat tok) tr amount) tr ≠ 0)
    (hend : s.readSlot 290 ≠ 0)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    ∃ before settled : ContractState,
      IdleCreditVault._settleApr0 s.sender before = .success () settled ∧
      (∀ offset, before.readMapChain 219 [s.sender.toNat] offset =
        (s.enterHop s.thisAddress strat).readMapChain 219 [s.sender.toNat] offset) ∧
      before.readSlot 216 = (s.enterHop s.thisAddress strat).readSlot 216 ∧
      (∀ e, before.readMapUint 220 e = (s.enterHop s.thisAddress strat).readMapUint 220 e) := by
  obtain ⟨outer, inner, hb, hbody⟩ := generated_public_cdo_request_strategy_body href hw hkey hnormal h
  have hthis : outer.thisAddress = s.thisAddress := by
    obtain ⟨ev, ca, re, he⟩ := hb.exists'
    rw [he, withJ_thisAddress, reqPreState_thisAddress]
    exact (epochPrelude_keep hw).this_eq
  have hs := cdo_request_prefix_strategy_slot hw hb
  have hf := cdo_request_prefix_apr0_inputs (u := s.sender) hw hb
  have he : (outer.enterHop outer.thisAddress strat).storageWords (.contractSlot s.thisAddress.toNat 290) ≠ 0 := by
    have houter : outer.readSlot 290 ≠ 0 := fun hz => hend ((cdo_request_prefix_endDate hw hb).symm.trans hz)
    simpa only [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      hthis, beq_self_eq_true, if_true, ContractState.readSlot, ContractState.storage] using houter
  obtain ⟨before, settled, hsettle, hwords, hepoch, hrates⟩ :=
    generated_strategy_apr0_settlement_prefix href (by exact hw.ne_strat.symm)
      (by exact hthis) (by rw [hs]; exact hi) (by rw [hs]; exact hfinal)
      (by rw [hs]; exact hapr) hnet he hbody
  exact ⟨before, settled, hsettle, fun o => (hwords o).trans (hf.1 o),
    hepoch.trans (hs 216), fun e => (hrates e).trans (hf.2 e)⟩

/-- Original-stop allocation at the actual implicit settlement inside a public
CDO request after included public history. Endpoint transport remains separate. -/
theorem public_stop_epoch_history_public_cdo_request_settlement
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256}
    {s t q requested : ContractState} {amount result : Uint256} {tr : Address}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hpos : 0 < ((strategyView s).readSlot 218).val)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hp : principal (strategyView s) q.sender ≠ 0)
    (hstamp : requestEpoch (strategyView s) q.sender = epoch (strategyView s))
    (hstop : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t)
    (hhistory : PublicApr0EpochHistory q.sender t q)
    (hiq : InvInterface.InvFacts q)
    (hrefq : RefinesPareto ctx q.thisAddress (strategyOf q) (tokenOf q))
    (hkey : q.readAddrSlot keyringSlot = zeroAddress)
    (hnormal : ¬ instantTaken (epochPrelude q (strategyOf q) (tokenOf q)) (strategyOf q))
    (hfinal : (strategyView q).readSlot 225 = 0)
    (hapr : (strategyView q).readSlot 217 = 0)
    (hnet : reqNet (epochPrelude q (strategyOf q) (tokenOf q)) (strategyOf q)
      (reqUnderlyings (epochPrelude q (strategyOf q) (tokenOf q)) tr amount) tr ≠ 0)
    (hend : q.readSlot 290 ≠ 0)
    (hrequest : IdleCDOEpochVariant.requestWithdraw ctx amount tr q = .success result requested) :
    ∃ (before settled v z : ContractState),
      IdleCreditVault._settleApr0 q.sender before = .success () settled ∧
      Jrnl (skimState s (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
        (principal (strategyView s) q.sender).val
        ((settledPrincipal settled q.sender).val - (settledPrincipal before q.sender).val)
        ((settledInterest settled q.sender).val - (settledInterest before q.sender).val)
        ((principal (strategyView s) q.sender).val *
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).1.val /
          epochPrincipalSum (strategyView s) (epoch (strategyView s))) ∧
      principal settled q.sender = 0 ∧ requestEpoch settled q.sender = 0 := by
  obtain ⟨before, settled, hsettle, hw, he, hr⟩ := generated_public_cdo_apr0_settlement_prefix
    hrefq hiq.deployment.cdo hkey hnormal hiq.recovery_initialized hfinal hapr hnet hend hrequest
  obtain ⟨v, z, hv, hp, hspec, hclear⟩ := public_stop_epoch_history_word_settlement
    hi hInterest hn hf href hpos hM hnd hp hstamp hstop hhistory hw he hr hsettle
  exact ⟨before, settled, v, z, hsettle, hv, hp, hspec, hclear⟩

/-- Pure summary of the actual generated strategy request retains old settled
credits through balance, pending and stamp updates in normal APR0 mode. -/
theorem strategy_withdraw_state_apr0_credit (s : ContractState) (amount burn : Uint256)
    (u : Address) (endDate : Uint256)
    (hi : s.readSlot 231 ≠ 0) (hfinal : s.readSlot 225 = 0)
    (hapr : s.readSlot 217 = 0) (hamount : amount ≠ 0) (hend : endDate ≠ 0) :
    settledPrincipal (strategyWithdrawState s amount u burn endDate) u =
      settledPrincipal (apr0SettledState s u) u ∧
    settledInterest (strategyWithdrawState s amount u burn endDate) u =
      settledInterest (apr0SettledState s u) u := by
  have hinit : requestInitializedState s = s := by simp [requestInitializedState, hi]
  have hstate : strategyWithdrawState s amount u burn endDate =
      apr0RequestState (mapState ((strategyMoveState s burn amount u).writeSlot 211
        (EVM.Uint256.add (s.readSlot 211) amount)) 215 u (s.readSlot 216)) amount u := by
    simp [strategyWithdrawState, hinit, hamount, hfinal, normalWithdrawState, hapr, hend]
  rw [hstate]
  have hcredit := apr0_request_settled_words
    (mapState ((strategyMoveState s burn amount u).writeSlot 211
      (EVM.Uint256.add (s.readSlot 211) amount)) 215 u (s.readSlot 216)) amount u
  have hmove := moved_request_settlement_credit s amount burn u endDate
  simp only [hend, beq_iff_eq, if_false] at hmove
  exact ⟨hcredit.1.trans hmove.1, hcredit.2.trans hmove.2⟩

/-- The CDO tranche burn and split update preserve the strategy's settled
credit words produced by the normal request hop. -/
theorem cdo_normal_request_settled_word (X : ContractState) (strat tr : Address)
    (amt und : Uint256) (offset : Nat) (hoff : offset = 2 ∨ offset = 3)
    (hne : X.thisAddress ≠ strat)
    (hi : ((reqPreState X strat und tr).enterHop X.thisAddress strat).readSlot 231 ≠ 0)
    (hfinal : ((reqPreState X strat und tr).enterHop X.thisAddress strat).readSlot 225 = 0)
    (hapr : ((reqPreState X strat und tr).enterHop X.thisAddress strat).readSlot 217 = 0)
    (hnet : reqNet X strat und tr ≠ 0)
    (hend : (reqPreState X strat und tr).readSlot 290 ≠ 0) :
    (reqNormalState X strat amt und tr).storageWords
      (.scoped strat.toNat (.mapChain 219 [X.sender.toNat] offset)) =
    (apr0SettledState ((reqPreState X strat und tr).enterHop X.thisAddress strat) X.sender).readMapChain
      219 [X.sender.toNat] offset := by
  let P := reqPreState X strat und tr
  let F := fun w : ContractState => strategyWithdrawState w (reqNet X strat und tr) X.sender und
    (w.storageWords (.contractSlot X.thisAddress.toNat 290))
  have hn : strat.toNat ≠ X.thisAddress.toNat := natne hne.symm
  have hhop : (hopEffect P strat F).storageWords (.scoped strat.toNat (.mapChain 219 [X.sender.toNat] offset)) =
      (F (P.enterHop P.thisAddress strat)).readMapChain 219 [X.sender.toNat] offset := by
    unfold hopEffect
    rw [withJ_storageWords, exit_sw _ _ _ _ _ (by intro _; rfl)]
    simp only [toInner, if_pos rfl]
    rfl
  have hEnd : (P.enterHop P.thisAddress strat).storageWords (.contractSlot X.thisAddress.toNat 290) ≠ 0 := by
    simpa only [P, reqPreState_thisAddress, ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, beq_self_eq_true, if_true, ContractState.readSlot, ContractState.storage] using hend
  have hcredit := strategy_withdraw_state_apr0_credit (P.enterHop P.thisAddress strat)
    (reqNet X strat und tr) und X.sender
    ((P.enterHop P.thisAddress strat).storageWords (.contractSlot X.thisAddress.toNat 290)) hi hfinal hapr hnet hEnd
  unfold reqNormalState
  rw [withdrawOps_frame _ _ _ _ _ (by simpa only [hopEffect_thisAddress, reqPreState_thisAddress, OwnAlias] using hn)
    (by rfl) (by simp only [reduceCtorEq, StorageKey.scoped.injEq, and_false, or_false, not_false_eq_true])]
  rw [hhop]
  rcases hoff with rfl | rfl
  · exact hcredit.1
  · exact hcredit.2

set_option maxHeartbeats 200000 in
/-- Final generated public CDO request retains each old settled-credit word. -/
theorem public_cdo_apr0_request_credit_word {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address} {amount result : Uint256}
    (hw : CdoWired strat tok aa bb s) (href : RefinesPareto ctx s.thisAddress strat tok)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (hnormal : ¬ instantTaken (epochPrelude s strat tok) strat)
    (hi : (s.enterHop s.thisAddress strat).readSlot 231 ≠ 0)
    (hfinal : (s.enterHop s.thisAddress strat).readSlot 225 = 0)
    (hapr : (s.enterHop s.thisAddress strat).readSlot 217 = 0)
    (hnet : reqNet (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr ≠ 0)
    (hend : s.readSlot 290 ≠ 0)
    (hrequest : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success result t)
    (o : Nat) (ho : o = 2 ∨ o = 3) :
    t.storageWords (.scoped strat.toNat (.mapChain 219 [s.sender.toNat] o)) =
      (apr0SettledState (s.enterHop s.thisAddress strat) s.sender).readMapChain 219 [s.sender.toNat] o := by
  let X := epochPrelude s strat tok
  let und := reqUnderlyings X tr amount
  let P := reqPreState X strat und tr
  have hb : Jrnl P P := Jrnl.refl _
  have hs := cdo_request_prefix_strategy_slot hw hb
  have hf := cdo_request_prefix_apr0_inputs (u := s.sender) hw hb
  have hX := epochPrelude_keep hw
  have hpx : P.thisAddress = X.thisAddress := reqPreState_thisAddress X strat und tr
  have hinit : (P.enterHop X.thisAddress strat).readSlot 231 ≠ 0 := by
    rw [← hpx, hs]; exact hi
  have hfin : (P.enterHop X.thisAddress strat).readSlot 225 = 0 := by
    rw [← hpx, hs]; exact hfinal
  have hap : (P.enterHop X.thisAddress strat).readSlot 217 = 0 := by
    rw [← hpx, hs]; exact hapr
  have hE : P.readSlot 290 ≠ 0 := fun hz => hend ((cdo_request_prefix_endDate hw hb).symm.trans hz)
  have hn : X.thisAddress ≠ strat := by rw [hX.this_eq]; exact hw.ne_strat
  have hword := cdo_normal_request_settled_word X strat tr (reqAmount X tr amount) und o ho hn hinit hfin hap hnet hE
  have hc := settlement_credit_of_words hf.1 (hs 216) hf.2
  rw [hpx] at hc
  obtain ⟨_, _, _, hj, _⟩ := cdo_requestWithdraw_success href hw hkey hrequest
  obtain ⟨ev, ca, re, ht⟩ := hj.exists'
  rw [ht, withJ_storageWords]
  simp only [requestWithdrawState, hnormal, if_false]
  have hsender : X.sender = s.sender := hX.sender_eq
  rw [hsender] at hword
  refine hword.trans ?_
  rcases ho with rfl | rfl
  · exact hc.1
  · exact hc.2

/-- Original stop actual allocation bounds settled-credit deltas at the final
public CDO request endpoint after included public history. -/
theorem public_stop_epoch_history_public_cdo_request_credit
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256}
    {s t q requested : ContractState} {amount result : Uint256} {tr : Address}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hpos : 0 < ((strategyView s).readSlot 218).val)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hp : principal (strategyView s) q.sender ≠ 0)
    (hstamp : requestEpoch (strategyView s) q.sender = epoch (strategyView s))
    (hstop : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t)
    (hhistory : PublicApr0EpochHistory q.sender t q)
    (hiq : InvInterface.InvFacts q)
    (hrefq : RefinesPareto ctx q.thisAddress (strategyOf q) (tokenOf q))
    (hkey : q.readAddrSlot keyringSlot = zeroAddress)
    (hnormal : ¬ instantTaken (epochPrelude q (strategyOf q) (tokenOf q)) (strategyOf q))
    (hfinal : (strategyView q).readSlot 225 = 0)
    (hapr : (strategyView q).readSlot 217 = 0)
    (hnet : reqNet (epochPrelude q (strategyOf q) (tokenOf q)) (strategyOf q)
      (reqUnderlyings (epochPrelude q (strategyOf q) (tokenOf q)) tr amount) tr ≠ 0)
    (hend : q.readSlot 290 ≠ 0)
    (hrequest : IdleCDOEpochVariant.requestWithdraw ctx amount tr q = .success result requested) :
    ∃ (v z : ContractState),
      Jrnl (skimState s (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
        (principal (strategyView s) q.sender).val
        ((settledPrincipal (requested.enterHop requested.thisAddress (strategyOf q)) q.sender).val - (settledPrincipal (strategyView q) q.sender).val)
        ((settledInterest (requested.enterHop requested.thisAddress (strategyOf q)) q.sender).val - (settledInterest (strategyView q) q.sender).val)
        ((principal (strategyView s) q.sender).val *
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).1.val /
          epochPrincipalSum (strategyView s) (epoch (strategyView s))) := by
  obtain ⟨before, settled, hsettle, hw, he, hr⟩ := generated_public_cdo_apr0_settlement_prefix
    hrefq hiq.deployment.cdo hkey hnormal hiq.recovery_initialized hfinal hapr hnet hend hrequest
  obtain ⟨v, z, hv, hprepare, hspec, _⟩ := public_stop_epoch_history_word_settlement
    hi hInterest hn hf href hpos hM hnd hp hstamp hstop hhistory hw he hr hsettle
  have hc := settlement_credit_of_words hw he hr
  have hstate := settleApr0_success q.sender hsettle
  have hword := public_cdo_apr0_request_credit_word hiq.deployment.cdo hrefq hkey hnormal
    hiq.recovery_initialized hfinal hapr hnet hend hrequest
  have hpcredit : settledPrincipal (requested.enterHop requested.thisAddress (strategyOf q)) q.sender =
      settledPrincipal settled q.sender := by
    rw [hstate]
    exact (hword 2 (Or.inl rfl)).trans hc.1.symm
  have hicredit : settledInterest (requested.enterHop requested.thisAddress (strategyOf q)) q.sender =
      settledInterest settled q.sender := by
    rw [hstate]
    exact (hword 3 (Or.inr rfl)).trans hc.2.symm
  exact ⟨v, z, hv, hprepare, by
    simpa only [hpcredit, hicredit, show settledPrincipal before q.sender =
      settledPrincipal (strategyView q) q.sender from hw 2, show settledInterest before q.sender =
      settledInterest (strategyView q) q.sender from hw 3] using hspec⟩

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
