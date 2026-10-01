import ParetoCreditVault.Audit.Verity.Source.KeyringGate
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochDeposit
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochFrame

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace ParetoCreditVault.Audit.Verity.Source.Keyring
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Common.Exec

theorem cdo_requestWithdraw_success (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : Cdo.IdleCDOEpochVariantKeyring.requestWithdraw (context base allowed fails) amount tr s = .success v t) :
    (s.readAddrSlot keyringSlot = zeroAddress ∨
      allowed (s.readSlot Cdo.IdleCDOEpochVariantKeyring.keyringPolicyId.slot).val s.sender = true) ∧
    (tr = aa ∨ tr = bb) ∧ withdrawAllowed s tr ∧
    v = requestWithdrawReturn s strat tok tr amount ∧
    Jrnl (requestWithdrawState s strat tok tr amount) t ∧
    (¬ instantTaken (epochPrelude s strat tok) strat →
      reqAdjustmentChecked (epochPrelude s strat tok) strat
        (reqUnderlyings (epochPrelude s strat tok) tr amount) tr) := by
  let ctx := context base allowed fails
  have href := context_refines href allowed fails
  unfold Cdo.IdleCDOEpochVariantKeyring.requestWithdraw at h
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
      have hc0 : tr = s.readAddrSlot IdleCDOEpochVariant.AATranche.slot := by simpa [hadr, Cdo.IdleCDOEpochVariantKeyring.AATranche, IdleCDOEpochVariant.AATranche] using hT
      have hc : tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot := hc0
      rw [if_pos hc]
      simpa [hlA, allowAAWithdrawRequestSlot, Cdo.IdleCDOEpochVariantKeyring.allowAAWithdrawRequest, IdleCDOEpochVariant.allowAAWithdrawRequest] using hb
  on_goal 2 =>
    rw [if_neg hT] at h
    peel _y s5 hy
    obtain ⟨hb, hs5⟩ := checkNotAllowed_success hy
    obtain rfl := hs5.symm
    have hg : withdrawAllowed s tr := by
      unfold withdrawAllowed
      have hc0 : ¬ tr = s.readAddrSlot IdleCDOEpochVariant.AATranche.slot := by simpa [hadr, Cdo.IdleCDOEpochVariantKeyring.AATranche, IdleCDOEpochVariant.AATranche] using hT
      have hc : ¬ tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot := hc0
      rw [if_neg hc]
      simpa [hlB, allowBBWithdrawRequestSlot, Cdo.IdleCDOEpochVariantKeyring.allowBBWithdrawRequest, IdleCDOEpochVariant.allowBBWithdrawRequest] using hb
  all_goals
    peel snd s6 hsnd
    obtain ⟨rfl, hs6⟩ := msgSender_inv hsnd
    obtain rfl := hs6.symm
    peel al s7 hal
    obtain ⟨ha, hf⟩ := wallet_success base allowed fails s.sender hal
    obtain ⟨cg, rg, rfl⟩ := hf
    have ht : al = true := by
      cases he : al
      · rw [he, if_neg (by decide)] at h
        peel err se herr
        exact absurd herr revertCustomError_not_success
      · rfl
    have hallowed : s.readAddrSlot keyringSlot = zeroAddress ∨
        allowed (s.readSlot Cdo.IdleCDOEpochVariantKeyring.keyringPolicyId.slot).val s.sender = true := by
      by_cases hk : s.readAddrSlot keyringSlot = zeroAddress
      · exact Or.inl hk
      · right
        have hk' : s.readAddrSlot Cdo.IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
          simpa only [keyringSlot, Cdo.IdleCDOEpochVariantKeyring.keyring, IdleCDOEpochVariant.keyring] using hk
        rw [if_neg hk'] at ha
        exact ha.symm.trans ht
    rw [ht, if_pos rfl] at h
    peelu
    refine ⟨hallowed, ?_⟩
    peel _sk s8 hskim
    have hJs := skim_success (s := withCallsRd s cg rg) href (hw.withJ' (e := s.events) (c := cg) (r := rg)) hskim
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
          have hs2 := hres.2
          rw [reqInstantState_withJ] at hs2
          refine ⟨htr, hg, ?_, ?_, fun hh => absurd hI' hh⟩
          · unfold requestWithdrawReturn; dsimp only; rw [if_pos hI']; exact hres.1
          · unfold requestWithdrawState; dsimp only; rw [if_pos hI']; exact hs2.of_withJ
        · rw [if_neg hgt] at h
          peelu
          have hres := reqNormal_success hrefU' hwU' hthis' hsndU' h
          have hI' : ¬ instantTaken (epochPrelude s cv tok) cv := by
            intro hh
            apply hgt
            rw [hlea', hthr, hcur', hdl']
            exact hh.2
          have hs2 := hres.2.1
          rw [reqNormalState_withJ] at hs2
          refine ⟨htr, hg, ?_, ?_, fun _ => ?_⟩
          · unfold requestWithdrawReturn; dsimp only; rw [if_neg hI']
            rw [hres.1]; simp only [reqNet_withJ]
          · unfold requestWithdrawState; dsimp only; rw [if_neg hI']; exact hs2.of_withJ
          · have := hres.2.2
            simp only [reqAdjustmentChecked_withJ] at this
            exact this
      · rw [if_neg hI] at h
        peelu
        have hwU' := (hw.of_keep hkU).withJ' (e := e1) (c := c1) (r := r1)
        have hrefU' := href_of_keep href (hkU.trans (keep_withJ _ e1 c1 r1))
        subst ham hu0
        have hres := reqNormal_success hrefU' hwU' hthis hsndU h
        have hI' : ¬ instantTaken (epochPrelude s cv tok) cv := by
          intro hh
          exact hI (hiev'.trans hh.1)
        have hs2 := hres.2.1
        rw [reqNormalState_withJ] at hs2
        refine ⟨htr, hg, ?_, ?_, fun _ => ?_⟩
        · unfold requestWithdrawReturn; dsimp only; rw [if_neg hI']
          rw [hres.1]; simp only [reqNet_withJ]
        · unfold requestWithdrawState; dsimp only; rw [if_neg hI']; exact hs2.of_withJ
        · have := hres.2.2
          simp only [reqAdjustmentChecked_withJ] at this
          exact this

theorem cdo_requestWithdraw_success_zero (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : Cdo.IdleCDOEpochVariantKeyring.requestWithdraw (context base allowed fails) amount tr s = .success v t) :
    (tr = aa ∨ tr = bb) ∧ withdrawAllowed s tr ∧
    v = requestWithdrawReturn s strat tok tr amount ∧
    Jrnl (requestWithdrawState s strat tok tr amount) t ∧
    (¬ instantTaken (epochPrelude s strat tok) strat →
      reqAdjustmentChecked (epochPrelude s strat tok) strat
        (reqUnderlyings (epochPrelude s strat tok) tr amount) tr) :=
  (cdo_requestWithdraw_success base allowed fails href hw h).2

theorem cdo_requestWithdraw_frame (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : Cdo.IdleCDOEpochVariantKeyring.requestWithdraw (context base allowed fails) amount tr s = .success v t) :
    ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ RequestW s strat tok tr k →
      t.storageWords k = s.storageWords k := by
  intro k hk hwf hn
  rw [(cdo_requestWithdraw_success base allowed fails href hw h).2.2.2.2.1.sw]
  exact requestWithdrawState_frame amount hw k hk hwf hn

end ParetoCreditVault.Audit.Verity.Source.Keyring
