import ParetoCreditVault.Audit.Verity.Source.Price1Proof
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochDepositEntry
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochFunds
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochLifecycleScope
import ParetoCreditVault.Audit.Verity.Source.Interest1Start

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem epochDeposit_price_factors {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (htr : s.thisAddress ≠ tr) (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant._deposit ctx amount tr s = .success v t) :
    s.readSlot pausedSlot = 0 ∧ v = epochDepositReturn s strat tok tr amount ∧
      Jrnl (epochDepositState s strat tok tr amount) t ∧
      (amount = 0 ∨ ∃ e c r b u,
        IdleCDOEpochVariant._updateAccounting ctx (withJ (skimState s tok) e c r) = .success b u ∧
        t.readSlot priceAASlot = u.readSlot priceAASlot) := by
  unfold IdleCDOEpochVariant._deposit at h
  rw [if_pos rfl] at h
  peel p sp hp
  obtain ⟨hpv, hs⟩ := getStorage_inv hp
  obtain rfl := hs.symm
  peel _r sr hr
  obtain ⟨hreq, hs2⟩ := require_inv hr
  obtain rfl := hs2.symm
  clear hr hp
  dsimp only at h
  have hp0 : s.readSlot pausedSlot = 0 := by
    have h' := hreq
    rw [hpv] at h'
    exact (by simpa using h' : s.readSlot IdleCDOEpochVariant._paused.slot = 0)
  peel snd s2 hsnd
  obtain ⟨rfl, hs3⟩ := msgSender_inv hsnd
  obtain rfl := hs3.symm
  gaddrK kr hkr
  have hkr' : kr = zeroAddress := hkr.trans hkey
  subst hkr'
  rw [if_pos (by simp)] at h
  peelu
  gaddrK fr hfr
  gaddrK tk htk
  have e : tk = tok := htk.trans hw.tok_eq
  obtain rfl := e.symm
  peel donated s3 hdon
  obtain ⟨hdv, c1, r1, rfl⟩ := accounting_tokenBalance_value href hw.ne_tok hdon
  peel _t s4 htu
  have hx := transferUnderlyings_success (ctx := ctx) (s := withCallsRd s c1 r1) (dst := fr) (amount := donated)
    (fun e => hw.ne_tok (e.trans hw.tok_eq)) htu
  have e2 : withCallsRd s c1 r1 = withJ s s.events c1 r1 := rfl
  rw [e2, underlyingsToState_withJ] at hx
  have hsk : Jrnl (skimState s tok) s4 := by
    subst hfr hdv
    exact hx.of_withJ
  obtain ⟨e0, c0, r0, rfl⟩ := hsk.exists'
  have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := fun e =>
    hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
  have hkS : AddrKeep s (skimState s tok) := keep_underlyingsTo s _ _ hAB
  have hwS := (hw.of_keep hkS).withJ' (e := e0) (c := c0) (r := r0)
  have hrefS := href_of_keep href (hkS.trans (keep_withJ _ e0 c0 r0))
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨hv, ht⟩ := pure_success.mp h
    subst hv
    refine ⟨hp0, ?_, ?_⟩
    · unfold epochDepositReturn; rw [if_pos hz]
    · constructor
      · unfold epochDepositState; rw [if_pos hz, ← ht]; exact jrnl_withJ _ _ _ _
      · exact Or.inl (beq_iff_eq.mp hz)
  · rw [if_neg hz] at h
    peelu
    peel _gd s9 hgd
    obtain ⟨e1, c1', r1', rfl⟩ := (frame_jrnl (guarded_frame hrefS hwS hgd)).of_withJ.exists'
    have hwS1 := (hw.of_keep hkS).withJ' (e := e1) (c := c1') (r := r1')
    have hrefS1 := href_of_keep href (hkS.trans (keep_withJ _ e1 c1' r1'))
    peel acc s10 hacc
    have hacc0 := hacc
    obtain ⟨-, -, hJu⟩ := epochUpdateAccounting_success (cdo := s.thisAddress) href hwS1.ne_strat hwS1.ne_tok
      hwS1.strat_ne_tok hwS1.stratTok_eq hwS1.tok_eq hacc
    rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hJu
    have hJu' : Jrnl (epochPrelude s strat tok) s10 := hJu.of_withJ
    have hpriceU : s10.readSlot priceAASlot = (epochPrelude s strat tok).readSlot priceAASlot := congrArg (fun w => w (.slot priceAASlot)) hJu'.sw
    have factor : ∃ e c r b u, IdleCDOEpochVariant._updateAccounting ctx (withJ (skimState s tok) e c r) = .success b u ∧
        u.readSlot priceAASlot = (epochPrelude s strat tok).readSlot priceAASlot :=
      ⟨e1,c1',r1',acc,s10,hacc0,hpriceU⟩
    obtain ⟨e2', c2, r2, rfl⟩ := hJu'.exists'
    have hkU : AddrKeep s (epochPrelude s strat tok) := epochPrelude_keep hw
    have hwU := (hw.of_keep hkU).withJ' (e := e2') (c := c2) (r := r2)
    have hrefU := href_of_keep href (hkU.trans (keep_withJ _ e2' c2 r2))
    have hsndU : (withJ (epochPrelude s strat tok) e2' c2 r2).sender = s.sender := hkU.sender_eq
    have hthisU : (withJ (epochPrelude s strat tok) e2' c2 r2).thisAddress = s.thisAddress := hkU.this_eq
    obtain ⟨hmin, hJc⟩ := epochDepositTail_success (ctx := ctx) (tr := tr) (tk := tok) (snd := s.sender)
      hrefU hwU (fun e => htr (hthisU.symm.trans e)) hsndU.symm hwU.tok_eq.symm h
    rw [depositCore_withJ] at hJc
    rw [hsndU] at hmin hJc
    simp only [depositMinted_withJ] at hmin
    refine ⟨hp0, ?_, ?_⟩
    · unfold epochDepositReturn; rw [if_neg hz]; exact hmin
    · unfold epochDepositState; rw [if_neg hz]; refine ⟨hJc.of_withJ, Or.inr ?_⟩
      obtain ⟨e,c,r,b,u,ha,hp⟩ := factor
      refine ⟨e,c,r,b,u,ha,?_⟩
      have hsend : (epochPrelude s strat tok).sender = s.sender := hkU.sender_eq
      rw [readSlot_eq_sw,hJc.of_withJ.sw, ← hsend,
        depositCore_relU amount (hw.of_keep hkU) (by rw [hkU.this_eq]; exact htr)
          (.slot priceAASlot) (by simp [OwnAlias]) (by simp [WfKey]) (by simp [DepositCoreW]; decide),
        ← readSlot_eq_sw, ← hp]


theorem cdo_requestWithdraw_price_factors {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    ∃ e c r b u,
      IdleCDOEpochVariant._updateAccounting ctx (withJ (skimState s tok) e c r) = .success b u ∧
      t.readSlot priceAASlot = u.readSlot priceAASlot := by
  have finish (hf : ∃ e c r b u, IdleCDOEpochVariant._updateAccounting ctx
      (withJ (skimState s tok) e c r) = .success b u ∧
      u.readSlot priceAASlot = (epochPrelude s strat tok).readSlot priceAASlot)
      (hj : Jrnl (requestWithdrawState s strat tok tr amount) t) :
      ∃ e c r b u, IdleCDOEpochVariant._updateAccounting ctx (withJ (skimState s tok) e c r) = .success b u ∧
        t.readSlot priceAASlot = u.readSlot priceAASlot := by
    obtain ⟨e,c,r,b,u,ha,hp⟩ := hf
    refine ⟨e,c,r,b,u,ha,?_⟩
    rw [readSlot_eq_sw,hj.sw,
      requestWithdrawState_relU (tr := tr) amount hw (.slot priceAASlot)
        (by simp [OwnAlias]) (by simp [WfKey]) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simp [BurnW]) (by simp [StratReqW]), ← readSlot_eq_sw, ← hp]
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
    have hacc0 := hacc
    obtain ⟨-, -, hJu⟩ := epochUpdateAccounting_success (cdo := s.thisAddress) href hw1.ne_strat hw1.ne_tok
      hw1.strat_ne_tok hw1.stratTok_eq hw1.tok_eq hacc
    rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hJu
    have hJu' : Jrnl (epochPrelude s strat tok) s9 := hJu.of_withJ
    have hpriceU : s9.readSlot priceAASlot = (epochPrelude s strat tok).readSlot priceAASlot :=
      congrArg (fun w => w (.slot priceAASlot)) hJu'.sw
    have factor : ∃ e c r b u, IdleCDOEpochVariant._updateAccounting ctx (withJ (skimState s tok) e c r) = .success b u ∧
        u.readSlot priceAASlot = (epochPrelude s strat tok).readSlot priceAASlot :=
      ⟨e0,c0,r0,acc,s9,hacc0,hpriceU⟩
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
          apply finish factor
          unfold requestWithdrawState; dsimp only; rw [if_pos hI']; exact hs2.of_withJ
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
          apply finish factor
          unfold requestWithdrawState; dsimp only; rw [if_neg hI']; exact hs2.of_withJ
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
        apply finish factor
        unfold requestWithdrawState; dsimp only; rw [if_neg hI']; exact hs2.of_withJ


theorem price_cdo_of_eq {strat tok : Address} {keep : Nat → Prop} {α : Type} {c : Contract α}
    (h : Hoare Interest1Start.eqFrm c) : Hoare (StepsCdo.cdoFrm strat tok keep) c := by
  intro s v t hi hs
  have hh := (h s v t trivial hs).1
  exact StepsCdo.cdo_storage_eq hi hh.1 hh.2

theorem cdo_hop_strategy_slot {strat tok a : Address} {keep : Nat → Prop} {α : Type} {body : Contract α}
    (hb : ∀ x, Hoare (StepsStrategy.stratFrm x) body)
    (ha : ∃ s, (StepsCdo.cdoFrm strat tok keep).I s ∧ a = s.readAddrSlot StepsCdo.strategySlot) :
    Hoare (StepsCdo.cdoFrm strat tok keep) (Contract.hopCall a body) := by
  obtain ⟨s0, hI0, rfl⟩ := ha
  rw [hI0.strat_eq]
  exact StepsCdo.cdo_hop_strategy hb

theorem startEpoch_price_factors {ctx : Contracts.ExecutableCallContext} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (Invariant.strategyOf s) (Invariant.tokenOf s))
    (hw : Invariant.DeploymentWiring s)
    (h : IdleCDOEpochVariant.startEpoch ctx s = .success () t) :
    ∃ e c r b u,
      IdleCDOEpochVariant._updateAccounting ctx (withJ (skimState s (Invariant.tokenOf s)) e c r) = .success b u ∧
      t.readSlot priceAASlot = u.readSlot priceAASlot := by
  unfold IdleCDOEpochVariant.startEpoch at h
  peel auth s1 hauth
  have hI1 := (_checkOnlyOwnerOrManager_frame _ _ Invariant.lifecycleKeep s auth s1
    (Invariant.deployment_cdoFrm hw _) hauth).2
  obtain ⟨rd, rfl⟩ := stopEpoch_authorize_state s s1 (by cases auth; exact hauth)
  peel ed s2 h2
  obtain ⟨rfl, hs⟩ := getStorage_inv h2; subst s2
  peel df s3 h3
  obtain ⟨rfl, hs⟩ := getStorage_inv h3; subst s3
  split at h
  · peel u s4 h4
    exact absurd h4 revertCustomError_not_success
  peel now s4 h4
  obtain ⟨rfl, hs⟩ := blockTimestamp_inv h4; subst s4
  peel ee s5 h5
  obtain ⟨rfl, hs⟩ := getStorage_inv h5; subst s5
  peel bp s6 h6
  obtain ⟨rfl, hs⟩ := getStorage_inv h6; subst s6
  peel be s7 h7
  obtain ⟨_, hs⟩ := addU_success.mp h7; subst s7
  peel guard s8 h8
  obtain ⟨_, hs⟩ := Interest1Start.checkNotAllowed_inv h8; subst s8
  repeat peelu
  peel mode s9 h9
  rw [stopEpoch_mode_success { s with returndata := rd } hw.programmable_zero] at h9
  cases h9
  peel sk s10 hsk
  have hs := skim_success href (hw.cdo.withJ' (e := s.events) (c := s.calls) (r := rd)) hsk
  rw [skimState_withJ] at hs
  have hI10 := (_skimDonatedAssets_frame _ _ Invariant.lifecycleKeep ctx _ _ _ hI1 hsk).2
  peel b u hacc
  have hIu := (Invariant.cdo_inner_accounting_epoch_frame _ _ ctx _ _ _ hI10 hacc).2
  obtain ⟨e,c,r,he⟩ := hs.of_withJ.exists'
  refine ⟨e,c,r,b,u,by rw [← he]; exact hacc,?_⟩
  have finish {tail : Contract Unit} (ht : tail u = .success () t)
      (hf : Hoare (StepsCdo.cdoFrm (Invariant.strategyOf s) (Invariant.tokenOf s)
        (fun n => n = priceAASlot)) tail) : t.readSlot priceAASlot = u.readSlot priceAASlot :=
    (Hoare.apply' hf hIu ht).1.keep_eq _ (Or.inl rfl)
  refine finish h ?_
  simp only [IdleCDOEpochVariant._strategyTotEpochDeposits,
    IdleCDOEpochVariant._strategySendInterestAndDeposits, IdleCDOEpochVariant._pendingInstant,
    IdleCDOEpochVariant._strategyPendingInstantWithdraws,IdleCDOEpochVariant._contractTokenBalance,
    IdleCDOEpochVariant._strategyPendingWithdraws, IdleCDOEpochVariant._strategyCollectInstantWithdrawFunds,
    IdleCDOEpochVariant._transferUnderlyings, IdleCDOEpochVariant._safeTransfer,
    IdleCDOEpochVariant._strategyReserveDefaultRecovery,IdleCDOEpochVariant.sendFundsToBorrower,
    IdleCDOEpochVariant._borrower, IdleCDOEpochVariant._strategyBorrower,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._handleBorrowerDefault,
    IdleCDOEpochVariant.paused,IdleCDOEpochVariant._pause,IdleCDOEpochVariant._msgSender,
    IdleCDOEpochVariant._startEpochProgrammableBorrower]
  repeat' (first
    | exact price_cdo_of_eq (Interest1Start.getContractValue_eq ctx)
    | (intro s v t hi h
       have hh := Interest1Start.calcInterest_inv (by rw [hi.strat_eq]; exact hi.this_ne_strat) h
       rw [hh.1]
       exact StepsCdo.cdo_storage_eq hi rfl rfl)
    | exact StepsCdo.cdo_hop_strategy (fun x => StepsStrategy.sendInterestAndDeposits_frame x _ _)
    | exact StepsCdo.cdo_hop_strategy (fun x => StepsStrategy.collectInstantWithdrawFunds_frame x _ _)
    | exact StepsCdo.cdo_hop_strategy (fun x => StepsStrategy.reserveDefaultRecovery_frame x _)
    | exact cdo_hop_strategy_slot (fun x => StepsStrategy.sendInterestAndDeposits_frame x _ _) ‹_›
    | exact cdo_hop_strategy_slot (fun x => StepsStrategy.collectInstantWithdrawFunds_frame x _ _) ‹_›
    | exact cdo_hop_strategy_slot (fun x => StepsStrategy.reserveDefaultRecovery_frame x _) ‹_›
    | exact StepsCdo.cdo_hop_token (StepsStrategy.erc20_transfer_mapOnly _ _) ‹_›
    | (refine StepsCdo.bind_pb0 ?_; simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte])
    | refine Hoare.tryWith' ?_ (fun _ => ?_) (fun _ => ?_)
    | refine StepsCdo.cdo_selfCall ?_
    | exact StepsCdo.cdo_writeSlot _ _ (by decide) (by decide)
    | exact StepsCdo.cdo_withEvent
    | exact StepsCdo.cdo_withCallsRd
    | exact StepsCdo.cdo_viewRet
    | exact Hoare.stateless (fun _ _ _ h => (ParetoCreditVault.Audit.Common.Exec.addI_success.mp h).2)
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem startEpoch_priceAA_frame (strat tok : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (StepsCdo.cdoFrm strat tok (fun n => n = priceAASlot))
      (IdleCDOEpochVariant.startEpoch ctx) := by
  simp only [IdleCDOEpochVariant.startEpoch, IdleCDOEpochVariant._strategyTotEpochDeposits,
    IdleCDOEpochVariant._strategySendInterestAndDeposits, IdleCDOEpochVariant._pendingInstant,
    IdleCDOEpochVariant._strategyPendingInstantWithdraws,IdleCDOEpochVariant._contractTokenBalance,
    IdleCDOEpochVariant._strategyPendingWithdraws, IdleCDOEpochVariant._strategyCollectInstantWithdrawFunds,
    IdleCDOEpochVariant._transferUnderlyings, IdleCDOEpochVariant._safeTransfer,
    IdleCDOEpochVariant._strategyReserveDefaultRecovery,IdleCDOEpochVariant.sendFundsToBorrower,
    IdleCDOEpochVariant._borrower, IdleCDOEpochVariant._strategyBorrower,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._handleBorrowerDefault,
    IdleCDOEpochVariant.paused,IdleCDOEpochVariant._pause,IdleCDOEpochVariant._msgSender,
    IdleCDOEpochVariant._startEpochProgrammableBorrower]
  repeat' (first
    | exact price_cdo_of_eq Interest1Start.checkOnlyOwnerOrManager_eq
    | exact price_cdo_of_eq Interest1Start.checkProgrammableBorrowerMode_eq
    | exact _skimDonatedAssets_frame strat tok _ ctx
    | exact price_cdo_of_eq (Interest1Start.getContractValue_eq ctx)
    | (intro s v t hi h
       have hh := Interest1Start.calcInterest_inv (by rw [hi.strat_eq]; exact hi.this_ne_strat) h
       rw [hh.1]
       exact StepsCdo.cdo_storage_eq hi rfl rfl)
    | exact StepsCdo.cdo_hop_strategy (fun x => StepsStrategy.sendInterestAndDeposits_frame x _ _)
    | exact StepsCdo.cdo_hop_strategy (fun x => StepsStrategy.collectInstantWithdrawFunds_frame x _ _)
    | exact StepsCdo.cdo_hop_strategy (fun x => StepsStrategy.reserveDefaultRecovery_frame x _)
    | exact cdo_hop_strategy_slot (fun x => StepsStrategy.sendInterestAndDeposits_frame x _ _) ‹_›
    | exact cdo_hop_strategy_slot (fun x => StepsStrategy.collectInstantWithdrawFunds_frame x _ _) ‹_›
    | exact cdo_hop_strategy_slot (fun x => StepsStrategy.reserveDefaultRecovery_frame x _) ‹_›
    | exact StepsCdo.cdo_hop_token (StepsStrategy.erc20_transfer_mapOnly _ _) ‹_›
    | (refine StepsCdo.bind_pb0 ?_; simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte])
    | refine Hoare.tryWith' ?_ (fun _ => ?_) (fun _ => ?_)
    | refine StepsCdo.cdo_selfCall ?_
    | exact StepsCdo.cdo_writeSlot _ _ (by decide) (by decide)
    | exact StepsCdo.cdo_withEvent
    | exact StepsCdo.cdo_withCallsRd
    | exact StepsCdo.cdo_viewRet
    | exact Hoare.stateless (fun _ _ _ h => (ParetoCreditVault.Audit.Common.Exec.addI_success.mp h).2)
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

end ParetoCreditVault.Audit.Verity.Source.Steps

