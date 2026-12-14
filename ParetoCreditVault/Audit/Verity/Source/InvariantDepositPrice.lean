import ParetoCreditVault.Audit.Verity.Source.InvariantOrdinaryPrice
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps ClaimCore
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

theorem mintAtPrice_preserves_checkpoints {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {tr dst : Address} {amount v : Uint256}
    (hw : CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s)
    (ht : aaOf s ≠ bbOf s) (htr : tr = aaOf s ∨ tr = bbOf s)
    (hi : CheckpointPair s) (he : EmptyMintPriceBound s)
    (h : IdleCDOCreditVault._mintSharesAtCurrPrice ctx amount dst tr s = .success v t) :
    CheckpointPair t := by
  have hne : s.thisAddress ≠ tr := by rcases htr with rfl | rfl; exact hw.ne_aa; exact hw.ne_bb
  have hj := (mintSharesAtCurrPrice_success hne h).2
  have hk := (keep_mintAtPrice s amount dst tr (natne hne)).of_jrnl hj
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hk.keys (.addr aaTrancheSlot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hk.keys (.addr bbTrancheSlot) trivial)
  have hsa : s.readAddrSlot aaTrancheSlot = aaOf s := rfl
  have hta : t.readAddrSlot aaTrancheSlot = aaOf t := rfl
  have hraw : (selectedPrice s tr).val * (supplyAt s tr).val ≤ (selectedNav s tr).val * 10^18 := by
    rcases htr with rfl | rfl
    · simpa [selectedPrice,selectedNav,hsa,BEq.rfl] using hi.1
    · simpa [selectedPrice,selectedNav,hsa,beq_iff_eq,Ne.symm ht] using hi.2
  have hm := mintAtPrice_checkpoint hne (mint_observation_bound he htr) hraw h
  have hp (p : Nat) (hnA : p ≠ lastNAVAASlot) (hnB : p ≠ lastNAVBBSlot) :
      t.readSlot p = s.readSlot p := by
    rw [readSlot_eq_sw,hj.sw]
    unfold mintAtPriceState
    exact mintShares_frame _ _ _ _ _ _ (by simp [OwnAlias]) (by trivial) (by simp [hnA,hnB])
  have hs (other : Address) (hneOther : s.thisAddress ≠ other) (hother : other ≠ tr) :
      supplyAt t other = supplyAt s other := by
    have hnt : t.thisAddress ≠ other := by rw [hk.this_eq]; exact hneOther
    simp only [supplyAt,if_neg hnt,if_neg hneOther]
    rw [hj.sw]
    unfold mintAtPriceState
    exact mintShares_frame _ _ _ _ _ _ (by simpa [OwnAlias] using Ne.symm hneOther) (by trivial)
      (by simp [natne hother])
  have hnavA : t.readSlot lastNAVAASlot =
      if tr == aaOf s then EVM.Uint256.add (s.readSlot lastNAVAASlot) amount else s.readSlot lastNAVAASlot := by
    rw [readSlot_eq_sw,hj.sw,←readSlot_eq_sw]
    unfold mintAtPriceState
    exact mintShares_lastNAVAA _ _ _ _ _ hne
  have hnavB : t.readSlot lastNAVBBSlot =
      if tr == aaOf s then s.readSlot lastNAVBBSlot else EVM.Uint256.add (s.readSlot lastNAVBBSlot) amount := by
    rw [readSlot_eq_sw,hj.sw,←readSlot_eq_sw]
    unfold mintAtPriceState
    exact mintShares_lastNAVBB _ _ _ _ _ hne
  rcases htr with rfl | rfl
  · constructor
    · simpa [selectedPrice,selectedNav,hta,←haa,BEq.rfl] using hm
    · unfold CheckpointPair at hi
      rw [hbb,hp priceBBSlot (by decide +kernel) (by decide +kernel),hs _ hw.ne_bb (Ne.symm ht),hnavB]
      simpa only [BEq.rfl,if_true] using hi.2
  · constructor
    · rw [haa,hp priceAASlot (by decide +kernel) (by decide +kernel),hs _ hw.ne_aa ht,hnavA]
      simpa [beq_iff_eq,Ne.symm ht] using hi.1
    · simpa [selectedPrice,selectedNav,hta,haa,hbb,beq_iff_eq,Ne.symm ht] using hm


/-- Frames used between the accounting and mint observations, and after minting. -/
def DepositPriceFrame (s t : ContractState) : Prop :=
  AddrKeep s t ∧
  (∀ p : Nat, p = priceAASlot ∨ p = priceBBSlot ∨ p = lastNAVAASlot ∨
    p = lastNAVBBSlot ∨ p = IdleCDOCreditVault.oneToken.slot → t.readSlot p = s.readSlot p) ∧
  (∀ a : Address, s.thisAddress ≠ a →
    t.storageWords (.contractSlot a.toNat 2) = s.storageWords (.contractSlot a.toNat 2))

theorem depositPriceFrame_trans {s t u : ContractState}
    (h : DepositPriceFrame s t) (g : DepositPriceFrame t u) : DepositPriceFrame s u := by
  refine ⟨h.1.trans g.1,fun p hp => (g.2.1 p hp).trans (h.2.1 p hp),?_⟩
  intro a ha
  exact (g.2.2 a (by rw [h.1.this_eq]; exact ha)).trans (h.2.2 a ha)

theorem depositPriceFrame_withJ (s : ContractState) e c r : DepositPriceFrame s (withJ s e c r) :=
  ⟨keep_withJ s e c r,fun _ _ => rfl,fun _ _ => rfl⟩

theorem depositPriceFrame_checkpoints {s t : ContractState} (hf : DepositPriceFrame s t)
    (hw : CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s)
    (hi : CheckpointPair s) : CheckpointPair t := by
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hf.1.keys (.addr aaTrancheSlot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hf.1.keys (.addr bbTrancheSlot) trivial)
  have hs (a : Address) (hn : s.thisAddress ≠ a) : supplyAt t a = supplyAt s a := by
    have hn' : t.thisAddress ≠ a := by rw [hf.1.this_eq]; exact hn
    simp only [supplyAt,if_neg hn,if_neg hn']; exact hf.2.2 a hn
  unfold CheckpointPair
  rw [haa,hbb,hs _ hw.ne_aa,hs _ hw.ne_bb,
    hf.2.1 priceAASlot (Or.inl rfl),hf.2.1 priceBBSlot (Or.inr (Or.inl rfl)),
    hf.2.1 lastNAVAASlot (Or.inr (Or.inr (Or.inl rfl))),
    hf.2.1 lastNAVBBSlot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
  exact hi

theorem depositPriceFrame_empty {s t : ContractState} (hf : DepositPriceFrame s t)
    (hw : CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s)
    (hi : EmptyMintPriceBound s) : EmptyMintPriceBound t := by
  have haa : aaOf t = aaOf s := congrArg wordToAddress (hf.1.keys (.addr aaTrancheSlot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress (hf.1.keys (.addr bbTrancheSlot) trivial)
  have hs (a : Address) (hn : s.thisAddress ≠ a) : supplyAt t a = supplyAt s a := by
    have hn' : t.thisAddress ≠ a := by rw [hf.1.this_eq]; exact hn
    simp only [supplyAt,if_neg hn,if_neg hn']; exact hf.2.2 a hn
  unfold EmptyMintPriceBound
  rw [haa,hbb,hs _ hw.ne_aa,hs _ hw.ne_bb,
    hf.2.1 priceAASlot (Or.inl rfl),hf.2.1 priceBBSlot (Or.inr (Or.inl rfl)),
    hf.2.1 IdleCDOCreditVault.oneToken.slot (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  exact hi

theorem underlyingsFrom_depositPriceFrame (s : ContractState) (src dst : Address) (n : Uint256)
    (hne : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) :
    DepositPriceFrame s (underlyingsFromState s src dst n) := by
  refine ⟨keep_underlyingsFrom s src dst n (natne hne),?_,?_⟩
  · intro p _
    rw [readSlot_eq_sw,underlyingsFrom_frame _ _ _ _ _ (by simp [OwnAlias]) (by trivial) (by simp),←readSlot_eq_sw]
  · intro a ha
    exact underlyingsFrom_frame _ _ _ _ _ (by simpa [OwnAlias] using Ne.symm ha) (by trivial) (by simp)

theorem updateSplit_depositPriceFrame (s : ContractState) (r : Uint256) :
    DepositPriceFrame s (updateSplitState s r) := by
  refine ⟨keep_updateSplit s r,?_,?_⟩
  · intro p hp
    rw [readSlot_eq_sw,updateSplit_frame _ _ _ ?_,←readSlot_eq_sw]
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro a _
    exact updateSplit_frame _ _ _ (by simp)

theorem strategyDeposit_depositPriceFrame {s : ContractState} {strat tok aa bb : Address}
    (n : Uint256) (hw : CdoWired strat tok aa bb s) :
    DepositPriceFrame s (hopEffect s strat (fun w => strategyDepositState w n)) := by
  refine ⟨AddrKeep.hop (natne hw.ne_strat) (keep_strategyDeposit (s.enterHop s.thisAddress strat) n (by change strat.toNat ≠ (wordToAddress (s.storageWords (.scoped strat.toNat (.addr 204)))).toNat; rw [hw.strat_tok]; exact natne hw.strat_ne_tok)),?_,?_⟩
  · intro p _
    rw [readSlot_eq_sw,strategyDepositHop_frame _ hw _ (by simp [OwnAlias]) (by trivial) (by simp),←readSlot_eq_sw]
  · intro a ha
    exact strategyDepositHop_frame _ hw _ (by simpa [OwnAlias] using Ne.symm ha) (by trivial) (by simp)


theorem cdoWired_canonical {s : ContractState} {strat tok aa bb : Address}
    (hw : CdoWired strat tok aa bb s) :
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s := by
  change CdoWired (s.readAddrSlot 212) (s.readAddrSlot 207) (s.readAddrSlot 214) (s.readAddrSlot 215) s
  rw [hw.strat_eq,hw.tok_eq,hw.aa_eq,hw.bb_eq]; exact hw

theorem depositPriceFrame_of_jrnl {s t : ContractState} (hj : Jrnl s t) : DepositPriceFrame s t := by
  obtain ⟨e,c,r,rfl⟩ := hj.exists'; exact depositPriceFrame_withJ s e c r

theorem depositCore_preserves_checkpoints {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount : Uint256} {u t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx u.thisAddress strat tok) (hw : CdoWired strat tok aa bb u)
    (htr : u.thisAddress ≠ tr)
    (ht : aaOf u ≠ bbOf u) (hsel : tr = aaOf u ∨ tr = bbOf u)
    (hi : CheckpointPair u) (he : EmptyMintPriceBound u)
    (h : (do
      let _token ← getStorageAddr IdleCDOCreditVault.token
      let _preBal ← IdleCDOCreditVault._contractTokenBalance ctx _token
      let sender ← msgSender
      let self ← contractAddress
      IdleCDOCreditVault._transferUnderlyingsFrom ctx sender self amount
      let _postBal ← IdleCDOCreditVault._contractTokenBalance ctx _token
      let received ← Stdlib.Math.subPanic _postBal _preBal
      let _minted ← IdleCDOCreditVault._mintSharesAtCurrPrice ctx received sender tr
      let ratio ← IdleCDOCreditVault._getAARatio ctx true
      IdleCDOCreditVault._updateSplitRatio ratio
      let _strategy ← getStorageAddr IdleCDOCreditVault.strategy
      let _ ← IdleCDOCreditVault._strategyDeposit ctx _strategy amount
      Pure.pure _minted : Contract Uint256) u = .success v t) :
    CheckpointPair t := by
  have hfinal := (depositCore_success href hw htr h).2
  peel tk s1 htk
  obtain ⟨htk', hs1⟩ := getStorageAddr_inv htk
  obtain rfl := hs1.symm
  have e1 : tk = tok := htk'.trans hw.tok_eq
  subst e1
  peel pre s2 hpre
  obtain ⟨hprev, c1, r1, rfl⟩ := accounting_tokenBalance_value href hw.ne_tok hpre
  peel snd s3 hsnd
  obtain ⟨rfl, hs3⟩ := msgSender_inv hsnd
  obtain rfl := hs3.symm
  peel slf s4 hslf
  obtain ⟨rfl, hs4⟩ := contractAddress_inv hslf
  obtain rfl := hs4.symm
  peel _t s5 htf
  have hJ1 := transferUnderlyingsFrom_success (s := withCallsRd u c1 r1) (fun e => hw.ne_tok (e.trans hw.tok_eq)) htf
  have hAB : u.thisAddress.toNat ≠ (u.readAddrSlot tokenAddrSlot).toNat := fun e =>
    hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
  have hJ1' : Jrnl (underlyingsFromState u u.sender u.thisAddress amount) s5 := by
    have e : withCallsRd u c1 r1 = withJ u u.events c1 r1 := rfl
    rw [e, underlyingsFromState_withJ] at hJ1
    exact hJ1.of_withJ
  obtain ⟨e2, c2, r2, rfl⟩ := hJ1'.exists'
  have hk1 := keep_underlyingsFrom u u.sender u.thisAddress amount hAB
  have hw1 := (hw.of_keep hk1)
  peel post s6 hpost
  obtain ⟨hpostv, c3, r3, rfl⟩ := accounting_tokenBalance_value (s := withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2)
    (href_of_keep href hk1) hw1.ne_tok hpost
  astepE rc hrc
  peel mint s7 hmint
  have hk1' : AddrKeep u (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) := hk1.trans (keep_withJ _ e2 c2 r2)
  have hthis1 : (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2).thisAddress = u.thisAddress :=
    hk1'.this_eq
  have hf1 := depositPriceFrame_trans (underlyingsFrom_depositPriceFrame u u.sender u.thisAddress amount (by change u.thisAddress ≠ u.readAddrSlot 207; rw [hw.tok_eq]; exact hw.ne_tok))
    (depositPriceFrame_trans (depositPriceFrame_withJ _ e2 c2 r2) (depositPriceFrame_withJ _ e2 c3 r3))
  have hwm := cdoWired_canonical (hw.of_keep hf1.1)
  have hp1 := depositPriceFrame_checkpoints hf1 (cdoWired_canonical hw) hi
  have he1 := depositPriceFrame_empty hf1 (cdoWired_canonical hw) he
  have ha1 : aaOf (withJ (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) e2 c3 r3) = aaOf u := congrArg wordToAddress (hf1.1.keys (.addr aaTrancheSlot) trivial)
  have hb1 : bbOf (withJ (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) e2 c3 r3) = bbOf u := congrArg wordToAddress (hf1.1.keys (.addr bbTrancheSlot) trivial)
  have hp2 := mintAtPrice_preserves_checkpoints (ctx := ctx) hwm (by rw [ha1,hb1]; exact ht)
    (by rw [ha1,hb1]; exact hsel) hp1 he1 hmint
  obtain ⟨hmv, hJ2⟩ := mintSharesAtCurrPrice_success (ctx := ctx)
    (s := withCallsRd (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) c3 r3)
    (fun e => htr (hthis1.symm.trans e)) hmint
  simp only [withCallsRd_withJ, mintAtPriceState_withJ] at hJ2
  obtain ⟨e3,c4,r4,rfl⟩ := hJ2.of_withJ.exists'
  have hrcv : rc = depositReceived u tk u.sender amount := by
    rw [hrc,hpostv,hprev]
    unfold depositReceived
    simp only [withJ_storageWords,withJ_thisAddress,hk1.this_eq,withCallsRd_storageWords]
  subst hrcv
  have hpmodel : CheckpointPair (mintAtPriceState (underlyingsFromState u u.sender u.thisAddress amount)
      (depositReceived u tk u.sender amount) u.sender tr) := hp2
  have hn : (underlyingsFromState u u.sender u.thisAddress amount).thisAddress.toNat ≠ tr.toNat := by rw [hk1.this_eq]; exact natne htr
  have hk2 := hk1.trans (keep_mintAtPrice _ (depositReceived u tk u.sender amount) u.sender tr hn)
  have hw2 := hw.of_keep hk2
  have hf3 := updateSplit_depositPriceFrame (mintAtPriceState (underlyingsFromState u u.sender u.thisAddress amount)
      (depositReceived u tk u.sender amount) u.sender tr) (aaRatioInstant (mintAtPriceState (underlyingsFromState u u.sender u.thisAddress amount)
      (depositReceived u tk u.sender amount) u.sender tr))
  have hp3 := depositPriceFrame_checkpoints hf3 (cdoWired_canonical hw2) hpmodel
  have hw3 := hw2.of_keep hf3.1
  have hf4 := strategyDeposit_depositPriceFrame amount hw3
  have hp4 := depositPriceFrame_checkpoints hf4 (cdoWired_canonical hw3) hp3
  have hwm4 := cdoWired_canonical (hw3.of_keep hf4.1)
  exact depositPriceFrame_checkpoints (depositPriceFrame_of_jrnl hfinal) hwm4 hp4


theorem refines_canonical {s : ContractState} {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : CdoWired strat tok aa bb s) : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
  change RefinesPareto ctx s.thisAddress (s.readAddrSlot 212) (s.readAddrSlot 207)
  rw [hw.strat_eq,hw.tok_eq]; exact href

theorem credit_deposit_preserves_checkpoints {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (htr : s.thisAddress ≠ tr)
    (ht : aaOf s ≠ bbOf s) (hsel : tr = aaOf s ∨ tr = bbOf s)
    (hi : CheckpointPair s)
    (h : IdleCDOCreditVault._deposit ctx amount tr s = .success v t) :
    CheckpointPair t := by
  unfold IdleCDOCreditVault._deposit at h
  rw [if_pos rfl] at h
  peel p sp hp
  obtain ⟨hpv, hs⟩ := getStorage_inv hp
  obtain rfl := hs.symm
  peel _r sr hr
  obtain ⟨-, hs2⟩ := require_inv hr
  obtain rfl := hs2.symm
  clear hr hp
  dsimp only at h
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    exact hi
  · rw [if_neg hz] at h
    peelu
    peel _g sg hg
    obtain ⟨c0, r0, rfl⟩ := guarded_frame href hw hg
    peel _b sb hb
    have hne_strat : (withCallsRd s c0 r0).thisAddress ≠ strat := hw.ne_strat
    have hp := credit_accounting_preserves_checkpoints (s := withCallsRd s c0 r0) (refines_canonical (s := s) href hw) (cdoWired_canonical (hw.withJ' (e := s.events) (c := c0) (r := r0))) ht hi hb
    have he := credit_accounting_empty_mint_prices (s := withCallsRd s c0 r0) (refines_canonical (s := s) href hw) (cdoWired_canonical (hw.withJ' (e := s.events) (c := c0) (r := r0))) hb
    obtain ⟨-, -, hJ⟩ := updateAccounting_success (s := withCallsRd s c0 r0) (cdo := s.thisAddress) href
      hw.ne_strat hw.ne_tok hw.strat_ne_tok hw.stratTok_eq hw.tok_eq hb
    have hJ' : Jrnl (updateAccountingState sdParent s strat tok) sb := by
      have e : withCallsRd s c0 r0 = withJ s s.events c0 r0 := rfl
      rw [e, updateAccountingState_withJ sdParent sdParent_withJ] at hJ
      exact hJ.of_withJ
    obtain ⟨e1, c1, r1, rfl⟩ := hJ'.exists'
    have hk := keep_updateAccounting sdParent keep_sdParent s strat tok
    have hw1 := (hw.of_keep hk).withJ' (e := e1) (c := c1) (r := r1)
    have hthis : (withJ (updateAccountingState sdParent s strat tok) e1 c1 r1).thisAddress = s.thisAddress :=
      hk.this_eq
    have hka := hk.trans (keep_withJ _ e1 c1 r1)
    have haa : aaOf (withJ (updateAccountingState sdParent s strat tok) e1 c1 r1) = aaOf s := congrArg wordToAddress (hka.keys (.addr aaTrancheSlot) trivial)
    have hbb : bbOf (withJ (updateAccountingState sdParent s strat tok) e1 c1 r1) = bbOf s := congrArg wordToAddress (hka.keys (.addr bbTrancheSlot) trivial)
    simp only [IdleCDOCreditVault._depositInStrategy, bind_assoc_c, pure_bind_c] at h
    exact depositCore_preserves_checkpoints (href_of_keep href hka) hw1
      (fun e => htr (hthis.symm.trans e)) (by rw [haa,hbb]; exact ht)
      (by rw [haa,hbb]; exact hsel) hp he h


theorem credit_depositAA_preserves_InvD {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256} (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : InvD s) (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) : InvD t := by
  obtain ⟨hd,hf,ha,hn,he,hr,hc,hs,hp,hRun,hDistinct⟩ := credit_depositAA_preserves_nonprice href hi h
  have hw := hi.1.deployment.cdo
  have hPair : CheckpointPair t := by
    unfold IdleCDOCreditVault.depositAA at h
    peel a s1 ha
    obtain ⟨ha', hs1⟩ := getStorageAddr_inv ha
    obtain rfl := hs1.symm
    peel m sm hm
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    have e : a = aaOf s := ha'.trans hw.aa_eq
    subst e
    exact credit_deposit_preserves_checkpoints href hw hw.ne_aa hi.2.tranches_distinct (Or.inl rfl) (checkpointPair_of_InvD hi) hm
  obtain ⟨hA,hB⟩ := checkpointPair_empty hPair
  exact ⟨hd,{ aa := hA, bb := hB, fee := hf, apr0 := ha, no_orphans := hn, instant_epochs := he, reserve := hr, cdo_no_receipts := hc, stamp_range := hs, closed_pool := hp, running_paused := hRun, tranches_distinct := hDistinct }⟩

theorem credit_depositBB_preserves_InvD {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256} (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : InvD s) (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) : InvD t := by
  obtain ⟨hd,hf,ha,hn,he,hr,hc,hs,hp,hRun,hDistinct⟩ := credit_depositBB_preserves_nonprice href hi h
  have hw := hi.1.deployment.cdo
  have hPair : CheckpointPair t := by
    unfold IdleCDOCreditVault.depositBB at h
    peel en s1 hen
    obtain ⟨hen', hs1⟩ := getStorage_inv hen
    obtain rfl := hs1.symm
    peel _c s2 hc
    unfold IdleCDOCreditVault._checkNotAuthorized at hc
    have hne : ¬ (en == 0) = true := by
      intro hz
      rw [if_pos hz] at hc
      exact revertCustomError_not_success hc
    rw [if_neg hne] at hc
    obtain ⟨-, rfl⟩ := pure_success.mp hc
    peel b s3 hb
    obtain ⟨hb', hs3⟩ := getStorageAddr_inv hb
    obtain rfl := hs3.symm
    peel m sm hm
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    have e : b = bbOf s := hb'.trans hw.bb_eq
    subst e
    exact credit_deposit_preserves_checkpoints href hw hw.ne_bb hi.2.tranches_distinct (Or.inr rfl) (checkpointPair_of_InvD hi) hm
  obtain ⟨hA,hB⟩ := checkpointPair_empty hPair
  exact ⟨hd,{ aa := hA, bb := hB, fee := hf, apr0 := ha, no_orphans := hn, instant_epochs := he, reserve := hr, cdo_no_receipts := hc, stamp_range := hs, closed_pool := hp, running_paused := hRun, tranches_distinct := hDistinct }⟩

open Steps.Witness in
theorem credit_depositAA_full_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    IdleCDOCreditVault.depositAA ctx 1000000 s = .success v t ∧ InvD t := by
  obtain ⟨s,t,v,hi,href,h,_,_,_⟩ := credit_depositAA_strengthened_nonvacuous
  exact ⟨s,t,v,hi,href,h,credit_depositAA_preserves_InvD href hi h⟩

open Steps.Witness in
theorem credit_depositBB_full_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    IdleCDOCreditVault.depositBB ctx 1000000 s = .success v t ∧ InvD t := by
  obtain ⟨s,t,v,hi,href,h,_,_,_⟩ := credit_depositBB_strengthened_nonvacuous
  exact ⟨s,t,v,hi,href,h,credit_depositBB_preserves_InvD href hi h⟩

theorem epochDepositTail_preserves_checkpoints {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount : Uint256} {u t : ContractState} {v : Uint256} {tk snd : Address}
    (href : RefinesPareto ctx u.thisAddress strat tok) (hw : CdoWired strat tok aa bb u)
    (ht : aaOf u ≠ bbOf u) (hsel : tr = aaOf u ∨ tr = bbOf u)
    (hi : CheckpointPair u) (he : EmptyMintPriceBound u)
    (htr : u.thisAddress ≠ tr) (hsnd : snd = u.sender) (htk : tk = u.readAddrSlot IdleCDOEpochVariant.token.slot)
    (h : (do
      let _preBal ← IdleCDOEpochVariant._contractTokenBalance ctx tk
      let self ← contractAddress
      IdleCDOEpochVariant._transferUnderlyingsFrom ctx snd self amount
      let _postBal ← IdleCDOEpochVariant._contractTokenBalance ctx tk
      let received ← Stdlib.Math.subPanic _postBal _preBal
      let _minted ← IdleCDOEpochVariant._mintSharesAtCurrPrice ctx received snd tr
      let ratio ← IdleCDOEpochVariant._getAARatio ctx true
      IdleCDOEpochVariant._updateSplitRatio ratio
      let _strategy ← getStorageAddr IdleCDOEpochVariant.strategy
      let _ ← IdleCDOEpochVariant._strategyDeposit ctx _strategy amount
      Pure.pure _minted : Contract Uint256) u = .success v t) :
    CheckpointPair t := by
  have hfinal := (epochDepositTail_success href hw htr hsnd htk h).2
  have e1 : tk = tok := htk.trans hw.tok_eq
  obtain rfl := e1.symm
  subst hsnd
  peel pre s2 hpre
  obtain ⟨hprev, c1, r1, rfl⟩ := accounting_tokenBalance_value href hw.ne_tok hpre
  peel slf s4 hslf
  obtain ⟨rfl, hs4⟩ := contractAddress_inv hslf
  obtain rfl := hs4.symm
  peel _t s5 htf
  have hJ1 := transferUnderlyingsFrom_success (ctx := ctx) (s := withCallsRd u c1 r1) (fun e => hw.ne_tok (e.trans hw.tok_eq)) htf
  have hAB : u.thisAddress.toNat ≠ (u.readAddrSlot tokenAddrSlot).toNat := fun e =>
    hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
  have hJ1' : Jrnl (underlyingsFromState u u.sender u.thisAddress amount) s5 := by
    have e : withCallsRd u c1 r1 = withJ u u.events c1 r1 := rfl
    rw [e, underlyingsFromState_withJ] at hJ1
    exact hJ1.of_withJ
  obtain ⟨e2, c2, r2, rfl⟩ := hJ1'.exists'
  have hk1 := keep_underlyingsFrom u u.sender u.thisAddress amount hAB
  have hw1 := (hw.of_keep hk1)
  peel post s6 hpost
  obtain ⟨hpostv, c3, r3, rfl⟩ := accounting_tokenBalance_value (s := withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2)
    (href_of_keep href hk1) hw1.ne_tok hpost
  astepE rc hrc
  peel mint s7 hmint
  have hk1' : AddrKeep u (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) := hk1.trans (keep_withJ _ e2 c2 r2)
  have hthis1 : (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2).thisAddress = u.thisAddress :=
    hk1'.this_eq
  have hf1 := depositPriceFrame_trans (underlyingsFrom_depositPriceFrame u u.sender u.thisAddress amount (by change u.thisAddress ≠ u.readAddrSlot 207; rw [hw.tok_eq]; exact hw.ne_tok))
    (depositPriceFrame_trans (depositPriceFrame_withJ _ e2 c2 r2) (depositPriceFrame_withJ _ e2 c3 r3))
  have hwm := cdoWired_canonical (hw.of_keep hf1.1)
  have hp1 := depositPriceFrame_checkpoints hf1 (cdoWired_canonical hw) hi
  have he1 := depositPriceFrame_empty hf1 (cdoWired_canonical hw) he
  have ha1 : aaOf (withJ (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) e2 c3 r3) = aaOf u := congrArg wordToAddress (hf1.1.keys (.addr aaTrancheSlot) trivial)
  have hb1 : bbOf (withJ (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) e2 c3 r3) = bbOf u := congrArg wordToAddress (hf1.1.keys (.addr bbTrancheSlot) trivial)
  have hp2 := mintAtPrice_preserves_checkpoints (ctx := ctx) hwm (by rw [ha1,hb1]; exact ht)
    (by rw [ha1,hb1]; exact hsel) hp1 he1 hmint
  obtain ⟨hmv, hJ2⟩ := mintSharesAtCurrPrice_success (ctx := ctx)
    (s := withCallsRd (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) c3 r3)
    (fun e => htr (hthis1.symm.trans e)) hmint
  simp only [withCallsRd_withJ, mintAtPriceState_withJ] at hJ2
  obtain ⟨e3,c4,r4,rfl⟩ := hJ2.of_withJ.exists'
  have hrcv : rc = depositReceived u tok u.sender amount := by
    rw [hrc,hpostv,hprev]
    unfold depositReceived
    simp only [withJ_storageWords,withJ_thisAddress,hk1.this_eq,withCallsRd_storageWords]
  subst hrcv
  have hpmodel : CheckpointPair (mintAtPriceState (underlyingsFromState u u.sender u.thisAddress amount)
      (depositReceived u tok u.sender amount) u.sender tr) := hp2
  have hn : (underlyingsFromState u u.sender u.thisAddress amount).thisAddress.toNat ≠ tr.toNat := by rw [hk1.this_eq]; exact natne htr
  have hk2 := hk1.trans (keep_mintAtPrice _ (depositReceived u tok u.sender amount) u.sender tr hn)
  have hw2 := hw.of_keep hk2
  have hf3 := updateSplit_depositPriceFrame (mintAtPriceState (underlyingsFromState u u.sender u.thisAddress amount)
      (depositReceived u tok u.sender amount) u.sender tr) (aaRatioInstant (mintAtPriceState (underlyingsFromState u u.sender u.thisAddress amount)
      (depositReceived u tok u.sender amount) u.sender tr))
  have hp3 := depositPriceFrame_checkpoints hf3 (cdoWired_canonical hw2) hpmodel
  have hw3 := hw2.of_keep hf3.1
  have hf4 := strategyDeposit_depositPriceFrame amount hw3
  have hp4 := depositPriceFrame_checkpoints hf4 (cdoWired_canonical hw3) hp3
  have hwm4 := cdoWired_canonical (hw3.of_keep hf4.1)
  exact depositPriceFrame_checkpoints (depositPriceFrame_of_jrnl hfinal) hwm4 hp4



theorem underlyingsTo_depositPriceFrame (s : ContractState) (dst : Address) (n : Uint256)
    (hne : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) :
    DepositPriceFrame s (underlyingsToState s dst n) := by
  refine ⟨keep_underlyingsTo s dst n (natne hne),?_,?_⟩
  · intro p _
    rw [readSlot_eq_sw,underlyingsTo_frame _ _ _ _ (by simp [OwnAlias]) (by trivial) (by simp),←readSlot_eq_sw]
  · intro a ha
    exact underlyingsTo_frame _ _ _ _ (by simpa [OwnAlias] using Ne.symm ha) (by trivial) (by simp)

theorem epoch_deposit_preserves_checkpoints {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (ht : aaOf s ≠ bbOf s) (hsel : tr = aaOf s ∨ tr = bbOf s)
    (hi : CheckpointPair s)
    (htr : s.thisAddress ≠ tr) (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant._deposit ctx amount tr s = .success v t) :
    CheckpointPair t := by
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
  have hfS := depositPriceFrame_trans (underlyingsTo_depositPriceFrame s (s.readAddrSlot feeReceiverSlot) (s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress))) (by change s.thisAddress ≠ s.readAddrSlot 207; rw [hw.tok_eq]; exact hw.ne_tok)) (depositPriceFrame_withJ _ e0 c0 r0)
  have hpS := depositPriceFrame_checkpoints hfS (cdoWired_canonical hw) hi
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨hv, ht⟩ := pure_success.mp h
    subst hv
    rw [← ht]
    exact hpS
  · rw [if_neg hz] at h
    peelu
    peel _gd s9 hgd
    obtain ⟨e1, c1', r1', rfl⟩ := (frame_jrnl (guarded_frame hrefS hwS hgd)).of_withJ.exists'
    have hwS1 := (hw.of_keep hkS).withJ' (e := e1) (c := c1') (r := r1')
    have hrefS1 := href_of_keep href (hkS.trans (keep_withJ _ e1 c1' r1'))
    peel acc s10 hacc
    have haaS : aaOf (withJ (skimState s tok) e1 c1' r1') = aaOf s := congrArg wordToAddress ((hkS.trans (keep_withJ _ e1 c1' r1')).keys (.addr aaTrancheSlot) trivial)
    have hbbS : bbOf (withJ (skimState s tok) e1 c1' r1') = bbOf s := congrArg wordToAddress ((hkS.trans (keep_withJ _ e1 c1' r1')).keys (.addr bbTrancheSlot) trivial)
    have hPair := epoch_accounting_preserves_checkpoints (s := withJ (skimState s tok) e1 c1' r1') (refines_canonical hrefS1 hwS1) (cdoWired_canonical hwS1) (by rw [haaS,hbbS]; exact ht) hpS hacc
    have hEmpty := epoch_accounting_empty_mint_prices (s := withJ (skimState s tok) e1 c1' r1') (refines_canonical hrefS1 hwS1) (cdoWired_canonical hwS1) hacc
    obtain ⟨-, -, hJu⟩ := epochUpdateAccounting_success (cdo := s.thisAddress) href hwS1.ne_strat hwS1.ne_tok
      hwS1.strat_ne_tok hwS1.stratTok_eq hwS1.tok_eq hacc
    rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hJu
    have hJu' : Jrnl (epochPrelude s strat tok) s10 := hJu.of_withJ
    obtain ⟨e2', c2, r2, rfl⟩ := hJu'.exists'
    have hkU : AddrKeep s (epochPrelude s strat tok) := epochPrelude_keep hw
    have hwU := (hw.of_keep hkU).withJ' (e := e2') (c := c2) (r := r2)
    have hrefU := href_of_keep href (hkU.trans (keep_withJ _ e2' c2 r2))
    have hsndU : (withJ (epochPrelude s strat tok) e2' c2 r2).sender = s.sender := hkU.sender_eq
    have hthisU : (withJ (epochPrelude s strat tok) e2' c2 r2).thisAddress = s.thisAddress := hkU.this_eq
    have hka := hkU.trans (keep_withJ _ e2' c2 r2)
    have haaU : aaOf (withJ (epochPrelude s strat tok) e2' c2 r2) = aaOf s := congrArg wordToAddress (hka.keys (.addr aaTrancheSlot) trivial)
    have hbbU : bbOf (withJ (epochPrelude s strat tok) e2' c2 r2) = bbOf s := congrArg wordToAddress (hka.keys (.addr bbTrancheSlot) trivial)
    simp only [IdleCDOEpochVariant._depositInStrategy, bind_assoc_c, pure_bind_c] at h
    exact epochDepositTail_preserves_checkpoints hrefU hwU (by rw [haaU,hbbU]; exact ht)
      (by rw [haaU,hbbU]; exact hsel) hPair hEmpty (fun e => htr (hthisU.symm.trans e))
      hsndU.symm hwU.tok_eq.symm h


theorem epoch_depositAA_preserves_InvD {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256} (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s) (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : InvD t := by
  obtain ⟨hd,hf,ha,hn,he,hr,hc,hs,hp,hRun,hDistinct⟩ := epoch_depositAA_preserves_nonprice href hkey hi h
  have hw := hi.1.deployment.cdo
  have hPair : CheckpointPair t := by
    unfold IdleCDOEpochVariant.depositAA at h
    peel a s1 ha
    obtain ⟨ha', hs1⟩ := getStorageAddr_inv ha
    obtain rfl := hs1.symm
    peel m sm hm
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    have e : a = aaOf s := ha'.trans hw.aa_eq
    subst e
    exact epoch_deposit_preserves_checkpoints href hw hi.2.tranches_distinct (Or.inl rfl) (checkpointPair_of_InvD hi) hw.ne_aa hkey hm
  obtain ⟨hA,hB⟩ := checkpointPair_empty hPair
  exact ⟨hd,{ aa := hA, bb := hB, fee := hf, apr0 := ha, no_orphans := hn, instant_epochs := he, reserve := hr, cdo_no_receipts := hc, stamp_range := hs, closed_pool := hp, running_paused := hRun, tranches_distinct := hDistinct }⟩

open Steps.Witness in
theorem epoch_depositAA_full_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧
    IdleCDOEpochVariant.depositAA ctx 1000000 s = .success v t ∧ InvD t := by
  obtain ⟨s,t,v,hi,href,hkey,h,_,_,_⟩ := epoch_depositAA_strengthened_nonvacuous
  exact ⟨s,t,v,hi,href,hkey,h,epoch_depositAA_preserves_InvD href hkey hi h⟩

theorem epoch_depositBB_preserves_InvD {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256} (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s) (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : InvD t := by
  obtain ⟨hd,hf,ha,hn,he,hr,hc,hs,hp,hRun,hDistinct⟩ := epoch_depositBB_preserves_nonprice href hkey hi h
  have hw := hi.1.deployment.cdo
  have hPair : CheckpointPair t := by
    unfold IdleCDOEpochVariant.depositBB at h
    peel en s1 hen
    obtain ⟨hen', hs1⟩ := getStorage_inv hen
    obtain rfl := hs1.symm
    peel _c s2 hc
    unfold IdleCDOEpochVariant._checkNotAuthorized at hc
    have hne : ¬ (en == 0) = true := by
      intro hz
      rw [if_pos hz] at hc
      exact revertCustomError_not_success hc
    rw [if_neg hne] at hc
    obtain ⟨-, rfl⟩ := pure_success.mp hc
    peel b s3 hb
    obtain ⟨hb', hs3⟩ := getStorageAddr_inv hb
    obtain rfl := hs3.symm
    peel m sm hm
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    have e : b = bbOf s := hb'.trans hw.bb_eq
    subst e
    exact epoch_deposit_preserves_checkpoints href hw hi.2.tranches_distinct (Or.inr rfl) (checkpointPair_of_InvD hi) hw.ne_bb hkey hm
  obtain ⟨hA,hB⟩ := checkpointPair_empty hPair
  exact ⟨hd,{ aa := hA, bb := hB, fee := hf, apr0 := ha, no_orphans := hn, instant_epochs := he, reserve := hr, cdo_no_receipts := hc, stamp_range := hs, closed_pool := hp, running_paused := hRun, tranches_distinct := hDistinct }⟩

open Steps.Witness in
theorem epoch_depositBB_full_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧
    IdleCDOEpochVariant.depositBB ctx 1000000 s = .success v t ∧ InvD t := by
  obtain ⟨s,t,v,hi,href,hkey,h,_,_,_⟩ := epoch_depositBB_strengthened_nonvacuous
  exact ⟨s,t,v,hi,href,hkey,h,epoch_depositBB_preserves_InvD href hkey hi h⟩


open Steps.Witness in
theorem deposit_price_frame_support_nonvacuous : ∃ s u w,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    s.thisAddress ≠ s.readAddrSlot tokenAddrSlot ∧ CheckpointPair s ∧ EmptyMintPriceBound s ∧
    DepositPriceFrame s s ∧ Jrnl s s ∧
    DepositPriceFrame s u ∧ DepositPriceFrame u w ∧ DepositPriceFrame s w ∧
    CheckpointPair w ∧ EmptyMintPriceBound w := by
  let s := DepositNonvacuity.before
  have hi := DepositNonvacuity.before_InvD
  have hw := hi.1.deployment.cdo
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hn : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot := hw.ne_tok
  have hp := checkpointPair_of_InvD hi
  have he : EmptyMintPriceBound s := by unfold EmptyMintPriceBound; decide +kernel
  let u := underlyingsFromState s s.sender s.thisAddress 1
  have hf1 := underlyingsFrom_depositPriceFrame s s.sender s.thisAddress 1 hn
  have hwu := cdoWired_canonical (hw.of_keep hf1.1)
  let w := hopEffect (updateSplitState u 100000) (strategyOf u) (fun z => strategyDepositState z 1)
  have hf2 := updateSplit_depositPriceFrame u 100000
  have hf3 := strategyDeposit_depositPriceFrame 1 (hwu.of_keep hf2.1)
  have hf23 := depositPriceFrame_trans hf2 hf3
  have hf123 := depositPriceFrame_trans hf1 hf23
  have hf0 : DepositPriceFrame s s := ⟨AddrKeep.refl s,fun _ _ => rfl,fun _ _ => rfl⟩
  exact ⟨s,u,w,hi,href,hw,hn,hp,he,hf0,Jrnl.refl s,hf1,hf23,hf123,
    depositPriceFrame_checkpoints hf123 hw hp,depositPriceFrame_empty hf123 hw he⟩

open Steps.Witness in
theorem mintAtPrice_pair_nonvacuous : ∃ s ta tb va vb,
    InvD s ∧ CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    aaOf s ≠ bbOf s ∧ CheckpointPair s ∧ EmptyMintPriceBound s ∧
    IdleCDOCreditVault._mintSharesAtCurrPrice ctx 1000000 user (aaOf s) s = .success va ta ∧
    IdleCDOCreditVault._mintSharesAtCurrPrice ctx 1000000 user (bbOf s) s = .success vb tb ∧
    CheckpointPair ta ∧ CheckpointPair tb := by
  let s := DepositNonvacuity.before
  have hi := DepositNonvacuity.before_InvD
  have hp := checkpointPair_of_InvD hi
  have he : EmptyMintPriceBound s := by unfold EmptyMintPriceBound; decide +kernel
  have ha : okB ((IdleCDOCreditVault._mintSharesAtCurrPrice ctx 1000000 user (aaOf s)).run s) = true := by decide +kernel
  have hb : okB ((IdleCDOCreditVault._mintSharesAtCurrPrice ctx 1000000 user (bbOf s)).run s) = true := by decide +kernel
  obtain ⟨va,ta,hra⟩ := ok_of_okB ha
  obtain ⟨vb,tb,hrb⟩ := ok_of_okB hb
  have ha' := run_success_iff.mp hra
  have hb' := run_success_iff.mp hrb
  exact ⟨s,ta,tb,va,vb,hi,hi.1.deployment.cdo,hi.2.tranches_distinct,hp,he,ha',hb',
    mintAtPrice_preserves_checkpoints hi.1.deployment.cdo hi.2.tranches_distinct (Or.inl rfl) hp he ha',
    mintAtPrice_preserves_checkpoints hi.1.deployment.cdo hi.2.tranches_distinct (Or.inr rfl) hp he hb'⟩


open Steps.Witness in
theorem deposit_core_price_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    aaOf s ≠ bbOf s ∧ s.thisAddress ≠ aaOf s ∧
    CheckpointPair s ∧ EmptyMintPriceBound s ∧
    (do
      let _token ← getStorageAddr IdleCDOCreditVault.token
      let _preBal ← IdleCDOCreditVault._contractTokenBalance Steps.Witness.ctx _token
      let sender ← msgSender
      let self ← contractAddress
      IdleCDOCreditVault._transferUnderlyingsFrom Steps.Witness.ctx sender self 1000000
      let _postBal ← IdleCDOCreditVault._contractTokenBalance Steps.Witness.ctx _token
      let received ← Stdlib.Math.subPanic _postBal _preBal
      let _minted ← IdleCDOCreditVault._mintSharesAtCurrPrice Steps.Witness.ctx received sender (aaOf s)
      let ratio ← IdleCDOCreditVault._getAARatio Steps.Witness.ctx true
      IdleCDOCreditVault._updateSplitRatio ratio
      let _strategy ← getStorageAddr IdleCDOCreditVault.strategy
      let _ ← IdleCDOCreditVault._strategyDeposit Steps.Witness.ctx _strategy 1000000
      Pure.pure _minted : Contract Uint256) s = .success v t ∧ CheckpointPair t := by
  let s := DepositNonvacuity.before
  have hi := DepositNonvacuity.before_InvD
  have hw := hi.1.deployment.cdo
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hp := checkpointPair_of_InvD hi
  have he : EmptyMintPriceBound s := by unfold EmptyMintPriceBound; decide +kernel
  have hok : okB (((do
      let _token ← getStorageAddr IdleCDOCreditVault.token
      let _preBal ← IdleCDOCreditVault._contractTokenBalance Steps.Witness.ctx _token
      let sender ← msgSender
      let self ← contractAddress
      IdleCDOCreditVault._transferUnderlyingsFrom Steps.Witness.ctx sender self 1000000
      let _postBal ← IdleCDOCreditVault._contractTokenBalance Steps.Witness.ctx _token
      let received ← Stdlib.Math.subPanic _postBal _preBal
      let _minted ← IdleCDOCreditVault._mintSharesAtCurrPrice Steps.Witness.ctx received sender (aaOf s)
      let ratio ← IdleCDOCreditVault._getAARatio Steps.Witness.ctx true
      IdleCDOCreditVault._updateSplitRatio ratio
      let _strategy ← getStorageAddr IdleCDOCreditVault.strategy
      let _ ← IdleCDOCreditVault._strategyDeposit Steps.Witness.ctx _strategy 1000000
      Pure.pure _minted : Contract Uint256)).run s) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  have h := run_success_iff.mp hr
  refine ⟨s,t,v,hi,href,hw,hi.2.tranches_distinct,hw.ne_aa,hp,he,h,?_⟩
  exact depositCore_preserves_checkpoints href hw hw.ne_aa hi.2.tranches_distinct (Or.inl rfl) hp he h

open Steps.Witness in
theorem epoch_deposit_tail_price_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧
    aaOf s ≠ bbOf s ∧ s.thisAddress ≠ aaOf s ∧
    CheckpointPair s ∧ EmptyMintPriceBound s ∧
    (do
      let _preBal ← IdleCDOEpochVariant._contractTokenBalance Steps.Witness.ctx (tokenOf s)
      let self ← contractAddress
      IdleCDOEpochVariant._transferUnderlyingsFrom Steps.Witness.ctx s.sender self 1000000
      let _postBal ← IdleCDOEpochVariant._contractTokenBalance Steps.Witness.ctx (tokenOf s)
      let received ← Stdlib.Math.subPanic _postBal _preBal
      let _minted ← IdleCDOEpochVariant._mintSharesAtCurrPrice Steps.Witness.ctx received s.sender (aaOf s)
      let ratio ← IdleCDOEpochVariant._getAARatio Steps.Witness.ctx true
      IdleCDOEpochVariant._updateSplitRatio ratio
      let _strategy ← getStorageAddr IdleCDOEpochVariant.strategy
      let _ ← IdleCDOEpochVariant._strategyDeposit Steps.Witness.ctx _strategy 1000000
      Pure.pure _minted : Contract Uint256) s = .success v t ∧ CheckpointPair t := by
  let s := DepositNonvacuity.before
  have hi := DepositNonvacuity.before_InvD
  have hw := hi.1.deployment.cdo
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hp := checkpointPair_of_InvD hi
  have he : EmptyMintPriceBound s := by unfold EmptyMintPriceBound; decide +kernel
  have hok : okB (((do
      let _preBal ← IdleCDOEpochVariant._contractTokenBalance Steps.Witness.ctx (tokenOf s)
      let self ← contractAddress
      IdleCDOEpochVariant._transferUnderlyingsFrom Steps.Witness.ctx s.sender self 1000000
      let _postBal ← IdleCDOEpochVariant._contractTokenBalance Steps.Witness.ctx (tokenOf s)
      let received ← Stdlib.Math.subPanic _postBal _preBal
      let _minted ← IdleCDOEpochVariant._mintSharesAtCurrPrice Steps.Witness.ctx received s.sender (aaOf s)
      let ratio ← IdleCDOEpochVariant._getAARatio Steps.Witness.ctx true
      IdleCDOEpochVariant._updateSplitRatio ratio
      let _strategy ← getStorageAddr IdleCDOEpochVariant.strategy
      let _ ← IdleCDOEpochVariant._strategyDeposit Steps.Witness.ctx _strategy 1000000
      Pure.pure _minted : Contract Uint256)).run s) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  have h := run_success_iff.mp hr
  refine ⟨s,t,v,hi,href,hw,hi.2.tranches_distinct,hw.ne_aa,hp,he,h,?_⟩
  exact epochDepositTail_preserves_checkpoints href hw hi.2.tranches_distinct (Or.inl rfl) hp he hw.ne_aa rfl rfl h
end ParetoCreditVault.Audit.Verity.Source.Invariant
