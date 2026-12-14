import ParetoCreditVault.Audit.Verity.Source.Pending
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochDepositFrame
import ParetoCreditVault.Audit.Verity.Source.KeyringEpochDeposit

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace ParetoCreditVault.Audit.Verity.Source.FeeFloorShardDeposit
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Interest1Stop

theorem ddReceived_expectedInterest {strat tok aa bb : Address} {s : ContractState}
    (amount : Uint256) (hw : CdoWired strat tok aa bb s) :
    (ddReceived s strat tok amount).readSlot expectedEpochInterestSlot = s.readSlot expectedEpochInterestSlot := by
  rw [readSlot_eq_sw, ddReceived_slot]
  apply prelude_frame hw
  · simp [OwnAlias]
  · trivial
  · simp [AccW]; decide
  · simp [SkimW]

/-- On the mid-epoch deposit tail (`amount ≠ 0`), the checked addition
`addPanic expectedNow interest` ensures `expectedEpochInterest` in the post-state
is at least its value at `X` (with no unsigned wraparound). -/
theorem ddTail_expectedInterest_mono {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb tr : Address}
    {amount now ts : Uint256} {snd : Address} {X t : ContractState} {v : Uint256}
    (hw : CdoWired strat tok aa bb X)
    (htr : X.thisAddress ≠ tr) (hsnd : snd = X.sender)
    (h : (do
      let buffer ← getStorage IdleCDOEpochVariant.bufferPeriod
      let _epochEndDate2 ← getStorage IdleCDOEpochVariant.epochEndDate
      let remaining ← Stdlib.Math.subPanic _epochEndDate2 now
      let baseInterest ← IdleCDOEpochVariant._calcInterest amount
      let remainingWithBuffer ← Stdlib.Math.addPanic remaining buffer
      let scaled ← Stdlib.Math.mulPanic baseInterest remainingWithBuffer
      let _epochDuration ← getStorage IdleCDOEpochVariant.epochDuration
      let fullPeriod ← Stdlib.Math.addPanic _epochDuration buffer
      let interest ← Stdlib.Math.divPanic scaled fullPeriod
      let expectedInt0 ← getStorage IdleCDOEpochVariant.expectedEpochInterest
      let pendingFees ← getStorage IdleCDOEpochVariant.pendingWithdrawFees
      let mut expectedInt := 0
      if expectedInt0 > pendingFees then
        let netExpected ← Stdlib.Math.subPanic expectedInt0 pendingFees
        expectedInt := netExpected
      else
        expectedInt := 0
      let expectedFinal ← IdleCDOEpochVariant._projectedTrancheNAV expectedInt 0
      let totalExpectedInt ← Stdlib.Math.addPanic expectedInt interest
      let postProjected ← IdleCDOEpochVariant._projectedTrancheNAV totalExpectedInt amount
      let deltaProjected ← Stdlib.Math.subPanic postProjected expectedFinal
      let numerator ← Stdlib.Math.mulPanic deltaProjected ts
      let _minted ← Stdlib.Math.divPanic numerator expectedFinal
      IdleCDOEpochVariant._mintShares ctx tr snd _minted amount
      let expectedNow ← getStorage IdleCDOEpochVariant.expectedEpochInterest
      let expectedNext ← Stdlib.Math.addPanic expectedNow interest
      setStorage IdleCDOEpochVariant.expectedEpochInterest expectedNext
      let _strategy ← getStorageAddr IdleCDOEpochVariant.strategy
      IdleCDOEpochVariant._strategyMintStrategyTokens ctx _strategy amount
      let b ← IdleCDOEpochVariant._borrower
      IdleCDOEpochVariant._transferUnderlyings ctx b amount
      Pure.pure _minted : Contract Uint256) X = .success v t) :
    (X.readSlot expectedEpochInterestSlot).val ≤ (t.readSlot expectedEpochInterestSlot).val := by
  subst hsnd
  ggetK buf hbuf
  ggetK eed hed
  astepK rem hrem
  peel bi s1 hbi
  obtain ⟨hbiv, hbij⟩ := calcInterest_value (strat := strat) (by exact hw.ne_strat) (by exact hw.strat_eq) hbi
  obtain ⟨e1, c1, r1, rfl⟩ := hbij.of_withJ.exists'
  astepK rwb hrwb
  astepK scl hscl
  gget ed hed'
  astepK fp hfp
  astepK itr hitr
  gget ei hei
  gget pf hpf
  dsimp only at h
  by_cases hgt : ei > pf
  on_goal 1 =>
    rw [if_pos hgt] at h
    astepK ne hne
    peelu
  on_goal 2 =>
    rw [if_neg hgt] at h
    peelu
  all_goals
    peel ef s5 hef
    obtain ⟨c5, r5, rfl⟩ := (projectedTrancheNAV_value hef).2
    astepK tei htei
    peel pp s6 hpp
    obtain ⟨c6, r6, rfl⟩ := (projectedTrancheNAV_value hpp).2
    astepK dp hdp
    astepK nu hnu
    astepK mi hmi
    peel _m s9 hmint
    have hJm := mintShares_success (ctx := ctx) (by exact htr) hmint
    have hcallJ (u : ContractState) c r : withCallsRd u c r = withJ u u.events c r := rfl
    simp only [hcallJ, mintSharesState_withJ, withJ_withJ] at hJm
    obtain ⟨e2, c2, r2, rfl⟩ := hJm.of_withJ.exists'
    ggetK en hen
    rw [bindM_success] at h
    obtain ⟨enx, _, hsAdd, h⟩ := h
    obtain ⟨haAdd, rfl⟩ := addU_success.mp hsAdd
    have hAddVal : enx.val = en.val + itr.val := (safeAddU_some haAdd).1
    peel _w s10 hset
    obtain rfl := setStorage_inv hset
    have hk3 : AddrKeep X ((withJ (mintSharesState X tr X.sender mi amount) e2 c2 r2).writeSlot
        IdleCDOEpochVariant.expectedEpochInterest.slot enx) :=
      ((keep_mintShares X tr _ _ _ (natne htr)).trans (keep_withJ _ e2 c2 r2)).trans
        (AddrKeep.writeSlot _ _ _)
    have hw3 := hw.of_keep hk3
    gaddrK st hst
    have hst' : st = strat := hst.trans hw3.strat_eq
    obtain rfl := hst'.symm
    peel _r s11 hmt
    have hJmt := strategyMintTokens_hop hw3 hmt
    rw [writeSlot_withJ, hopEffect_withJ (f := fun w => strategyMint w w.sender amount)
      (fun Y e c r => by simp only [withJ_sender, strategyMint_withJ])] at hJmt
    obtain ⟨e3, c3, r3, rfl⟩ := hJmt.of_withJ.exists'
    have hk4 : AddrKeep X (withJ (hopEffect ((mintSharesState X tr X.sender mi amount).writeSlot
        IdleCDOEpochVariant.expectedEpochInterest.slot enx) strat (fun w => strategyMint w w.sender amount)) e3 c3 r3) :=
      (((keep_mintShares X tr _ _ _ (natne htr)).trans (AddrKeep.writeSlot _ _ _)).trans
        (keep_strategyMintHop _ strat amount (by rw [(((keep_mintShares X tr _ _ _ (natne htr)).trans
          (AddrKeep.writeSlot _ _ _))).this_eq]; exact natne hw.ne_strat))).trans (keep_withJ _ e3 c3 r3)
    have hw4 := hw.of_keep hk4
    peel bo s12 hbo
    obtain ⟨hbov, hboj⟩ := borrower_value (strat := strat) (by exact hw4.ne_strat) (by exact hw4.strat_eq) hbo
    obtain ⟨e4, c4, r4, rfl⟩ := hboj.of_withJ.exists'
    have hw5 := hw.of_keep (hk4.trans (keep_withJ _ e4 c4 r4))
    peel _t s13 htu
    have hJt := transferUnderlyings_success (ctx := ctx)
      (fun e => hw5.ne_tok (e.trans hw5.tok_eq)) htu
    rw [underlyingsToState_withJ] at hJt
    obtain ⟨_, ht⟩ := pure_success.mp h
    have hJt' := hJt.of_withJ
    subst hbov
    rw [strategyBorrowerValue_withJ, underlyingsToState_withJ] at hJt'
    have hJfin : Jrnl (underlyingsToState (hopEffect ((mintSharesState X tr X.sender mi amount).writeSlot
        expectedEpochInterestSlot enx) strat (fun w => strategyMint w w.sender amount))
        (strategyBorrowerValue (hopEffect ((mintSharesState X tr X.sender mi amount).writeSlot
          expectedEpochInterestSlot enx) strat (fun w => strategyMint w w.sender amount)) strat) amount) t := by
      rw [← ht]
      exact hJt'.of_withJ
    have hen' : en = X.readSlot expectedEpochInterestSlot := by
      rw [hen, withJ_readSlot, mintSharesState_readSlot_other X tr _ _ _ _ htr (by decide) (by decide)]
    have ht_enx : t.readSlot expectedEpochInterestSlot = enx := by
      rw [readSlot_eq_sw, hJfin.sw, underlyingsTo_slot]
      have hsw : (hopEffect ((mintSharesState X tr X.sender mi amount).writeSlot
          expectedEpochInterestSlot enx) strat (fun w => strategyMint w w.sender amount)).storageWords
          (.slot expectedEpochInterestSlot) =
          (((mintSharesState X tr X.sender mi amount).writeSlot expectedEpochInterestSlot enx).storageWords
            (.slot expectedEpochInterestSlot)) :=
        hopEffect_sw (.slot expectedEpochInterestSlot) (by simp [OwnAlias]) trivial
          (strategyMint_sw _ _ _ _ (by simp [toInner]) (by simp [toInner]))
      rw [hsw, ContractState.storageWords_writeSlot]
      simp
    rw [ht_enx, hAddVal, hen']
    omega

theorem depositDuringEpoch_expectedInterest_mono_base
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
    (s.readSlot expectedEpochInterestSlot).val ≤ (t.readSlot expectedEpochInterestSlot).val := by
  unfold IdleCDOEpochVariant.depositDuringEpoch at h
  gaddrK aaT haa
  ggetK e2 h2
  ggetK e3 h3
  have hc1b : (tr != aaT || e2 != 0 || e3 != 0) = false := by
    by_cases hb0 : (tr != aaT || e2 != 0 || e3 != 0) = true
    · rw [if_pos hb0] at h
      peel _rev _sr hrev
      exact absurd hrev revertCustomError_not_success
    · exact Bool.eq_false_iff.mpr hb0
  rw [hc1b] at h
  simp only [Bool.false_eq_true, if_false, pure_bind_c] at h
  have htr0 : tr = aaT := by
    by_cases htr_eq : tr = aaT
    · exact htr_eq
    · have hne_b : (tr != aaT) = true := bne_iff_ne.mpr htr_eq
      simp [hne_b] at hc1b
  have htr : tr = aa ∨ tr = bb := Or.inl (htr0.trans (haa.trans hw.aa_eq))
  have hne_tr : s.thisAddress ≠ tr := by
    rw [htr0.trans (haa.trans hw.aa_eq)]
    exact hw.ne_aa
  gaddrK st hst
  have hst' : st = strat := hst.trans hw.strat_eq
  rw [hst'] at h
  peel sf s_sf hsf
  obtain ⟨_, hsfj⟩ := isSingleTrancheFixedRate_value hw.ne_strat hsf
  obtain ⟨e_sf, c_sf, r_sf, rfl⟩ := hsfj.exists'
  ggetK e6 h6
  peel now s2 hnow
  obtain ⟨hnowv, hs2⟩ := ParetoCreditVault.Audit.Common.Exec.blockTimestamp_inv hnow
  obtain rfl := hs2.symm
  ggetK eed heed
  peel _g s3 hg
  obtain ⟨_, hs3⟩ := checkNotAllowed_success hg
  obtain rfl := hs3.symm
  peel snd s4 hsnd
  obtain ⟨rfl, hs4⟩ := msgSender_inv hsnd
  obtain rfl := hs4.symm
  peel al s5 hal
  obtain ⟨hal1, hal2⟩ := isWalletAllowed_true (by simpa using hkey) hal
  obtain rfl := hal2.symm
  subst hal1
  rw [if_pos rfl] at h
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨_, ht⟩ := pure_success.mp h
    subst ht
    exact Nat.le_refl _
  · rw [if_neg hz] at h
    peel ts s6 hts
    obtain ⟨_, hts6⟩ := trancheSupply_inv hts
    obtain ⟨c0, r0, rfl⟩ := frame_withJ hts6
    simp only [withJ_withJ] at h
    peel _n s7 hn
    obtain ⟨_, hns⟩ := checkNotAllowed_success hn
    obtain rfl := hns.symm
    peel _sk s8 hskim
    have hJs := skim_success (href_of_keep href (keep_withJ s e_sf c0 r0)) (hw.withJ') hskim
    rw [skimState_withJ] at hJs
    obtain ⟨e0, c0', r0', rfl⟩ := hJs.of_withJ.exists'
    have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := fun e =>
      hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
    have hkS : AddrKeep s (skimState s tok) := keep_underlyingsTo s _ _ hAB
    have hwS := (hw.of_keep hkS).withJ' (e := e0) (c := c0') (r := r0')
    have hrefS := href_of_keep href (hkS.trans (keep_withJ _ e0 c0' r0'))
    peel _gd s9 hgd
    obtain ⟨e1, c1, r1, rfl⟩ := (frame_jrnl (guarded_frame hrefS hwS hgd)).of_withJ.exists'
    have hwS1 := (hw.of_keep hkS).withJ' (e := e1) (c := c1) (r := r1)
    peel acc s10 hacc
    obtain ⟨-, -, hJu⟩ := epochUpdateAccounting_success (cdo := s.thisAddress) href hwS1.ne_strat hwS1.ne_tok
      hwS1.strat_ne_tok hwS1.stratTok_eq hwS1.tok_eq hacc
    rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hJu
    have hJu' : Jrnl (epochPrelude s strat tok) s10 := hJu.of_withJ
    obtain ⟨e2, c2, r2, rfl⟩ := hJu'.exists'
    have hkU : AddrKeep s (epochPrelude s strat tok) := epochPrelude_keep hw
    have hwU := (hw.of_keep hkU).withJ' (e := e2) (c := c2) (r := r2)
    peel slf s11 hslf
    obtain ⟨hslfv, hs11⟩ := contractAddress_inv hslf
    obtain rfl := hs11.symm
    rw [withJ_thisAddress] at hslfv
    subst hslfv
    peel _tf s12 htf
    have hJ1 := transferUnderlyingsFrom_success (ctx := ctx)
      (fun e => hwU.ne_tok (e.trans hwU.tok_eq)) htf
    rw [underlyingsFromState_withJ] at hJ1
    obtain ⟨e3, c3, r3, rfl⟩ := hJ1.of_withJ.exists'
    have hwU0 := hw.of_keep hkU
    have hABU : (epochPrelude s strat tok).thisAddress.toNat ≠
        ((epochPrelude s strat tok).readAddrSlot tokenAddrSlot).toNat := fun e =>
      hwU0.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hwU0.tok_eq)))
    have hk1 := hkU.trans (keep_underlyingsFrom (epochPrelude s strat tok) s.sender
      (epochPrelude s strat tok).thisAddress amount hABU)
    have hwX := (hw.of_keep hk1).withJ' (e := e3) (c := c3) (r := r3)
    have hthisX : (withJ (underlyingsFromState (epochPrelude s strat tok) s.sender
        (epochPrelude s strat tok).thisAddress amount) e3 c3 r3).thisAddress = s.thisAddress := hk1.this_eq
    have hsndX : s.sender = (withJ (underlyingsFromState (epochPrelude s strat tok) s.sender
        (epochPrelude s strat tok).thisAddress amount) e3 c3 r3).sender := hk1.sender_eq.symm
    have hmono := ddTail_expectedInterest_mono (ctx := ctx) (tr := tr) (amount := amount)
      (now := now) (ts := ts) (snd := s.sender) hwX (by rw [hthisX]; exact hne_tr) hsndX h
    rw [withJ_readSlot] at hmono
    change ((ddReceived s strat tok amount).readSlot expectedEpochInterestSlot).val ≤ _ at hmono
    rw [ddReceived_expectedInterest amount hw] at hmono
    exact hmono

theorem depositDuringEpoch_expectedInterest_mono_keyring
    {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    (s.readSlot expectedEpochInterestSlot).val ≤ (t.readSlot expectedEpochInterestSlot).val := by
  let kctx := Keyring.context ctx allowed fails
  have hrefK := Keyring.context_refines href allowed fails
  unfold IdleCDOEpochVariantKeyring.depositDuringEpoch at h
  gaddrK aaT haa
  ggetK e2 h2
  ggetK e3 h3
  have hc1b : (tr != aaT || e2 != 0 || e3 != 0) = false := by
    by_cases hb0 : (tr != aaT || e2 != 0 || e3 != 0) = true
    · rw [if_pos hb0] at h
      peel _rev _sr hrev
      exact absurd hrev revertCustomError_not_success
    · exact Bool.eq_false_iff.mpr hb0
  rw [hc1b] at h
  simp only [Bool.false_eq_true, if_false, pure_bind_c] at h
  have htr0 : tr = aaT := by
    by_cases htr_eq : tr = aaT
    · exact htr_eq
    · have hne_b : (tr != aaT) = true := bne_iff_ne.mpr htr_eq
      simp [hne_b] at hc1b
  have htr : tr = aa ∨ tr = bb := Or.inl (htr0.trans (haa.trans hw.aa_eq))
  have hne_tr : s.thisAddress ≠ tr := by
    rw [htr0.trans (haa.trans hw.aa_eq)]
    exact hw.ne_aa
  gaddrK st hst
  have hst' : st = strat := hst.trans hw.strat_eq
  rw [hst'] at h
  rw [show IdleCDOEpochVariantKeyring._isSingleTrancheFixedRate = IdleCDOEpochVariant._isSingleTrancheFixedRate from rfl] at h
  peel sf s_sf hsf
  obtain ⟨_, hsfj⟩ := isSingleTrancheFixedRate_value hw.ne_strat hsf
  obtain ⟨e_sf, c_sf, r_sf, rfl⟩ := hsfj.exists'
  ggetK e6 h6
  peel now s2 hnow
  obtain ⟨hnowv, hs2⟩ := ParetoCreditVault.Audit.Common.Exec.blockTimestamp_inv hnow
  obtain rfl := hs2.symm
  ggetK eed heed
  peel _g s3 hg
  obtain ⟨_, hs3⟩ := checkNotAllowed_success hg
  obtain rfl := hs3.symm
  peel snd s4 hsnd
  obtain ⟨rfl, hs4⟩ := msgSender_inv hsnd
  obtain rfl := hs4.symm
  peel al s5 hal
  obtain ⟨_, cg, rg, hhal⟩ := Keyring.wallet_success ctx allowed fails s.sender hal
  rw [withCallsRd_withJ] at hhal
  subst hhal
  have htal : al = true := by
    cases he : al
    · rw [he, if_neg (by decide)] at h
      peel err se herr
      exact absurd herr revertCustomError_not_success
    · rfl
  rw [htal, if_pos rfl] at h
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨_, ht⟩ := pure_success.mp h
    subst ht
    exact Nat.le_refl _
  · rw [if_neg hz] at h
    peel ts s6 hts
    obtain ⟨_, hts6⟩ := trancheSupply_inv hts
    obtain ⟨c0, r0, rfl⟩ := frame_withJ hts6
    simp only [withJ_withJ] at h
    peel _n s7 hn
    obtain ⟨_, hns⟩ := checkNotAllowed_success hn
    obtain rfl := hns.symm
    peel _sk s8 hskim
    have hJs := skim_success (href_of_keep hrefK (keep_withJ s e_sf c0 r0)) (hw.withJ') hskim
    rw [skimState_withJ] at hJs
    obtain ⟨e0, c0', r0', rfl⟩ := hJs.of_withJ.exists'
    have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := fun e =>
      hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
    have hkS : AddrKeep s (skimState s tok) := keep_underlyingsTo s _ _ hAB
    have hwS := (hw.of_keep hkS).withJ' (e := e0) (c := c0') (r := r0')
    have hrefS := href_of_keep hrefK (hkS.trans (keep_withJ _ e0 c0' r0'))
    peel _gd s9 hgd
    obtain ⟨e1, c1, r1, rfl⟩ := (frame_jrnl (guarded_frame hrefS hwS hgd)).of_withJ.exists'
    have hwS1 := (hw.of_keep hkS).withJ' (e := e1) (c := c1) (r := r1)
    peel acc s10 hacc
    obtain ⟨-, -, hJu⟩ := epochUpdateAccounting_success (cdo := s.thisAddress) hrefK hwS1.ne_strat hwS1.ne_tok
      hwS1.strat_ne_tok hwS1.stratTok_eq hwS1.tok_eq hacc
    rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hJu
    have hJu' : Jrnl (epochPrelude s strat tok) s10 := hJu.of_withJ
    obtain ⟨e2, c2, r2, rfl⟩ := hJu'.exists'
    have hkU : AddrKeep s (epochPrelude s strat tok) := epochPrelude_keep hw
    have hwU := (hw.of_keep hkU).withJ' (e := e2) (c := c2) (r := r2)
    peel slf s11 hslf
    obtain ⟨hslfv, hs11⟩ := contractAddress_inv hslf
    obtain rfl := hs11.symm
    rw [withJ_thisAddress] at hslfv
    subst hslfv
    peel _tf s12 htf
    have hJ1 := transferUnderlyingsFrom_success (ctx := kctx)
      (fun e => hwU.ne_tok (e.trans hwU.tok_eq)) htf
    rw [underlyingsFromState_withJ] at hJ1
    obtain ⟨e3, c3, r3, rfl⟩ := hJ1.of_withJ.exists'
    have hwU0 := hw.of_keep hkU
    have hABU : (epochPrelude s strat tok).thisAddress.toNat ≠
        ((epochPrelude s strat tok).readAddrSlot tokenAddrSlot).toNat := fun e =>
      hwU0.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hwU0.tok_eq)))
    have hk1 := hkU.trans (keep_underlyingsFrom (epochPrelude s strat tok) s.sender
      (epochPrelude s strat tok).thisAddress amount hABU)
    have hwX := (hw.of_keep hk1).withJ' (e := e3) (c := c3) (r := r3)
    have hthisX : (withJ (underlyingsFromState (epochPrelude s strat tok) s.sender
        (epochPrelude s strat tok).thisAddress amount) e3 c3 r3).thisAddress = s.thisAddress := hk1.this_eq
    have hsndX : s.sender = (withJ (underlyingsFromState (epochPrelude s strat tok) s.sender
        (epochPrelude s strat tok).thisAddress amount) e3 c3 r3).sender := hk1.sender_eq.symm
    have hmono := ddTail_expectedInterest_mono (ctx := kctx) (tr := tr) (amount := amount)
      (now := now) (ts := ts) (snd := s.sender) hwX (by rw [hthisX]; exact hne_tr) hsndX h
    rw [withJ_readSlot] at hmono
    change ((ddReceived s strat tok amount).readSlot expectedEpochInterestSlot).val ≤ _ at hmono
    rw [ddReceived_expectedInterest amount hw] at hmono
    exact hmono

theorem ddState_allowBB_zero {strat tok aa bb : Address} {s : ContractState}
    (tr : Address) (amount : Uint256)
    (hw : CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr)
    (hbb0 : s.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0) :
    (ddState s strat tok tr amount).readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0 := by
  by_cases hz : (amount == 0) = true
  · unfold ddState; rw [if_pos hz]; exact hbb0
  · rw [readSlot_eq_sw,
      ddState_slot_X2 (tr := tr) amount hw htr hz _ (by decide),
      ddX2_slot_other s strat tok tr amount _ _ (by decide) (by decide),
      ddReceived_slot]
    unfold epochPrelude updateAccountingState
    dsimp only
    rw [ContractState.storageWords_writeSlot, if_neg (by simp; decide),
      ContractState.storageWords_writeSlot, if_neg (by simp; decide)]
    split
    · unfold sdEpoch
      rw [ContractState.storageWords_writeSlot, if_neg (by simp; decide),
        ContractState.storageWords_writeSlot]
      simp
    · unfold uaNavState
      rw [ContractState.storageWords_writeSlot, if_neg (by simp; decide),
        ContractState.storageWords_writeSlot, if_neg (by simp; decide),
        ContractState.storageWords_writeSlot, if_neg (by simp; decide),
         ← readSlot_eq_sw]
      first
      | rw [managementAccruedState_readSlot _ _ _ (by decide) (by decide) (by decide)]
      | rw [uaFeeState_readSlot _ _ _ _ (by decide) (by decide) (by decide)]
      unfold skimState
      rw [readSlot_eq_sw,
        underlyingsTo_frame s _ _ _ (by simp [OwnAlias]) (by simp [WfKey]) (by simp),
        ← readSlot_eq_sw]
      exact hbb0

theorem ddState_unchanged_slot {strat tok aa bb tr : Address} {s : ContractState}
    (amount : Uint256) (hw : CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr)
    (n : Nat)
    (hn : n = IdleCDOEpochVariant.isEpochRunning.slot ∨
      n = IdleCDOEpochVariant.allowAAWithdrawRequest.slot ∨
      n = IdleCDOEpochVariant.pendingWithdrawFees.slot) :
    (ddState s strat tok tr amount).readSlot n = s.readSlot n := by
  rw [readSlot_eq_sw, readSlot_eq_sw]
  refine ddState_frame amount hw htr (.slot n) (by simp [OwnAlias]) (by simp [WfKey]) ?_
  rcases hn with rfl | rfl | rfl
  all_goals
    simp [DdW, DdW1, AccW, SkimW,
      IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.allowAAWithdrawRequest,
      IdleCDOEpochVariant.pendingWithdrawFees,
      pausedSlot, trancheAPRSplitRatioSlot, priceAASlot, priceBBSlot,
      lastNAVAASlot, lastNAVBBSlot, unclaimedFeesSlot, skipDefaultCheckSlot,
      allowBBWithdrawRequestSlot, latestHarvestBlockSlot, expectedEpochInterestSlot,
      pendingManagementFeesSlot]
    decide

end ParetoCreditVault.Audit.Verity.Source.FeeFloorShardDeposit

namespace ParetoCreditVault.Audit.Verity.Source
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Interest1Stop
open ParetoCreditVault.Audit.Verity.Source.FeeFloorShardDeposit

theorem feeFloorDeposit_proved : Pending.FeeFloorDeposit := by
  constructor
  · intro ctx strat tok aa bb amount tr s t v href hw hkey hff h hrun_t
    obtain ⟨htr0, -, -, -, hJ⟩ := Steps.depositDuringEpoch_success href hw hkey h
    have hne : s.thisAddress ≠ tr := by
      rcases htr0 with e | e
      · rw [e]; exact hw.ne_aa
      · rw [e]; exact hw.ne_bb
    have hrun_eq : t.readSlot IdleCDOEpochVariant.isEpochRunning.slot =
        s.readSlot IdleCDOEpochVariant.isEpochRunning.slot := by
      rw [readSlot_eq_sw, hJ.sw, ← readSlot_eq_sw]
      exact ddState_unchanged_slot amount hw hne _ (Or.inl rfl)
    have hrun_s : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
      rw [← hrun_eq]; exact hrun_t
    obtain ⟨haa_s, hbb_s, hle_s⟩ := hff hrun_s
    have haa_t : t.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot = 0 := by
      rw [readSlot_eq_sw, hJ.sw, ← readSlot_eq_sw,
        ddState_unchanged_slot amount hw hne _ (Or.inr (Or.inl rfl))]
      exact haa_s
    have hbb_t : t.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0 := by
      rw [readSlot_eq_sw, hJ.sw, ← readSlot_eq_sw]
      exact ddState_allowBB_zero tr amount hw hne hbb_s
    have hpf_t : t.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot =
        s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot := by
      rw [readSlot_eq_sw, hJ.sw, ← readSlot_eq_sw]
      exact ddState_unchanged_slot amount hw hne _ (Or.inr (Or.inr rfl))
    have hmono := depositDuringEpoch_expectedInterest_mono_base href hw hkey h
    refine ⟨haa_t, hbb_t, ?_⟩
    rw [hpf_t]
    exact Nat.le_trans hle_s hmono
  · intro ctx allowed fails strat tok aa bb amount tr s t v href hw hff h hrun_t
    obtain ⟨htr0, -, -, -, hJ⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hw h
    have hne : s.thisAddress ≠ tr := by
      rcases htr0 with e | e
      · rw [e]; exact hw.ne_aa
      · rw [e]; exact hw.ne_bb
    have hrun_eq : t.readSlot IdleCDOEpochVariant.isEpochRunning.slot =
        s.readSlot IdleCDOEpochVariant.isEpochRunning.slot := by
      rw [readSlot_eq_sw, hJ.sw, ← readSlot_eq_sw]
      exact ddState_unchanged_slot amount hw hne _ (Or.inl rfl)
    have hrun_s : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
      rw [← hrun_eq]; exact hrun_t
    obtain ⟨haa_s, hbb_s, hle_s⟩ := hff hrun_s
    have haa_t : t.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot = 0 := by
      rw [readSlot_eq_sw, hJ.sw, ← readSlot_eq_sw,
        ddState_unchanged_slot amount hw hne _ (Or.inr (Or.inl rfl))]
      exact haa_s
    have hbb_t : t.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0 := by
      rw [readSlot_eq_sw, hJ.sw, ← readSlot_eq_sw]
      exact ddState_allowBB_zero tr amount hw hne hbb_s
    have hpf_t : t.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot =
        s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot := by
      rw [readSlot_eq_sw, hJ.sw, ← readSlot_eq_sw]
      exact ddState_unchanged_slot amount hw hne _ (Or.inr (Or.inr rfl))
    have hmono := depositDuringEpoch_expectedInterest_mono_keyring href hw h
    refine ⟨haa_t, hbb_t, ?_⟩
    rw [hpf_t]
    exact Nat.le_trans hle_s hmono

end ParetoCreditVault.Audit.Verity.Source
