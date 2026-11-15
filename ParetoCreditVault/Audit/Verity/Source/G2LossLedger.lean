import ParetoCreditVault.Audit.Verity.Source.G2LossCombined

/-! Exact natural-number APR0 pending-ledger delta. The checked addition is
derived from generated preparation success; no extra arithmetic-bound premise. -/
namespace ParetoCreditVault.Audit.Verity.Source.G2LossLedger
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Invariant
open Cdo Strategy Steps StepsCdo

/-- Successful checked APR0 commit adds exactly net interest in Nat. -/
theorem commit_pending_delta {principal adjusted net expected : Uint256}
    {s t : ContractState} {result : Uint256 × Uint256}
    (h : apr0Commit principal adjusted net expected PUnit.unit s = .success result t) :
    (t.readSlot IdleCreditVault.pendingWithdraws.slot).val =
      (s.readSlot IdleCreditVault.pendingWithdraws.slot).val + net.val := by
  have ht := (apr0Commit_success h).2
  rw [ht]
  unfold apr0CommitState
  simp only [apr0Commit] at h
  split at h
  · rename_i hn
    rw [if_pos hn]
    peel pending s1 hpending
    obtain ⟨hv, rfl⟩ := getStorage_inv hpending
    rw [hv] at h
    peel next s2 hnext
    obtain ⟨ha, _⟩ := addU_success.mp hnext
    have hnval := Loss1Full.checkedAdd_nat ha
    rw [request_add_value ha] at hnval
    simpa [ContractState.readSlot, ContractState.storage,
      ContractState.writeSlot, ContractState.writeMapUint,
      IdleCreditVault.pendingWithdraws, IdleCreditVault.apr0TotalPrincipal] using hnval
  · rename_i hn
    rw [if_neg hn]
    have hz : net = 0 := by simpa only [bne_iff_ne, not_not] using hn
    simp [hz, ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
      IdleCreditVault.pendingWithdraws, IdleCreditVault.apr0TotalPrincipal]

set_option maxHeartbeats 2000000 in
theorem allocate_pending_delta {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {principal tvl pendingFees adjusted expected : Uint256}
    {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (h : apr0Allocate ctx cdo principal tvl pendingFees adjusted expected s = .success result t) :
    let out := apr0Allocation principal tvl pendingFees adjusted expected
      (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.fee.slot))
    (t.readSlot IdleCreditVault.pendingWithdraws.slot).val =
      (s.readSlot IdleCreditVault.pendingWithdraws.slot).val + out.1.val := by
  dsimp only
  unfold apr0Allocation
  simp only [apr0Allocate] at h
  split at h
  · rename_i hg
    rw [if_pos hg]
    peel netOfFees s1 hnetOfFees
    obtain ⟨hn, hs1⟩ := subU_success.mp hnetOfFees
    subst s1
    have hnv := request_sub_value hn
    rw [hnv] at h
    peel total s2 htotal
    obtain ⟨ha, hs2⟩ := addU_success.mp htotal
    subst s2
    have hav := request_add_value ha
    rw [hav] at h
    split at h
    · rename_i ht
      rw [if_pos ht]
      peel prod s3 hprod
      obtain ⟨hm, hs3⟩ := mulU_success.mp hprod
      subst s3
      have hmv := request_mul_value hm
      rw [hmv] at h
      peel gross s4 hgross
      obtain ⟨hd, hs4⟩ := divU_success.mp hgross
      subst s4
      have hdv := request_div_value hd
      rw [hdv] at h
      split at h
      · rename_i hgr
        rw [if_pos hgr]
        peel fee u hfee
        unfold IdleCreditVault._cdoFee at hfee
        obtain ⟨feeWord, uf, hfeeRead, hfeeReturn⟩ := bind_success.mp hfee
        have hfv := request_linkedWord_read href (fld := IdleCDOEpochVariant.fee)
          (fun w => rfl) (by simp [Links.paretoLinks, Links.cdoLinks]) hne hfeeRead
        obtain ⟨c, r, huf⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hfeeRead
        obtain ⟨hfr, hur⟩ := pure_success.mp hfeeReturn
        have hu : u = withCallsRd s c r := hur.symm.trans huf
        rw [hu] at h
        have hfeeValue := hfr.symm.trans hfv
        rw [hfeeValue] at h
        peel feeProd s5 hfeeProd
        obtain ⟨hfm, hs5⟩ := mulU_success.mp hfeeProd
        subst s5
        have hfmv := request_mul_value hfm
        rw [hfmv] at h
        peel apr0Fee s6 hapr0Fee
        obtain ⟨hfd, hs6⟩ := divU_success.mp hapr0Fee
        subst s6
        have hfdv := request_div_value hfd
        rw [hfdv] at h
        peel net s7 hnet
        obtain ⟨hns, hs7⟩ := subU_success.mp hnet
        subst s7
        have hnsv := request_sub_value hns
        rw [hnsv] at h
        peel adj s8 hadj
        obtain ⟨had, hs8⟩ := addU_success.mp hadj
        subst s8
        have hadv := request_add_value had
        rw [hadv] at h
        peel exp s9 hexp
        obtain ⟨hes, hs9⟩ := subU_success.mp hexp
        subst s9
        have hesv := request_sub_value hes
        rw [hesv] at h
        peelu
        simpa only [withCallsRd_readSlot] using commit_pending_delta h
      · rename_i hgr
        rw [if_neg hgr]
        peelu
        exact commit_pending_delta h
    · rename_i ht
      rw [if_neg ht]
      peelu
      exact commit_pending_delta h
  · rename_i hg
    rw [if_neg hg]
    peelu
    exact commit_pending_delta h

theorem ready_pending_delta {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {tvl pendingFees expected : Uint256}
    {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hP : s.readSlot IdleCreditVault.apr0TotalPrincipal.slot ≠ 0)
    (h : apr0Ready ctx cdo tvl pendingFees expected s = .success result t) :
    let principal := s.readSlot IdleCreditVault.apr0TotalPrincipal.slot
    let out := apr0Allocation principal tvl pendingFees pendingFees expected
      (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.fee.slot))
    (t.readSlot IdleCreditVault.pendingWithdraws.slot).val =
      (s.readSlot IdleCreditVault.pendingWithdraws.slot).val + out.1.val := by
  simp only [apr0Ready] at h
  peel principal s1 hp
  obtain ⟨hpv, hs1⟩ := getStorage_inv hp
  subst s1
  rw [hpv] at h
  have hpne : (s.readSlot IdleCreditVault.apr0TotalPrincipal.slot == 0) = false :=
    beq_eq_false_iff_ne.mpr hP
  simp only [hpne, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel apr s2 hapr
  obtain ⟨-, hs2⟩ := getStorage_inv hapr
  subst s2
  split at h
  · peel ignored u hrevert
    exact absurd hrevert revertCustomError_not_success
  · exact allocate_pending_delta href hne h


set_option maxHeartbeats 2000000 in
theorem prepare_pending_delta {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {interest : Uint256} {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hC : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hP : s.readSlot IdleCreditVault.apr0TotalPrincipal.slot ≠ 0)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.token.slot = tok)
    (h : IdleCreditVault.prepareStopEpochWithApr0 ctx interest s = .success result t) :
    (t.readSlot IdleCreditVault.pendingWithdraws.slot).val =
      (s.readSlot IdleCreditVault.pendingWithdraws.slot).val +
        (apr0PreparationValues s cdo strat tok interest).1.val := by
  rw [apr0Prepare_segments, apr0Entry_ready] at h
  simp only [apr0EntryReady, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoExpectedEpochInterest,
    bind_assoc_c, pure_bind_c] at h
  peel sender s1 hsender
  obtain ⟨-, hs1⟩ := msgSender_inv hsender
  subst s1
  peel cd s2 hcd
  obtain ⟨hcdv, hs2⟩ := getStorageAddr_inv hcd
  subst s2
  subst cd
  peel ignored s3 hauth
  split at hauth
  · exact absurd hauth revertCustomError_not_success
  obtain ⟨-, hs3⟩ := pure_success.mp hauth
  subst s3
  gaddrK cd hcd
  rw [hC] at hcd
  subst cd
  peel pendingFees s4 hfees
  have hfv := request_linkedWord_read href (fld := IdleCDOEpochVariant.pendingWithdrawFees)
    (fun w => rfl) (by simp [Links.paretoLinks, Links.cdoLinks]) hne hfees
  obtain ⟨c4, r4, hs4⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hfees
  subst s4
  rw [hfv] at h
  peel tvl s5 htvl
  obtain ⟨hval, c5, r5, hs5⟩  := apr0CdoTvl_value (s := withCallsRd s c4 r4) href hne hcs hct hst hST hTok htvl
  subst s5
  change tvl = apr0Tvl s cdo strat tok at hval
  rw [hval] at h
  have finish (e c r)
      (hready : apr0Ready ctx cdo (apr0Tvl s cdo strat tok)
        (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.pendingWithdrawFees.slot))
        (apr0Expected s cdo interest) (withJ s e c r) = .success result t) :
      (t.readSlot IdleCreditVault.pendingWithdraws.slot).val =
        (s.readSlot IdleCreditVault.pendingWithdraws.slot).val +
          (apr0PreparationValues s cdo strat tok interest).1.val := by
    have hd := ready_pending_delta (s := withJ s e c r) href hne hP hready
    exact hd
  by_cases hi : interest > 1
  · rw [if_pos hi] at h
    apply finish s.events c5 r5
    simpa only [apr0Expected, if_pos hi, withCallsRd, withJ] using h
  · rw [if_neg hi] at h
    peel expected s6 hexpected
    have hev := request_linkedWord_read (e := withCallsRd (withCallsRd s c4 r4) c5 r5) href (fld := IdleCDOEpochVariant.expectedEpochInterest)
      (fun w => rfl) (Links.paretoLinks_expectedEpochInterest cdo strat tok) hne hexpected
    obtain ⟨c6, r6, hs6⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hexpected
    subst s6
    rw [hev] at h
    apply finish s.events c6 r6
    simpa only [apr0Expected, if_neg hi, withCallsRd, withJ] using h


/-- The CDO's actual mutable preparation hop has the same checked Nat delta. -/
theorem hop_pending_delta {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest : Uint256} {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (h : IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat interest s = .success result t) :
    (t.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)).val =
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)).val +
        (stopPrepareApr0HopValues s strat tok interest).1.val := by
  unfold IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0
    IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved at h
  peel value u hhop
  obtain ⟨_, rfl⟩ := pure_success.mp h
  obtain ⟨post, hb, rfl⟩ := (hopCall_success hI.base.this_ne_strat).mp hhop
  have hwrap : IdleCreditVault.prepareStopEpochWithApr0 ctx interest
      (s.enterHop s.thisAddress strat) = .success value post := by
    simp only [IdleCreditVault.prepareStopEpochWithApr0, Verity.bind, Bind.bind,
      hb, Verity.pure, Pure.pure]
  have hc : (s.enterHop s.thisAddress strat).readAddrSlot IdleCreditVault.idleCDO.slot = s.thisAddress := hC
  have hp : (s.enterHop s.thisAddress strat).readSlot IdleCreditVault.apr0TotalPrincipal.slot ≠ 0 := hP
  have hd := prepare_pending_delta (s := s.enterHop s.thisAddress strat)
    (cdo := s.thisAddress) (strat := strat) (tok := tok) href hI.base.this_ne_strat.symm hc hp
    hI.base.this_ne_strat hI.base.this_ne_tok hI.base.tok_ne_strat.symm
    (by change ((s.enterHop s.thisAddress strat).enterHop strat s.thisAddress).readAddrSlot _ = strat; rw [stopHop_back_readAddrSlot]; exact hST)
    (by change ((s.enterHop s.thisAddress strat).enterHop strat s.thisAddress).readAddrSlot _ = tok; rw [stopHop_back_readAddrSlot]; exact hI.base.tok_eq) hwrap
  rw [ContractState.exitHop_contractSlot_callee]
  exact hd

set_option maxHeartbeats 3000000 in
/-- Full preparation segment: skimming and harmless journal changes preserve
entry slot 211, so its increment is exactly the computed APR0 net interest. -/
theorem s1_pending_delta {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr interest loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hL : loss ≠ 0)
    (h : stopS1 ctx apr interest loss false strat
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) s = .success () t) :
    ((G2LossCombined.preparation s strat tok interest).storageWords
      (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)).val =
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)).val +
        (G2LossCombined.prepared s strat tok interest).1.val := by
  have hlb : (loss != 0) = true := bne_iff_ne.mpr hL
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, hlb, if_true, pure_bind_c] at h
  peel ignored v hskim
  have hj := stopSkim_success href hI hskim
  have hf := stop_skim_frame (strat := strat) (tok := tok) (aa := aa) ctx s ignored v hI hskim
  have hk := (keep_stopSkim hI).of_jrnl hj
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success interest v hf.2.base.pb0] at hresolve
  obtain ⟨hresolved, hw⟩ := ContractResult.success.inj hresolve
  subst resolved
  subst w
  peel isProg w0 hprog
  obtain ⟨hisProg, hw0⟩ := getStorage_inv hprog
  subst isProg
  subst w0
  rw [hf.2.base.pb0] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false, Bool.false_or, pure_bind_c] at h
  by_cases hi0 : interest = 0
  · subst interest
    have h0b : ((0 : Uint256) != 0) = false := by decide
    simp only [h0b, IdleCDOEpochVariant._checkNotAllowed, Bool.false_eq_true, if_false, pure_bind_c] at h
    peel wroteExp v1 hwrote
    have hv1 := setStorage_inv hwrote
    subst v1
    have hj1 : Jrnl (lossSkimState s tok)
        (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
          (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) :=
      hj.write _ _
    have hf1 := stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
      IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (by simp [stopKeep]) (by decide) v hf.2
    have hk1 : AddrKeep s (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) :=
      hk.trans (AddrKeep.writeSlot _ _ _)
    have hc1 : stratTok (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) strat IdleCreditVault.idleCDO.slot =
        (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
          (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)).thisAddress := by
      unfold stratTok
      rw [hk1.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
        (natne hI.base.this_ne_strat.symm), hk1.this_eq]
      exact hC
    have hp1 : (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)).storageWords
        (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
      change v.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0
      obtain ⟨e, c, r, hv⟩ := hj.exists'
      rw [hv, withJ_storageWords, stopSkim_stratSlot hI]
      exact hP
    peel isProg2 w2 hprog2
    obtain ⟨hisProg2, hw2⟩ := getStorage_inv hprog2
    subst isProg2
    subst w2
    rw [hf1.2.base.pb0] at h
    simp only [bne_self_eq_false] at h
    change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat 0 >>= _)
      (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) = .success () t at h
    peel result z hprepare
    have hd := hop_pending_delta (href_of_keep href hk1) hf1.2 hc1
      ((hf1.1.addr_eq _).trans ((hf.1.addr_eq _).trans hST)) hp1 hprepare
    have hpost := (stopPrepareApr0Hop_success (href_of_keep href hk1) hf1.2 hc1
      ((hf1.1.addr_eq _).trans ((hf.1.addr_eq _).trans hST)) hp1 hprepare).2
    rw [hpost.sw] at hd
    obtain ⟨e, c, r, hv1⟩ := hj1.exists'
    have hsl : (lossSkimState s tok).storageWords
        (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
        s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
      unfold lossSkimState
      change (skimState s tok).storageWords
        (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) = _
      exact stopSkim_stratSlot hI _
    rw [hv1, stopPrepareApr0HopState_withJ, stopPrepareApr0HopValues_withJ,
      withJ_storageWords, withJ_storageWords, hsl] at hd
    exact hd
  · have hib : (interest != 0) = true := bne_iff_ne.mpr hi0
    simp only [hib, IdleCDOEpochVariant._checkNotAllowed, if_true] at h
    peel rev w1 hrev
    exact False.elim (revertCustomError_not_success hrev)

/-- Generated stop success transports the checked APR0 delta through S0. -/
theorem internal_pending_delta {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr interest loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hbranch : interest = 0 ∨ (apr = 0 ∧ interest > 1))
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t) :
    ((G2LossCombined.preparation s strat tok interest).storageWords
      (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)).val =
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)).val +
        (G2LossCombined.prepared s strat tok interest).1.val := by
  rw [stopEpoch_segments] at h
  have hx : ∃ u, Jrnl s u ∧
      stopS1 ctx apr interest loss false strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) u =
        .success () t := by
    rcases hbranch with hz | ⟨ha, hi⟩
    · subst interest
      exact stopS0_loss_success hI h
    · subst apr
      exact G2LossOverride.stopS0_override_loss_success hi hI h
  obtain ⟨u, hj, h1⟩ := hx
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  have h1' : stopS1 ctx apr interest loss false strat
      ((withJ s e c r).readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (withJ s e c r) = .success () t := h1
  have hd := s1_pending_delta (href_of_keep href (keep_withJ s e c r)) hiu hC hST hP hL h1'
  simpa only [G2LossCombined.preparation_withJ, G2LossCombined.prepared_withJ,
    withJ_storageWords] using hd

/-- Public positive-loss preparation Q is the real entry receipt ledger plus
computed APR0 net interest, using checked success rather than a no-wrap premise. -/
theorem stopEpochWithDuration_pending_ledger (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr interest duration loss : Uint256} {t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : s.storageWords (.contractSlot (strategyOf s).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hbranch : interest = 0 ∨ interest > 1) (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) :
    ((G2LossCombined.preparation s (strategyOf s) (tokenOf s) interest).storageWords
      (.contractSlot (strategyOf s).toNat IdleCreditVault.pendingWithdraws.slot)).val =
      G2Loss.normalQ s + openAPR0Sum s +
        (G2LossCombined.prepared s (strategyOf s) (tokenOf s) interest).1.val := by
  obtain ⟨u, hu, _⟩ := stopEpoch_duration_success ctx apr interest duration loss s t h
  have hb : interest = 0 ∨ (apr = 0 ∧ interest > 1) := by
    rcases hbranch with hz | ho
    · exact Or.inl hz
    · exact Or.inr ⟨(G2Loss.fixed_override_guard s hi ho h).2, ho⟩
  have hd := internal_pending_delta href (deployment_stopInv hi.deployment)
    hi.deployment.cdo.strat_cdo hi.deployment.cdo.stratTok_eq hP hb hL hu
  have he := G2Loss.successful_stop_entry_ledger s hi hu
  rw [Loss1Full.pendingBasis_entry (deployment_stopInv hi.deployment)] at he
  rw [he] at hd
  exact hd

/-- The allocation predicate with Q explicitly identified by receipts and
checked APR0 net interest, for both zero and fixed override branches. -/
theorem stopEpochWithDuration_receipt_allocation (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr interest duration loss : Uint256} {t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : s.storageWords (.contractSlot (strategyOf s).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hbranch : interest = 0 ∨ interest > 1) (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) :
    let p := G2LossCombined.combinedPrefix s (strategyOf s) (tokenOf s) interest
    let w := p.enterHop p.thisAddress (strategyOf s)
    let q := G2Loss.normalQ s + openAPR0Sum s +
      (G2LossCombined.prepared s (strategyOf s) (tokenOf s) interest).1.val
    Spec.ExplicitLossAllocation loss.val q
      (lossActiveBasisValue w p.thisAddress (strategyOf s) (tokenOf s)).val
      (q - (stopLossPreviewValue p (strategyOf s) (tokenOf s) loss).1.val)
      (stopLossPreviewValue p (strategyOf s) (tokenOf s) loss).2.val := by
  have ha : Loss1Full.PrefixAllocation
      (G2LossCombined.combinedPrefix s (strategyOf s) (tokenOf s) interest)
      (strategyOf s) (tokenOf s) loss := by
    rcases hbranch with hz | ho
    · subst interest
      exact (G2LossAPR0.stopEpochWithDuration_allocation s hi href hP hL h).2
    · exact G2LossCombined.stopEpochWithDuration_allocation s hi href hP ho hL h
  have hq := stopEpochWithDuration_pending_ledger s hi href hP hbranch hL h
  change Spec.ExplicitLossAllocation _ _ _ _ _ at ha ⊢
  have hp : (((G2LossCombined.combinedPrefix s (strategyOf s) (tokenOf s) interest).enterHop
      (G2LossCombined.combinedPrefix s (strategyOf s) (tokenOf s) interest).thisAddress
      (strategyOf s)).readSlot IdleCreditVault.pendingWithdraws.slot).val =
      ((G2LossCombined.preparation s (strategyOf s) (tokenOf s) interest).storageWords
        (.contractSlot (strategyOf s).toNat IdleCreditVault.pendingWithdraws.slot)).val := rfl
  rw [hp, hq] at ha
  exact ha

end ParetoCreditVault.Audit.Verity.Source.G2LossLedger
