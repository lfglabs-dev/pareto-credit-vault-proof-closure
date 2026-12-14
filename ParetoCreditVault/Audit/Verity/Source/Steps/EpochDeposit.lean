import ParetoCreditVault.Audit.Verity.Source.Steps.EpochFrame

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-!
`Steps.depositDuringEpoch_success` / `_frame`: explicit result and post-state of the generated
`IdleCDOEpochVariant.depositDuringEpoch` (source L656-733).
-/
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

set_option hygiene false in
/-- `astepK x hx`: like `astepE` but keeps the older state name. -/
macro "astepK " x:ident hx:ident : tactic => `(tactic|
  (rw [bindM_success] at h; obtain ⟨$x, _, hsK, h⟩ := h;
   first
   | with_reducible (obtain ⟨haK, hsK'⟩ := addI_success.mp hsK; have $hx := accounting_addI_value haK; obtain rfl := hsK'.symm; clear haK hsK)
   | with_reducible (obtain ⟨haK, hsK'⟩ := subI_success.mp hsK; have $hx := accounting_subI_value haK; obtain rfl := hsK'.symm; clear haK hsK)
   | with_reducible (obtain ⟨haK, hsK'⟩ := mulI_success.mp hsK; have $hx := accounting_mulI_value haK; obtain rfl := hsK'.symm; clear haK hsK)
   | with_reducible (obtain ⟨_, _, $hx, hsK'⟩ := divI_success hsK; obtain rfl := hsK'.symm; clear hsK)
   | with_reducible (obtain ⟨haK, hsK'⟩ := addU_success.mp hsK; have $hx := request_add_value haK; obtain rfl := hsK'.symm; clear haK hsK)
   | with_reducible (obtain ⟨haK, hsK'⟩ := subU_success.mp hsK; have $hx := request_sub_value haK; obtain rfl := hsK'.symm; clear haK hsK)
   | with_reducible (obtain ⟨haK, hsK'⟩ := mulU_success.mp hsK; have $hx := request_mul_value haK; obtain rfl := hsK'.symm; clear haK hsK)
   | with_reducible (obtain ⟨haK, hsK'⟩ := divU_success.mp hsK; have $hx := request_div_value haK; obtain rfl := hsK'.symm; clear haK hsK)))

abbrev isBBDepositEnabledSlot : Nat := IdleCDOCreditVault.isBBDepositEnabled.slot
abbrev isDepositDuringEpochDisabledSlot : Nat := IdleCDOEpochVariant.isDepositDuringEpochDisabled.slot
abbrev isEpochRunningSlot : Nat := IdleCDOEpochVariant.isEpochRunning.slot

/-- The mid-epoch deposit gate: `_checkNotAllowed` / `revert NotAllowed()` triggers
exactly when this is `true`. -/
def ddGateBad (s : ContractState) (tr : Address) : Bool :=
  (tr != s.readAddrSlot aaTrancheSlot ||
    s.readSlot isDepositDuringEpochDisabledSlot != 0 || s.readSlot skipDefaultCheckSlot != 0 ||
    s.readSlot isProgrammableBorrowerSlot != 0 || s.readSlot isAYSActiveSlot != 0 ||
    s.readSlot isBBDepositEnabledSlot != 0 ||
    supplyAt s (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot) != 0 ||
    strategyUnscaledAprValue s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) == 0 ||
    s.readSlot isEpochRunningSlot == 0 || s.blockTimestamp >= s.readSlot epochEndDateSlot)

/-- Value of `IdleCDOEpochVariant._isSingleTrancheFixedRate`. -/
def ddIsSingleTrancheFixedRateValue (X : ContractState) (strat : Address) : Bool :=
  !(X.readSlot isProgrammableBorrowerSlot != 0 || X.readSlot isAYSActiveSlot != 0 ||
    X.readSlot isBBDepositEnabledSlot != 0) &&
  !(supplyAt X (X.readAddrSlot IdleCDOCreditVault.BBTranche.slot) != 0) &&
  (strategyUnscaledAprValue X strat != 0)

theorem isSingleTrancheFixedRate_value {strat : Address} {s t : ContractState} {v : Bool}
    (hne : s.thisAddress ≠ strat)
    (h : IdleCDOEpochVariant._isSingleTrancheFixedRate strat s = .success v t) :
    v = ddIsSingleTrancheFixedRateValue s strat ∧ Jrnl s t := by
  unfold IdleCDOEpochVariant._isSingleTrancheFixedRate at h
  ggetK pb hpb
  ggetK ays hays
  ggetK bbe hbbe
  by_cases h1 : (pb != 0 || ays != 0 || bbe != 0) = true
  · rw [if_pos h1] at h
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    refine ⟨?_, Jrnl.refl _⟩
    unfold ddIsSingleTrancheFixedRateValue
    rw [hpb, hays, hbbe] at h1
    have h1' : (s.readSlot isProgrammableBorrowerSlot != 0 || s.readSlot isAYSActiveSlot != 0 ||
        s.readSlot isBBDepositEnabledSlot != 0) = true := h1
    simp [h1']
  · rw [if_neg h1] at h
    gaddrK bbT hbbT
    peel bbs s1 hbbs
    obtain ⟨hbbsv, c0, r0, rfl⟩ := trancheSupply_inv hbbs
    by_cases h2 : (bbs != 0) = true
    · rw [if_pos h2] at h
      obtain ⟨rfl, rfl⟩ := pure_success.mp h
      refine ⟨?_, frame_jrnl ⟨c0, r0, rfl⟩⟩
      unfold ddIsSingleTrancheFixedRateValue
      rw [hpb, hays, hbbe] at h1
      rw [hbbsv, hbbT] at h2
      have h2' : (supplyAt s (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot) != 0) = true := h2
      simp [h2']
    · rw [if_neg h2] at h
      simp only [IdleCDOEpochVariant._getUnscaledApr, bind_assoc_c, pure_bind_c] at h
      peel apr s2 hapr
      obtain ⟨haprv, haprj⟩ := strategyUnscaledApr_value (by exact hne) hapr
      obtain ⟨rfl, rfl⟩ := pure_success.mp h
      obtain ⟨e2, c2, r2, rfl⟩ := haprj.exists'
      refine ⟨?_, rfl⟩
      unfold ddIsSingleTrancheFixedRateValue
      rw [hpb, hays, hbbe] at h1
      rw [hbbsv, hbbT] at h2
      have h1' : (s.readSlot isProgrammableBorrowerSlot != 0 || s.readSlot isAYSActiveSlot != 0 ||
          s.readSlot isBBDepositEnabledSlot != 0) = false := Bool.eq_false_iff.mpr h1
      have h2' : (supplyAt s (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot) != 0) = false :=
        Bool.eq_false_iff.mpr h2
      have haprv' : apr = strategyUnscaledAprValue s strat := haprv
      simp [h1', h2', haprv']

/-- The strategy's borrower address, seen from the CDO. -/
def strategyBorrowerValue (s : ContractState) (strat : Address) : Address :=
  wordToAddress (s.storageWords (.scoped strat.toNat (.addr 207)))

@[simp] theorem strategyBorrowerValue_withJ (X : ContractState) e c r a :
    strategyBorrowerValue (withJ X e c r) a = strategyBorrowerValue X a := rfl

theorem strategyMintTokens_hop {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {x : Unit}
    (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant._strategyMintStrategyTokens ctx strat amount s = .success x t) :
    Jrnl (hopEffect s strat (fun w => strategyMint w w.sender amount)) t := by
  unfold IdleCDOEpochVariant._strategyMintStrategyTokens at h
  exact hopCall_effect' (body := Strategy.IdleCreditVault.mintStrategyTokens amount) hw.ne_strat
    (fun t' w' hb => (strategy_mintStrategyTokens_success hb).2) h

theorem borrower_value {strat : Address} {s t : ContractState} {v : Address}
    (hne : s.thisAddress ≠ strat) (hst : s.readAddrSlot IdleCDOEpochVariant.strategy.slot = strat)
    (h : IdleCDOEpochVariant._borrower s = .success v t) :
    v = strategyBorrowerValue s strat ∧ Jrnl s t := by
  unfold IdleCDOEpochVariant._borrower at h
  gaddrK st hstr
  rw [hst] at hstr
  subst hstr
  peel a s1 hb0
  obtain ⟨hv, ht⟩ := pure_success.mp h
  subst hv
  have h := hb0
  unfold IdleCDOEpochVariant._strategyBorrower at h
  peel a2 s2 hb
  obtain ⟨hbv, hj⟩ := viewHop_read (f := fun u => u.readAddrSlot 207) (fun u => rfl) hne hb
  obtain ⟨hv2, ht2⟩ := pure_success.mp h
  subst hv2
  refine ⟨?_, ?_⟩
  · rw [hbv]
    unfold strategyBorrowerValue
    show wordToAddress (((s.enterHop s.thisAddress st)).storageWords (.addr 207)) = _
    rw [ClaimCore.enterHop_plainNonSlot (s := s) (A := s.thisAddress) (B := st) (StorageKey.addr 207) rfl]
  · obtain rfl := ht
    obtain rfl := ht2
    exact hj

theorem keep_strategyMint (u : ContractState) (a : Address) (n : Uint256) :
    AddrKeep u (strategyMint u a n) :=
  (AddrKeep.writeSlot _ _ _).trans (AddrKeep.mapState _ _ _ _)

theorem keep_strategyMintHop (s : ContractState) (strat : Address) (n : Uint256)
    (hAB : s.thisAddress.toNat ≠ strat.toNat) :
    AddrKeep s (hopEffect s strat (fun w => strategyMint w w.sender n)) :=
  AddrKeep.hop hAB (keep_strategyMint _ _ _)

theorem mintSharesState_readSlot_other (X : ContractState) (tr dst : Address) (sh und : Uint256) (n : Nat)
    (htr : X.thisAddress ≠ tr) (h1 : n ≠ lastNAVAASlot) (h2 : n ≠ lastNAVBBSlot) :
    (mintSharesState X tr dst sh und).readSlot n = X.readSlot n := by
  unfold mintSharesState
  dsimp only
  have hOW := trancheMintState_ownWorld (X.enterHop X.thisAddress tr) dst sh
  have h0 := hopEffect_readSlot (f := fun w => trancheMintState w dst sh) (natne htr) hOW n
  split
  · rw [ContractState.readSlot_writeSlot_other _ h1]; exact h0
  · rw [ContractState.readSlot_writeSlot_other _ h2]; exact h0

/-- Time left in the epoch. -/
def ddRemaining (X : ContractState) (now : Uint256) : Uint256 :=
  EVM.Uint256.sub (X.readSlot epochEndDateSlot) now

/-- Interest the deposit is expected to earn until the end of the epoch. -/
def ddInterest (X : ContractState) (strat : Address) (amount now : Uint256) : Uint256 :=
  EVM.Uint256.div
    (EVM.Uint256.mul (calcInterestWithAprValue X amount (strategyAprValue X strat))
      (EVM.Uint256.add (ddRemaining X now) (X.readSlot bufferPeriodSlot)))
    (EVM.Uint256.add (X.readSlot epochDurationSlot) (X.readSlot bufferPeriodSlot))

/-- Net expected epoch interest (`expectedEpochInterest - pendingWithdrawFees`, floored at 0). -/
def ddExpectedInt (X : ContractState) : Uint256 :=
  if X.readSlot expectedEpochInterestSlot > X.readSlot pendingWithdrawFeesSlot then
    EVM.Uint256.sub (X.readSlot expectedEpochInterestSlot) (X.readSlot pendingWithdrawFeesSlot)
  else 0

/-- `_projectedTrancheNAV(interest, amount)`: projected AA NAV after net interest
and management fees (charging the performance fee on interest in excess of the epoch's
management fees, i.e., projected fee plus `unclaimedFees` accrued since `openingUnclaimedFees`). -/
def projectedTrancheNAVValue (X : ContractState) (interest : Uint256) (amount : Uint256) : Uint256 :=
  let nav := EVM.Uint256.add (X.readSlot lastNAVAASlot) amount
  let rem := ddRemaining X X.blockTimestamp
  let managementFees := managementFeeValue X nav rem
  let epochMgmtFees := EVM.Uint256.sub (EVM.Uint256.add managementFees (X.readSlot unclaimedFeesSlot))
    (X.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot)
  let netInterest := EVM.Uint256.sub interest (performanceFeeValue X interest epochMgmtFees)
  let navWithInt := EVM.Uint256.add nav netInterest
  EVM.Uint256.sub navWithInt managementFees

theorem projectedTrancheNAV_value {interest : Uint256} {amount : Uint256}
    {s t : ContractState} {v : Uint256}
    (h : IdleCDOEpochVariant._projectedTrancheNAV interest amount s = .success v t) :
    v = projectedTrancheNAVValue s interest amount ∧ Frame s t := by
  unfold IdleCDOEpochVariant._projectedTrancheNAV at h
  ggetK la hla
  astepK nv hnv
  ggetK eed heed
  peel now s2 hnow
  obtain ⟨hnowv, hnows⟩ := blockTimestamp_inv hnow
  subst s2
  astepK rm hrm
  peel mf s3 hmf
  obtain ⟨hmfv, c0, r0, rfl⟩ := calculateManagementFee_value _ _ hmf
  ggetK uf huf
  ggetK ouf houf
  astepK mpu hmpu
  astepK emf hemf
  have huf' : uf = s.readSlot unclaimedFeesSlot := huf
  have houf' : ouf = s.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot := houf
  peel pf s5 hpf
  obtain ⟨hpfv, rfl⟩ := performanceFee_value hpf
  have hpfv' : pf = performanceFeeValue s interest emf := hpfv
  astepK ni hni
  astepK nwi hnwi
  astepK pr hpr
  obtain ⟨hv, rfl⟩ := pure_success.mp h
  refine ⟨?_, c0, r0, rfl⟩
  subst hv
  rw [hpr, hnwi, hni, hpfv', hemf, hmpu, huf', houf', hmfv, hrm, heed, hnowv, hnv, hla]
  rfl

/-- Shares minted by a mid-epoch deposit (`depositDuringEpoch`). -/
def ddMinted (X : ContractState) (strat _tr : Address) (amount now ts : Uint256) : Uint256 :=
  let expectedInt := ddExpectedInt X
  let expectedFinal := projectedTrancheNAVValue X expectedInt 0
  let totalExpectedInt := EVM.Uint256.add expectedInt (ddInterest X strat amount now)
  let postProjected := projectedTrancheNAVValue X totalExpectedInt amount
  let deltaProjected := EVM.Uint256.sub postProjected expectedFinal
  EVM.Uint256.div (EVM.Uint256.mul deltaProjected ts) expectedFinal

/-- Post-state of the part of `depositDuringEpoch` after the deposit was received. -/
def ddTailState (X : ContractState) (strat tr snd : Address) (amount now ts : Uint256) : ContractState :=
  let X2 := mintSharesState X tr snd (ddMinted X strat tr amount now ts) amount
  let X3 := X2.writeSlot expectedEpochInterestSlot
    (EVM.Uint256.add (X.readSlot expectedEpochInterestSlot) (ddInterest X strat amount now))
  let X4 := hopEffect X3 strat (fun w => strategyMint w w.sender amount)
  underlyingsToState X4 (strategyBorrowerValue X4 strat) amount

@[simp] theorem ddRemaining_withJ (X : ContractState) e c r n : ddRemaining (withJ X e c r) n = ddRemaining X n := rfl
@[simp] theorem ddInterest_withJ (X : ContractState) e c r a b c' : ddInterest (withJ X e c r) a b c' = ddInterest X a b c' := rfl
@[simp] theorem ddExpectedInt_withJ (X : ContractState) e c r : ddExpectedInt (withJ X e c r) = ddExpectedInt X := rfl
@[simp] theorem projectedTrancheNAVValue_withJ (X : ContractState) e c r a b :
    projectedTrancheNAVValue (withJ X e c r) a b = projectedTrancheNAVValue X a b := rfl
@[simp] theorem ddMinted_withJ (X : ContractState) e c r a b c' d f : ddMinted (withJ X e c r) a b c' d f = ddMinted X a b c' d f := rfl

theorem ddTail_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount now ts : Uint256} {snd : Address} {X t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx X.thisAddress strat tok) (hw : CdoWired strat tok aa bb X)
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
    v = ddMinted X strat tr amount now ts ∧ Jrnl (ddTailState X strat tr snd amount now ts) t := by
  subst hsnd
  ggetK buf hbuf
  ggetK eed hed
  astepK rem hrem
  have hrem' : rem = ddRemaining X now := by rw [hrem, hed]; rfl
  peel bi s1 hbi
  obtain ⟨hbiv, hbij⟩ := calcInterest_value (strat := strat) (by exact hw.ne_strat) (by exact hw.strat_eq) hbi
  obtain ⟨e1, c1, r1, rfl⟩ := hbij.of_withJ.exists'
  astepK rwb hrwb
  astepK scl hscl
  gget ed hed'
  astepK fp hfp
  astepK itr hitr
  have hitr' : itr = ddInterest X strat amount now := by
    rw [hitr, hscl, hbiv, hrwb, hrem', hfp, hbuf, hed']
    simp only [ddInterest, withJ_readSlot]
  gget ei hei
  gget pf hpf
  dsimp only at h
  by_cases hgt : ei > pf
  on_goal 1 =>
    rw [if_pos hgt] at h
    astepK ne hne
    peelu
    obtain ⟨te, hte0⟩ : ∃ te, te = ne := ⟨_, rfl⟩
    rw [← hte0] at h
    have hte : te = ddExpectedInt X := by
      have hgt' : X.readSlot expectedEpochInterestSlot > X.readSlot pendingWithdrawFeesSlot := by
        rw [hei, hpf] at hgt; exact hgt
      unfold ddExpectedInt
      rw [if_pos hgt', hte0, hne, hei, hpf]
      simp only [withJ_readSlot]
  on_goal 2 =>
    rw [if_neg hgt] at h
    peelu
    let te : Uint256 := 0
    have hte0 : te = 0 := rfl
    have hte : te = ddExpectedInt X := by
      have hgt' : ¬ X.readSlot expectedEpochInterestSlot > X.readSlot pendingWithdrawFeesSlot := by
        rw [hei, hpf] at hgt; exact hgt
      unfold ddExpectedInt
      rw [if_neg hgt', hte0]
  all_goals
    peel ef s5 hef
    obtain ⟨hefv, c5, r5, rfl⟩ := projectedTrancheNAV_value hef
    astepK tei htei
    peel pp s6 hpp
    obtain ⟨hppv, c6, r6, rfl⟩ := projectedTrancheNAV_value hpp
    astepK dp hdp
    astepK nu hnu
    astepK mi hmi
    peel _m s9 hmint
    have hJm := mintShares_success (ctx := ctx) (by exact htr) hmint
    have hcallJ (u : ContractState) c r : withCallsRd u c r = withJ u u.events c r := rfl
    simp only [hcallJ, mintSharesState_withJ, withJ_withJ] at hJm
    obtain ⟨e2, c2, r2, rfl⟩ := hJm.of_withJ.exists'
    ggetK en hen
    astepK enx henx
    peel _w s10 hset
    obtain rfl := setStorage_inv hset
    have hk3 : AddrKeep X ((withJ (mintSharesState X tr X.sender mi amount) e2 c2 r2).writeSlot
        IdleCDOEpochVariant.expectedEpochInterest.slot enx) :=
      ((keep_mintShares X tr _ _ _ (natne htr.symm.symm)).trans (keep_withJ _ e2 c2 r2)).trans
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
    obtain ⟨hv, ht⟩ := pure_success.mp h
    subst hv
    have hJt' := hJt.of_withJ
    subst hbov
    have hmi' : mi = ddMinted X strat tr amount now ts := by
      rw [hmi, hnu, hdp, hppv, htei, hefv, hitr']
      simp only [ddMinted, hcallJ, projectedTrancheNAVValue_withJ]
      first | rw [hte] | rw [← hte, hte0]
    have henx' : enx = EVM.Uint256.add (X.readSlot expectedEpochInterestSlot) (ddInterest X strat amount now) := by
      rw [henx, hen, hitr']
      simp only [withJ_readSlot]
      rw [mintSharesState_readSlot_other X tr _ _ _ _ htr (by decide) (by decide)]
    subst hmi' henx'
    refine ⟨rfl, ?_⟩
    rw [strategyBorrowerValue_withJ, underlyingsToState_withJ] at hJt'
    rw [← ht]
    unfold ddTailState
    exact hJt'.of_withJ


theorem skimState_withJ (X : ContractState) e c r tok :
    skimState (withJ X e c r) tok = withJ (skimState X tok) e c r := by
  unfold skimState
  simp only [withJ_readAddrSlot, withJ_storageWords, withJ_thisAddress, underlyingsToState_withJ]

theorem ddTailState_withJ (X : ContractState) e c r strat tr snd amount now ts :
    ddTailState (withJ X e c r) strat tr snd amount now ts =
      withJ (ddTailState X strat tr snd amount now ts) e c r := by
  unfold ddTailState
  simp only [ddMinted_withJ, ddInterest_withJ, mintSharesState_withJ, writeSlot_withJ, withJ_readSlot]
  rw [hopEffect_withJ (f := fun w => strategyMint w w.sender amount)
    (fun Y e c r => by simp only [withJ_sender, strategyMint_withJ])]
  simp only [strategyBorrowerValue_withJ, underlyingsToState_withJ]

/-- The state after the deposit was received (skim, accounting and the transfer in). -/
def ddReceived (s : ContractState) (strat tok : Address) (amount : Uint256) : ContractState :=
  underlyingsFromState (epochPrelude s strat tok) s.sender (epochPrelude s strat tok).thisAddress amount

/-- Explicit post-state of `IdleCDOEpochVariant.depositDuringEpoch`. -/
def ddState (s : ContractState) (strat tok tr : Address) (amount : Uint256) : ContractState :=
  if amount == 0 then s
  else ddTailState (ddReceived s strat tok amount) strat tr s.sender amount s.blockTimestamp (supplyAt s tr)

/-- Explicit return value (the minted shares) of `depositDuringEpoch`. -/
def ddReturn (s : ContractState) (strat tok tr : Address) (amount : Uint256) : Uint256 :=
  if amount == 0 then 0
  else ddMinted (ddReceived s strat tok amount) strat tr amount s.blockTimestamp (supplyAt s tr)

theorem depositDuringEpoch_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
    (tr = aa ∨ tr = bb) ∧ ddGateBad s tr = false ∧ (amount ≠ 0 → supplyAt s tr ≠ 0) ∧
    v = ddReturn s strat tok tr amount ∧ Jrnl (ddState s strat tok tr amount) t := by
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
  obtain ⟨hsfv, hsfj⟩ := isSingleTrancheFixedRate_value hw.ne_strat hsf
  obtain ⟨e_sf, c_sf, r_sf, rfl⟩ := hsfj.exists'
  ggetK e6 h6
  peel now s2 hnow
  obtain ⟨hnowv, hs2⟩ := ParetoCreditVault.Audit.Common.Exec.blockTimestamp_inv hnow
  obtain rfl := hs2.symm
  ggetK eed heed
  peel _g s3 hg
  obtain ⟨hgb, hs3⟩ := checkNotAllowed_success hg
  obtain rfl := hs3.symm
  have hsf_true : sf = true := by
    cases sf
    · simp at hgb
    · rfl
  have hsfv' : ddIsSingleTrancheFixedRateValue s strat = true := hsfv.symm.trans hsf_true
  have hgate : ddGateBad s tr = false := by
    unfold ddGateBad
    unfold ddIsSingleTrancheFixedRateValue at hsfv'
    rw [← hw.strat_eq] at hsfv'
    rw [haa, h2, h3] at hc1b
    rw [h6, hnowv, heed] at hgb
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsfv'
    simp only [Bool.or_eq_false_iff] at hc1b hgb ⊢
    rcases hc1b with ⟨⟨hc1a, hc1b'⟩, hc1c⟩
    rcases hsfv' with ⟨⟨hsf1, hsf2⟩, hsf3⟩
    simp only [Bool.or_eq_false_iff] at hsf1
    rcases hsf1 with ⟨⟨hsf1a, hsf1b⟩, hsf1c⟩
    rcases hgb with ⟨⟨_, hgb2⟩, hgb3⟩
    have hsf4 : (strategyUnscaledAprValue s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) == 0) = false := by
      cases hu : (strategyUnscaledAprValue s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) == 0)
      · rfl
      · exfalso
        have hsf3' : (!(strategyUnscaledAprValue s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) == 0)) = true := hsf3
        rw [hu] at hsf3'
        cases hsf3'
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1a, hc1b'⟩, hc1c⟩, hsf1a⟩, hsf1b⟩, hsf1c⟩, hsf2⟩, hsf4⟩, hgb2⟩, hgb3⟩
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
    obtain ⟨hv, ht⟩ := pure_success.mp h
    subst hv
    refine ⟨htr, hgate, fun hne => absurd hz (by simpa using hne), ?_, ?_⟩
    · unfold ddReturn; rw [if_pos hz]
    · unfold ddState; rw [if_pos hz]; rw [← ht]; rfl
  · rw [if_neg hz] at h
    peel ts s6 hts
    obtain ⟨htsv, hts6⟩ := trancheSupply_inv hts
    obtain ⟨c0, r0, rfl⟩ := frame_withJ hts6
    simp only [withJ_withJ] at h hts6
    peel _n s7 hn
    obtain ⟨hnb, hns⟩ := checkNotAllowed_success hn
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
    have hrefS1 := href_of_keep href (hkS.trans (keep_withJ _ e1 c1 r1))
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
    have hrefX := href_of_keep href (hk1.trans (keep_withJ _ e3 c3 r3))
    have hthisX : (withJ (underlyingsFromState (epochPrelude s strat tok) s.sender
        (epochPrelude s strat tok).thisAddress amount) e3 c3 r3).thisAddress = s.thisAddress := hk1.this_eq
    have hsndX : s.sender = (withJ (underlyingsFromState (epochPrelude s strat tok) s.sender
        (epochPrelude s strat tok).thisAddress amount) e3 c3 r3).sender := hk1.sender_eq.symm
    obtain ⟨hmv, hJt⟩ := ddTail_success (ctx := ctx) (tr := tr) (amount := amount) (now := now) (ts := ts)
      (snd := s.sender) hrefX hwX (by rw [hthisX]; exact hne_tr) hsndX h
    rw [ddMinted_withJ] at hmv
    rw [ddTailState_withJ] at hJt
    have hnowv' : now = s.blockTimestamp := hnowv
    have htsv' : ts = supplyAt s tr := by simpa [supplyAt] using htsv
    refine ⟨htr, hgate, fun _ => ?_, ?_, ?_⟩
    · rw [← htsv']
      intro h0
      rw [h0] at hnb
      exact absurd hnb (by decide)
    · unfold ddReturn; rw [if_neg hz, ← hnowv', ← htsv']; exact hmv
    · unfold ddState; rw [if_neg hz, ← hnowv', ← htsv']; exact hJt.of_withJ

end ParetoCreditVault.Audit.Verity.Source.Steps
