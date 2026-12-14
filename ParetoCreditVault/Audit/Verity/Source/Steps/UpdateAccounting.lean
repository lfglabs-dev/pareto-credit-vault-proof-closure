import ParetoCreditVault.Audit.Verity.Source.Steps.ManagementFee
import ParetoCreditVault.Audit.Verity.Source.Steps.VirtualPrice

/-!
Explicit value functions for the generated `_updateAccounting`
(`IdleCDOCreditVault` L227-255, and the deployed `IdleCDOEpochVariant` copy,
which differs only in `_emergencyShutdown`).

Every quantity the step writes is a named function of the pre-state `s` and the
deployment addresses (`strat`, `tok`): `uaNav` (the NAV read after the
management fee accrued), `uaFeeState` (the fee storage the price computation reads:
management-fee accrual only, since the checkpoint books no performance fee and
`stopEpoch` charges it separately), `uaAA` / `uaBB`
(prices and signed gains of `_virtualPriceAux`), `uaNewNavAA` / `uaNewNavBB`,
`uaShutdown`, and finally `updateAccountingState`. The success theorem
`uaBody_success` proves that a successful run of the generated body ends in
exactly `updateAccountingState`, up to events / call journal / returndata.
-/
namespace ParetoCreditVault.Audit.Verity.Source.Steps
set_option maxHeartbeats 10000000
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- A generated strategy-token balance read of `user` under a refining context. -/
theorem erc20Balance_strategy_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok user : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {v : Uint256}
    (hne : s.thisAddress ≠ strat) (hst : strat ≠ tok)
    (h : IdleCDOCreditVault._erc20BalanceOf ctx strat user s = .success v t) :
    v = s.storageWords (.scoped strat.toNat (.map 101 user)) ∧ Frame s t := by
  simp only [IdleCDOCreditVault._erc20BalanceOf] at h
  request_run
  constructor
  · exact accounting_linkedBalance_read href
      (body := Strategy.IdleCreditVault.balanceOf) (fun _ _ => rfl)
      (Links.paretoLinks_balanceOf_strategy _ _ _ hst) (fun _ => rfl) hne (by assumption)
  · exact staticCall_frame (α := Uint256) _ _ _ _ _ _ _ _ _ (by assumption)

/-- A generated underlying-token balance read of `user` under a refining context. -/
theorem erc20Balance_token_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok user : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {v : Uint256}
    (hne : s.thisAddress ≠ tok)
    (h : IdleCDOCreditVault._erc20BalanceOf ctx tok user s = .success v t) :
    v = s.storageWords (.scoped tok.toNat (.map 0 user)) ∧ Frame s t := by
  simp only [IdleCDOCreditVault._erc20BalanceOf] at h
  request_run
  constructor
  · exact accounting_linkedBalance_read href
      (body := Tokens.ERC20.balanceOf) (fun _ _ => rfl)
      (Links.paretoLinks_balanceOf_token _ _ _) (fun _ => rfl) hne (by assumption)
  · exact staticCall_frame (α := Uint256) _ _ _ _ _ _ _ _ _ (by assumption)

/-- Total NAV of the vault as `getContractValue` computes it (wrapping words;
success of the generated body rules out overflow/underflow). -/
def contractValue (s : ContractState) (strat tok : Address) : Uint256 :=
  EVM.Uint256.sub
    (EVM.Uint256.add (s.storageWords (.scoped strat.toNat (.map 101 s.thisAddress)))
      (s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress))))
    (s.readSlot IdleCDOCreditVault.unclaimedFees.slot)

theorem contractValue_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {v : Uint256}
    (hne : s.thisAddress ≠ strat) (hnt : s.thisAddress ≠ tok) (hst : strat ≠ tok)
    (hs : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat)
    (ht : s.readAddrSlot IdleCDOCreditVault.token.slot = tok)
    (h : IdleCDOCreditVault.getContractValue ctx s = .success v t) :
    v = contractValue s strat tok ∧ Frame s t := by
  unfold IdleCDOCreditVault.getContractValue at h
  peel self s1 hself
  obtain ⟨rfl, rfl⟩ := contractAddress_inv hself
  peel st s2 hst'
  obtain ⟨hst'', rfl⟩ := getStorageAddr_inv hst'
  rw [hs] at hst''
  subst hst''
  peel sb s3 hsb
  obtain ⟨hsb1, c1, r1, rfl⟩ := erc20Balance_strategy_value href hne hst hsb
  peel tk s4 htk
  obtain ⟨htk', rfl⟩ := getStorageAddr_inv htk
  rw [withCallsRd_readAddrSlot, ht] at htk'
  subst htk'
  peel tb s5 htb
  obtain ⟨htb1, c2, r2, rfl⟩ := erc20Balance_token_value href (by simpa using hnt) htb
  gget uf huf
  astepE gr hgr
  astepE val hval
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  refine ⟨?_, _, _, rfl⟩
  subst hval hgr huf hsb1 htb1
  rfl


abbrev skipDefaultCheckSlot : Nat := IdleCDOCreditVault.skipDefaultCheck.slot
abbrev feeSlot : Nat := IdleCDOCreditVault.fee.slot
abbrev trancheAPRSplitRatioSlot : Nat := IdleCDOCreditVault.trancheAPRSplitRatio.slot
private abbrev uaIsAYSActiveSlot : Nat := IdleCDOCreditVault.isAYSActive.slot
abbrev aaTrancheSlot : Nat := IdleCDOCreditVault.AATranche.slot
abbrev bbTrancheSlot : Nat := IdleCDOCreditVault.BBTranche.slot


theorem managementAccruedState_readSlot (s : ContractState) (strat : Address) (n : Nat)
    (h1 : n ≠ unclaimedFeesSlot) (h2 : n ≠ latestHarvestBlockSlot)
    (h3 : n ≠ pendingManagementFeesSlot := by decide) :
    (managementAccruedState s strat).readSlot n = s.readSlot n := by
  simp [managementAccruedState, ContractState.readSlot_writeSlot_other, h1, h2, h3]

@[simp] theorem managementAccruedState_readAddrSlot (s : ContractState) (strat : Address) (n : Nat) :
    (managementAccruedState s strat).readAddrSlot n = s.readAddrSlot n := by
  simp [managementAccruedState, readAddrSlot_writeSlot]

@[simp] theorem managementAccruedState_thisAddress (s : ContractState) (strat : Address) :
    (managementAccruedState s strat).thisAddress = s.thisAddress := rfl

/-- Saved-NAV sum before the accounting step. -/
def uaLastNAV (s : ContractState) : Uint256 :=
  EVM.Uint256.add (s.readSlot lastNAVAASlot) (s.readSlot lastNAVBBSlot)

/-- NAV read by `_updateAccounting` after the management fee has accrued. -/
def uaNav (s : ContractState) (strat tok : Address) : Uint256 :=
  contractValue (managementAccruedState s strat) strat tok

/-- Fee storage read by the price computation: the management-fee accrual only. The
checkpoint writes no performance fee (`stopEpoch` books it). -/
def uaFeeState (s : ContractState) (strat tok : Address) : ContractState :=
  managementAccruedState s strat

/-- AA price and signed gain as `_virtualPriceAux` returns them. -/
def uaAA (s : ContractState) (strat tok : Address) : Uint256 × Int256 :=
  virtualPriceValue (uaFeeState s strat tok) (s.readAddrSlot aaTrancheSlot) (uaNav s strat tok)
    (uaLastNAV s) (s.readSlot lastNAVAASlot) (accruedPendingManagementFees s strat)

/-- BB price and signed gain as `_virtualPriceAux` returns them. -/
def uaBB (s : ContractState) (strat tok : Address) : Uint256 × Int256 :=
  virtualPriceValue (uaFeeState s strat tok) (s.readAddrSlot bbTrancheSlot) (uaNav s strat tok)
    (uaLastNAV s) (s.readSlot lastNAVBBSlot) (accruedPendingManagementFees s strat)

/-- Saved AA NAV after the signed gain. -/
def uaNewNavAA (s : ContractState) (strat tok : Address) : Uint256 :=
  toUint256 (Core.Int256.add (toInt256 (s.readSlot lastNAVAASlot)) (uaAA s strat tok).2)

/-- Saved BB NAV after the signed gain. -/
def uaNewNavBB (s : ContractState) (strat tok : Address) : Uint256 :=
  toUint256 (Core.Int256.add (toInt256 (s.readSlot lastNAVBBSlot)) (uaBB s strat tok).2)

/-- The shutdown decision of `_updateAccounting` (L249):
    `(_lastNAVBB != 0 && nextNAVBB == 0) || (_lastNAV != 0 && nav == 0)`. -/
def uaShutdown (s : ContractState) (strat tok : Address) : Bool :=
  (s.readSlot lastNAVBBSlot != 0 && uaNewNavBB s strat tok == 0) ||
  (uaLastNAV s != 0 && uaNav s strat tok == 0)


@[simp] theorem virtualPriceValue_withCallsRd (s : ContractState) (c r) (t : Address) (a b d e : Uint256) :
    virtualPriceValue (withCallsRd s c r) t a b d e = virtualPriceValue s t a b d e := rfl

/-- Journal-insensitive state equality: `t` is `X` up to events, calls and returndata. -/
def Jrnl (X t : ContractState) : Prop :=
  t = { X with events := t.events, calls := t.calls, returndata := t.returndata }

/-- Effect of the parent `_emergencyShutdown`: none. -/
def sdParent (u : ContractState) : ContractState := u

abbrev pausedSlot : Nat := 51
abbrev allowBBWithdrawRequestSlot : Nat := IdleCDOEpochVariant.allowBBWithdrawRequest.slot

/-- Storage effect of the epoch variant's `_emergencyShutdown(true)`. -/
def sdEpoch (u : ContractState) : ContractState :=
  ((if u.readSlot pausedSlot != 0 then u else u.writeSlot pausedSlot 1).writeSlot
    allowBBWithdrawRequestSlot 0).writeSlot skipDefaultCheckSlot 1

/-- Storage after both saved NAVs have been updated and `pendingManagementFees` reset to `0`. -/
def uaNavState (s : ContractState) (strat tok : Address) : ContractState :=
  (((uaFeeState s strat tok).writeSlot lastNAVAASlot (uaNewNavAA s strat tok)).writeSlot
    lastNAVBBSlot (uaNewNavBB s strat tok)).writeSlot pendingManagementFeesSlot 0

/-- Storage effect of `_updateSplitRatio FULL_ALLOC` on `u`. -/
def uaFullSplitState (u : ContractState) : ContractState :=
  if (u.readSlot uaIsAYSActiveSlot != 0) = true then
    u.writeSlot trancheAPRSplitRatioSlot IdleCDOCreditVault.FULL_ALLOC
  else u

/-- Post-split storage of `_updateAccounting` when shutdown runs. -/
def uaPostSplit (s : ContractState) (strat tok : Address) : ContractState :=
  if uaNav s strat tok == 0 then uaNavState s strat tok
  else uaFullSplitState (uaNavState s strat tok)

/-- Post-storage of the accounting step, up to the shutdown hook `sd`. -/
def updateAccountingState (sd : ContractState → ContractState) (s : ContractState)
    (strat tok : Address) : ContractState :=
  let u := if uaShutdown s strat tok then sd (uaPostSplit s strat tok) else uaNavState s strat tok
  (u.writeSlot priceAASlot
    (if uaShutdown s strat tok && uaNav s strat tok == 0 then 0 else (uaAA s strat tok).1)).writeSlot
    priceBBSlot (uaBB s strat tok).1

theorem jrnl_of_eq {X t : ContractState} {c r} (h : t = withCallsRd X c r) : Jrnl X t := by
  subst h; rfl

theorem Jrnl.write {X t : ContractState} (h : Jrnl X t) (n : Nat) (v : Uint256) :
    Jrnl (X.writeSlot n v) (t.writeSlot n v) := by
  unfold Jrnl at *
  conv_lhs => rw [h]
  rfl

theorem uaShutdown_of_12 {s : ContractState} {strat tok : Address}
    (h12 : ((s.readSlot lastNAVBBSlot != 0 && uaNewNavBB s strat tok == 0) ||
      (uaLastNAV s != 0 && uaNav s strat tok == 0)) = true) :
    uaShutdown s strat tok = true := h12

theorem uaShutdown_of_3 {s : ContractState} {strat tok : Address}
    (h3 : (uaLastNAV s != 0 && uaNav s strat tok == 0) = true) :
    uaShutdown s strat tok = true := by
  unfold uaShutdown; rw [h3]; simp

theorem uaShutdown_false {s : ContractState} {strat tok : Address}
    (h : ¬ (((s.readSlot lastNAVBBSlot != 0 && uaNewNavBB s strat tok == 0) ||
      (uaLastNAV s != 0 && uaNav s strat tok == 0)) = true)) :
    uaShutdown s strat tok = false := by
  unfold uaShutdown; simpa using h

@[simp] theorem uaFeeState_thisAddress (s : ContractState) (strat tok : Address) :
    (uaFeeState s strat tok).thisAddress = s.thisAddress := rfl

@[simp] theorem uaFeeState_readAddrSlot (s : ContractState) (strat tok : Address) (n : Nat) :
    (uaFeeState s strat tok).readAddrSlot n = s.readAddrSlot n :=
  managementAccruedState_readAddrSlot s strat n

theorem uaFeeState_readSlot (s : ContractState) (strat tok : Address) (n : Nat)
    (h1 : n ≠ unclaimedFeesSlot) (h2 : n ≠ latestHarvestBlockSlot)
    (h3 : n ≠ pendingManagementFeesSlot := by decide) :
    (uaFeeState s strat tok).readSlot n = s.readSlot n :=
  managementAccruedState_readSlot s strat n h1 h2 h3

theorem uaFeeState_pendingManagementFees (s : ContractState) (strat tok : Address) :
    (uaFeeState s strat tok).readSlot pendingManagementFeesSlot = accruedPendingManagementFees s strat := by
  have hlatest : pendingManagementFeesSlot ≠ latestHarvestBlockSlot := by decide
  have hunclaimed : pendingManagementFeesSlot ≠ unclaimedFeesSlot := by decide
  unfold uaFeeState
  simp [managementAccruedState, ContractState.readSlot, ContractState.writeSlot,
    hlatest, hunclaimed]

/-- The body of `_updateAccounting`, parametric in the shutdown hook. -/
def uaBody (E : Bool → Contract Unit) (x : Contracts.ExecutableCallContext) : Contract Bool := do
  IdleCDOCreditVault._accrueManagementFee x
  let _lastNAVAA ← getStorage IdleCDOCreditVault.lastNAVAA
  let _lastNAVBB ← getStorage IdleCDOCreditVault.lastNAVBB
  let _lastNAV ← Stdlib.Math.addPanic _lastNAVAA _lastNAVBB
  let nav ← IdleCDOCreditVault.getContractValue x
  let _pendingManagementFees ← getStorage IdleCDOCreditVault.pendingManagementFees
  let _AATranche ← getStorageAddr IdleCDOCreditVault.AATranche
  let _BBTranche ← getStorageAddr IdleCDOCreditVault.BBTranche
  let (_priceAA0, _totalAAGain) ← IdleCDOCreditVault._virtualPriceAux _AATranche nav _lastNAV _lastNAVAA _pendingManagementFees
  let (_priceBB, _totalBBGain) ← IdleCDOCreditVault._virtualPriceAux _BBTranche nav _lastNAV _lastNAVBB _pendingManagementFees
  let mut _priceAA := _priceAA0
  let newNAVAA ← Stdlib.Math.addPanic (toInt256 _lastNAVAA) _totalAAGain
  let nextNAVAA := toUint256 newNAVAA
  setStorage IdleCDOCreditVault.lastNAVAA nextNAVAA
  let newNAVBB ← Stdlib.Math.addPanic (toInt256 _lastNAVBB) _totalBBGain
  let nextNAVBB := toUint256 newNAVBB
  setStorage IdleCDOCreditVault.lastNAVBB nextNAVBB
  setStorage IdleCDOCreditVault.pendingManagementFees 0
  let mut shutdown := 0
  if (_lastNAVBB != 0 && nextNAVBB == 0) || (_lastNAV != 0 && nav == 0) then
    shutdown := 1
  else
    Pure.pure ()
  if shutdown != 0 then
    let _skipDefaultCheck ← getStorage IdleCDOCreditVault.skipDefaultCheck
    if _skipDefaultCheck == 0 then
      Contracts.revertCustomError "Default" []
    else
      Pure.pure ()
    if nav == 0 then
      _priceAA := 0
    else
      IdleCDOCreditVault._updateSplitRatio IdleCDOCreditVault.FULL_ALLOC
    E true
  else
    Pure.pure ()
  setStorage IdleCDOCreditVault.priceAA _priceAA
  setStorage IdleCDOCreditVault.priceBB _priceBB
  return (shutdown != 0)




theorem uaBody_parent : IdleCDOCreditVault._updateAccounting = uaBody IdleCDOCreditVault._emergencyShutdown := by
  rfl
theorem uaBody_epoch : IdleCDOEpochVariant._updateAccounting = uaBody IdleCDOEpochVariant._emergencyShutdown := by
  rfl



theorem uaNavState_readSlot_skip (s : ContractState) (strat tok : Address) :
    (uaNavState s strat tok).readSlot skipDefaultCheckSlot = s.readSlot skipDefaultCheckSlot := by
  unfold uaNavState
  rw [ContractState.readSlot_writeSlot_other _ (by decide),
      ContractState.readSlot_writeSlot_other _ (by decide),
      ContractState.readSlot_writeSlot_other _ (by decide)]
  exact uaFeeState_readSlot s strat tok _ (by decide) (by decide) (by decide)

theorem ua_finish_noshut (sd : ContractState → ContractState) {s : ContractState} {strat tok : Address}
    (hsd : uaShutdown s strat tok = false) (c r) :
    Jrnl (updateAccountingState sd s strat tok)
      (((withCallsRd (uaNavState s strat tok) c r).writeSlot priceAASlot (uaAA s strat tok).1).writeSlot
        priceBBSlot (uaBB s strat tok).1) := by
  unfold updateAccountingState
  rw [hsd]
  simp only [Bool.false_and, if_false, Bool.false_eq_true]
  exact Jrnl.write (Jrnl.write (jrnl_of_eq (X := uaNavState s strat tok) (c := c) (r := r) rfl) _ _) _ _

theorem ua_finish_shut (sd : ContractState → ContractState) {s : ContractState} {strat tok : Address}
    (hsd : uaShutdown s strat tok = true) {u' : ContractState}
    (hJ : Jrnl (sd (uaPostSplit s strat tok)) u') (pa : Uint256)
    (hpa : pa = if uaNav s strat tok == 0 then 0 else (uaAA s strat tok).1) :
    Jrnl (updateAccountingState sd s strat tok)
      ((u'.writeSlot priceAASlot pa).writeSlot priceBBSlot (uaBB s strat tok).1) := by
  unfold updateAccountingState
  rw [hsd, hpa]
  simp only [Bool.true_and, if_true]
  exact (hJ.write _ _).write _ _

theorem uaFullSplitState_withCallsRd (u : ContractState) (c r) :
    uaFullSplitState (withCallsRd u c r) = withCallsRd (uaFullSplitState u) c r := by
  unfold uaFullSplitState
  by_cases h : (u.readSlot uaIsAYSActiveSlot != 0) = true
  · have h' : ((withCallsRd u c r).readSlot uaIsAYSActiveSlot != 0) = true := h
    rw [if_pos h, if_pos h']; rfl
  · have h' : ¬ ((withCallsRd u c r).readSlot uaIsAYSActiveSlot != 0) = true := h
    rw [if_neg h, if_neg h']

theorem updateSplitRatio_fullAlloc_eq {s t : ContractState} {x : Unit}
    (h : IdleCDOCreditVault._updateSplitRatio IdleCDOCreditVault.FULL_ALLOC s = .success x t) :
    t = uaFullSplitState s := by
  unfold IdleCDOCreditVault._updateSplitRatio at h
  gget m0 hm0
  by_cases hm : (m0 == 0) = true
  · rw [if_pos hm] at h
    peelu
    gget ay hay
    by_cases hA : (ay != 0) = true
    · rw [if_pos hA] at h
      rw [if_pos (by decide : IdleCDOCreditVault.FULL_ALLOC ≥ IdleCDOCreditVault.AA_RATIO_LIM_UP)] at h
      rw [if_pos (by decide : (IdleCDOCreditVault.FULL_ALLOC == IdleCDOCreditVault.FULL_ALLOC) = true)] at h
      peelu
      astepE pr hpr
      astepE rr hrr
      obtain rfl := setStorage_inv h
      have hrr' : rr = IdleCDOCreditVault.FULL_ALLOC := by rw [hrr, hpr]; decide
      unfold uaFullSplitState
      rw [hay] at hA
      rw [if_pos hA, hrr']
    · rw [if_neg hA] at h
      obtain ⟨-, rfl⟩ := pure_success.mp h
      unfold uaFullSplitState
      rw [hay] at hA
      rw [if_neg hA]
  · rw [if_neg hm] at h
    peelu
    gget ay hay
    by_cases hA : (ay != 0) = true
    · rw [if_pos hA] at h
      rw [if_pos (by decide : IdleCDOCreditVault.FULL_ALLOC ≥ IdleCDOCreditVault.AA_RATIO_LIM_UP)] at h
      rw [if_pos (by decide : (IdleCDOCreditVault.FULL_ALLOC == IdleCDOCreditVault.FULL_ALLOC) = true)] at h
      peelu
      astepE pr hpr
      astepE rr hrr
      obtain rfl := setStorage_inv h
      have hrr' : rr = IdleCDOCreditVault.FULL_ALLOC := by rw [hrr, hpr]; decide
      unfold uaFullSplitState
      rw [hay] at hA
      rw [if_pos hA, hrr']
    · rw [if_neg hA] at h
      obtain ⟨-, rfl⟩ := pure_success.mp h
      unfold uaFullSplitState
      rw [hay] at hA
      rw [if_neg hA]


set_option hygiene false in
/-- The shutdown path (`shutdown = 1` reached): the guard, the price override, the hook. -/
macro "ua_shut" : tactic => `(tactic| (
  rw [if_pos (by decide : ((1:ℕ) != 0) = true)] at h
  gget sk hsk
  by_cases hf4 : (sk == 0) = true
  · rw [if_pos hf4] at h
    exfalso
    rw [bindM_success] at h
    obtain ⟨_, _, hs2, _⟩ := h
    exact revertCustomError_not_success hs2
  · rw [if_neg hf4] at h
    peelu
    by_cases hf5 : (uaNav s strat tok == 0) = true
    · rw [if_pos hf5] at h
      peelu
      peel y3 s3 hy3
      have hJ : Jrnl (sd (uaPostSplit s strat tok)) s3 := by
        unfold uaPostSplit
        rw [if_pos hf5]
        have := hE hy3; rw [hsdJ] at this; exact this
      peel y4 s4 hy4
      obtain rfl := setStorage_inv hy4
      peel y5 s5 hy5
      obtain rfl := setStorage_inv hy5
      obtain ⟨hb, rfl⟩ := pure_success.mp h
      have hsd : uaShutdown s strat tok = true := uaShutdown_of_12 hshut
      refine ⟨by rw [← hb, hsd]; rfl, fun _ => ?_, ua_finish_shut sd hsd hJ 0 (by rw [if_pos hf5])⟩
      intro h0
      apply hf4
      rw [hsk, withCallsRd_readSlot, uaNavState_readSlot_skip]
      simpa using h0
    · rw [if_neg hf5] at h
      peel ysp s2 hsp
      obtain rfl := updateSplitRatio_fullAlloc_eq hsp
      rw [uaFullSplitState_withCallsRd] at h
      peel y3 s3 hy3
      have hJ : Jrnl (sd (uaPostSplit s strat tok)) s3 := by
        unfold uaPostSplit
        rw [if_neg hf5]
        have := hE hy3; rw [hsdJ] at this; exact this
      peel y4 s4 hy4
      obtain rfl := setStorage_inv hy4
      peel y5 s5 hy5
      obtain rfl := setStorage_inv hy5
      obtain ⟨hb, rfl⟩ := pure_success.mp h
      have hsd : uaShutdown s strat tok = true := uaShutdown_of_12 hshut
      refine ⟨by rw [← hb, hsd]; rfl, fun _ => ?_, ua_finish_shut sd hsd hJ _ (by rw [if_neg hf5])⟩
      intro h0
      apply hf4
      rw [hsk, withCallsRd_readSlot, uaNavState_readSlot_skip]
      simpa using h0))

set_option hygiene false in
/-- The no-shutdown path (`shutdown = 0`). -/
macro "ua_noshut" : tactic => `(tactic| (
  rw [if_neg (by decide : ¬ ((0:ℕ) != 0) = true)] at h
  peelu
  peel y4 s4 hy4
  obtain rfl := setStorage_inv hy4
  peel y5 s5 hy5
  obtain rfl := setStorage_inv hy5
  obtain ⟨hb, rfl⟩ := pure_success.mp h
  have hsd : uaShutdown s strat tok = false := uaShutdown_false hshut
  exact ⟨by rw [← hb, hsd]; rfl, (fun h => by rw [hsd] at h; cases h), ua_finish_noshut sd hsd _ _⟩))


@[simp] theorem withCallsRd_withCallsRd (s : ContractState) (c r c' r') :
    withCallsRd (withCallsRd s c r) c' r' = withCallsRd s c' r' := rfl

set_option hygiene false in
/-- Everything after the NAV read of `_updateAccounting`. -/
macro "ua_tail" : tactic => `(tactic| (
  gget pmf hpmf
  have hpmf' : pmf = accruedPendingManagementFees s strat :=
    hpmf.trans (by rw [withCallsRd_readSlot, uaFeeState_pendingManagementFees])
  clear hpmf
  subst hpmf'
  gaddr A hA
  gaddr B hB
  have hA' : A = s.readAddrSlot aaTrancheSlot := hA.trans (by simp)
  have hB' : B = s.readAddrSlot bbTrancheSlot := hB.trans (by simp)
  clear hA hB
  subst hA' hB'
  peel d1 sd1 hd1
  obtain ⟨hv1, c2, r2, rfl⟩ := virtualPrice_value hd1
  peel d2 sd2 hd2
  obtain ⟨hv2, c3, r3, rfl⟩ := virtualPrice_value hd2
  simp only [withCallsRd_withCallsRd, virtualPriceValue_withCallsRd] at hv1 hv2
  have e1 : d1 = uaAA s strat tok := hv1
  have e2 : d2 = uaBB s strat tok := hv2
  clear hv1 hv2 hd1 hd2
  subst e1 e2
  astepE nA hnA
  peel y1 sy1 hy1
  obtain rfl := setStorage_inv hy1
  astepE nB hnB
  peel y2 sy2 hy2
  obtain rfl := setStorage_inv hy2
  peel ypmf sypmf hypmf
  obtain rfl := setStorage_inv hypmf
  simp only [withCallsRd_withCallsRd, request_calls_slot] at h
  have hBval : toUint256 nB = uaNewNavBB s strat tok := by subst hnB; rfl
  have hQ : (((uaFeeState s strat tok).writeSlot IdleCDOCreditVault.lastNAVAA.slot (toUint256 nA)).writeSlot
      IdleCDOCreditVault.lastNAVBB.slot (toUint256 nB)).writeSlot
      IdleCDOCreditVault.pendingManagementFees.slot 0 = uaNavState s strat tok := by
    subst hnA hnB; rfl
  rw [hQ, hBval] at h
  by_cases hshut : ((s.readSlot lastNAVBBSlot != 0 && uaNewNavBB s strat tok == 0) ||
      (uaLastNAV s != 0 && uaNav s strat tok == 0)) = true
  · rw [if_pos hshut] at h
    repeat peelu
    ua_shut
  · rw [if_neg hshut] at h
    repeat peelu
    ua_noshut))

theorem uaBody_success (E : Bool → Contract Unit) (sd : ContractState → ContractState)
    (hE : ∀ {u u' : ContractState} {x : Unit}, E true u = .success x u' → Jrnl (sd u) u')
    (hsdJ : ∀ u c r, sd (withCallsRd u c r) = withCallsRd (sd u) c r)
    {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {b : Bool}
    (hne : s.thisAddress ≠ strat) (hnt : s.thisAddress ≠ tok) (hst : strat ≠ tok)
    (hs : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat)
    (ht : s.readAddrSlot IdleCDOCreditVault.token.slot = tok)
    (h : uaBody E ctx s = .success b t) :
    b = uaShutdown s strat tok ∧
    (uaShutdown s strat tok = true → s.readSlot skipDefaultCheckSlot ≠ 0) ∧
    Jrnl (updateAccountingState sd s strat tok) t := by
  unfold uaBody at h
  peel u s1 hacc
  obtain ⟨c0, r0, rfl⟩ := accrueManagementFee_value href hne hst hs hacc
  clear hacc
  gget lA hlA
  gget lB hlB
  astepE L hL
  peel nav s2 hnav
  obtain ⟨hnav1, c1, r1, rfl⟩ := contractValue_value href (by simpa using hne) (by simpa using hnt) hst
    (by simpa using hs) (by simpa using ht) hnav
  clear hnav
  have hlA' : lA = s.readSlot lastNAVAASlot := hlA.trans (managementAccruedState_readSlot s strat lastNAVAASlot (by decide) (by decide) (by decide))
  have hlB' : lB = s.readSlot lastNAVBBSlot := hlB.trans (managementAccruedState_readSlot s strat lastNAVBBSlot (by decide) (by decide) (by decide))
  have hL' : L = uaLastNAV s := by rw [hL, hlA', hlB']; rfl
  have hnav' : nav = uaNav s strat tok := hnav1
  clear hlA hlB hL hnav1
  subst hlA' hlB' hL' hnav'
  try dsimp only at h
  have hF : (withCallsRd (withCallsRd (managementAccruedState s strat) c0 r0) c1 r1) =
      withCallsRd (uaFeeState s strat tok) c1 r1 := rfl
  rw [hF] at h
  ua_tail

theorem Jrnl.refl (X : ContractState) : Jrnl X X := rfl

theorem sdParent_jrnl {u u' : ContractState} {x : Unit}
    (h : IdleCDOCreditVault._emergencyShutdown true u = .success x u') : Jrnl (sdParent u) u' := by
  simp only [IdleCDOCreditVault._emergencyShutdown] at h
  obtain ⟨-, rfl⟩ := pure_success.mp h
  rfl

theorem sdEpoch_jrnl {u u' : ContractState} {x : Unit}
    (h : IdleCDOEpochVariant._emergencyShutdown true u = .success x u') : Jrnl (sdEpoch u) u' := by
  unfold IdleCDOEpochVariant._emergencyShutdown at h
  dsimp only at h
  simp only [IdleCDOEpochVariant.paused, IdleCDOEpochVariant._pause, IdleCDOEpochVariant._msgSender,
    Contracts.emit, bind_assoc_c, pure_bind_c, ite_bind_c] at h
  request_run
  · rename_i w hw _ _
    unfold sdEpoch
    have hw' : (w.readSlot pausedSlot != 0) = true := hw
    rw [if_pos hw']
    exact Jrnl.refl _
  · rename_i _ _ w hw _ _ _ _
    unfold sdEpoch
    have hw' : ¬ (w.readSlot pausedSlot != 0) = true := hw
    rw [if_neg hw']
    simp only [request_event_slot]
    exact Jrnl.refl _


theorem sdEpoch_withCallsRd (u : ContractState) (c r) : sdEpoch (withCallsRd u c r) = withCallsRd (sdEpoch u) c r := by
  unfold sdEpoch
  by_cases h : (u.readSlot pausedSlot != 0) = true
  · have h' : ((withCallsRd u c r).readSlot pausedSlot != 0) = true := h
    rw [if_pos h, if_pos h']; rfl
  · have h' : ¬ ((withCallsRd u c r).readSlot pausedSlot != 0) = true := h
    rw [if_neg h, if_neg h']; rfl

/-- Successful generated `_updateAccounting` of `IdleCDOCreditVault` (source L227-255). -/
theorem updateAccounting_success {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {b : Bool}
    (hne : s.thisAddress ≠ strat) (hnt : s.thisAddress ≠ tok) (hst : strat ≠ tok)
    (hs : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat)
    (ht : s.readAddrSlot IdleCDOCreditVault.token.slot = tok)
    (h : IdleCDOCreditVault._updateAccounting ctx s = .success b t) :
    b = uaShutdown s strat tok ∧
    (uaShutdown s strat tok = true → s.readSlot skipDefaultCheckSlot ≠ 0) ∧
    Jrnl (updateAccountingState sdParent s strat tok) t := by
  have h' : uaBody IdleCDOCreditVault._emergencyShutdown ctx s = .success b t := by
    rw [← uaBody_parent]; exact h
  exact uaBody_success _ sdParent (fun h => sdParent_jrnl h) (fun _ _ _ => rfl) href hne hnt hst hs ht h'

/-- Successful generated `_updateAccounting` of the deployed `IdleCDOEpochVariant`. -/
theorem epochUpdateAccounting_success {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {b : Bool}
    (hne : s.thisAddress ≠ strat) (hnt : s.thisAddress ≠ tok) (hst : strat ≠ tok)
    (hs : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat)
    (ht : s.readAddrSlot IdleCDOCreditVault.token.slot = tok)
    (h : IdleCDOEpochVariant._updateAccounting ctx s = .success b t) :
    b = uaShutdown s strat tok ∧
    (uaShutdown s strat tok = true → s.readSlot skipDefaultCheckSlot ≠ 0) ∧
    Jrnl (updateAccountingState sdEpoch s strat tok) t := by
  have h' : uaBody IdleCDOEpochVariant._emergencyShutdown ctx s = .success b t := by
    rw [← uaBody_epoch]; exact h
  exact uaBody_success _ sdEpoch (fun h => sdEpoch_jrnl h) sdEpoch_withCallsRd href hne hnt hst hs ht h'


end ParetoCreditVault.Audit.Verity.Source.Steps
