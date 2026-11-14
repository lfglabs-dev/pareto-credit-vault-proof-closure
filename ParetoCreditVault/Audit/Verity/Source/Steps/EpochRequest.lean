import ParetoCreditVault.Audit.Verity.Source.Steps.EpochOps

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-!
`Steps.cdo_requestWithdraw_success`: explicit result and post-state of the generated
`IdleCDOEpochVariant.requestWithdraw` (source L739-791), transporting the strategy
`requestWithdraw` / `requestInstantWithdraw` summaries through the CDO-to-strategy hop.
-/
theorem strategyRequestWithdraw_hop {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount principal : Uint256} {user : Address}
    {s t : ContractState} {v : Unit}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant._strategyRequestWithdraw ctx strat amount user principal s = .success v t) :
    Jrnl (hopEffect s strat (fun w => strategyWithdrawState w amount user principal
      (w.storageWords (.contractSlot s.thisAddress.toNat 290)))) t := by
  unfold IdleCDOEpochVariant._strategyRequestWithdraw at h
  exact hopCall_effect' (body := Strategy.IdleCreditVault.requestWithdraw ctx amount user principal) hw.ne_strat (fun t' w' hb =>
    strategy_requestWithdraw_success href amount user principal (s := s.enterHop s.thisAddress strat)
      (by rfl) (by intro e; exact hw.ne_strat e.symm) (run_success_iff.mpr hb)) h


theorem strategyRequestInstantWithdraw_hop {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {user : Address}
    {s t : ContractState} {v : Unit}
    (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx strat amount user s = .success v t) :
    Jrnl (hopEffect s strat (fun w => instantRequestState w amount user)) t := by
  unfold IdleCDOEpochVariant._strategyRequestInstantWithdraw at h
  exact hopCall_effect' (body := Strategy.IdleCreditVault.requestInstantWithdraw ctx amount user) hw.ne_strat
    (fun t' w' hb => requestInstantWithdraw_success ctx amount user (s := s.enterHop s.thisAddress strat)
      (run_success_iff.mpr hb)) h

open ParetoCreditVault.Audit.Verity.Source.Strategy in
theorem requestInitializedState_withJ (X : ContractState) e c r :
    requestInitializedState (withJ X e c r) = withJ (requestInitializedState X) e c r := by
  unfold requestInitializedState
  simp only [withJ_readSlot, writeSlot_withJ]
  split <;> (try split) <;> rfl

theorem apr0SettledState_withJ (X : ContractState) e c r u :
    apr0SettledState (withJ X e c r) u = withJ (apr0SettledState X u) e c r := by
  unfold apr0SettledState
  simp only [withJ_readMapChain, withJ_readMapUint, withJ_readSlot, writeMapChain_withJ]
  split_ifs <;> rfl

theorem apr0RequestState_withJ (X : ContractState) e c r a u :
    apr0RequestState (withJ X e c r) a u = withJ (apr0RequestState X a u) e c r := by
  unfold apr0RequestState
  simp only [apr0SettledState_withJ, withJ_readMapChain, withJ_readSlot]
  split_ifs <;> simp only [writeMapChain_withJ, writeSlot_withJ]

theorem strategyMoveState_withJ (X : ContractState) e c r b m u :
    strategyMoveState (withJ X e c r) b m u = withJ (strategyMoveState X b m u) e c r := by
  unfold strategyMoveState
  simp only [withJ_sender, withJ_readMap, withJ_readSlot, mapState_withJ, writeSlot_withJ]

theorem normalWithdrawState_withJ (X : ContractState) e c r a u p d :
    normalWithdrawState (withJ X e c r) a u p d = withJ (normalWithdrawState X a u p d) e c r := by
  unfold normalWithdrawState
  simp only [strategyMoveState_withJ, withJ_readSlot]
  split_ifs <;> simp only [writeSlot_withJ, mapState_withJ, withJ_readMap,
    withJ_readMapChain, writeMapChain_withJ, apr0RequestState_withJ]

theorem strategyWithdrawState_withJ (X : ContractState) e c r a u p d :
    strategyWithdrawState (withJ X e c r) a u p d = withJ (strategyWithdrawState X a u p d) e c r := by
  unfold strategyWithdrawState
  simp only [requestInitializedState_withJ, withJ_readSlot]
  split_ifs <;> simp only [strategyMoveState_withJ, mapState_withJ, normalWithdrawState_withJ]

theorem instantRequestState_withJ (X : ContractState) e c r a u :
    instantRequestState (withJ X e c r) a u = withJ (instantRequestState X a u) e c r := by
  unfold instantRequestState
  simp only [requestInitializedState_withJ, withJ_sender, withJ_readMap, withJ_readSlot, mapState_withJ,
    withJ_readMapChain, withJ_readMapUint, writeMapChain_withJ, writeMapUint_withJ, writeSlot_withJ]


@[simp] theorem withdrawOpsState_withJ (X : ContractState) e c r tr amount und :
    withdrawOpsState (withJ X e c r) tr amount und = withJ (withdrawOpsState X tr amount und) e c r := by
  unfold withdrawOpsState
  simp only [burnSharesState_withJ, updateSplitState_withJ, aaRatioInstant_withJ, withJ_sender]

/-- Interest, fees and net amount of a non-instant `requestWithdraw`. -/
def reqInterest (X : ContractState) (strat : Address) (und : Uint256) (tr : Address) : Uint256 :=
  withdrawInterestValue X strat und tr
def reqFees (X : ContractState) (strat : Address) (und : Uint256) (tr : Address) : Uint256 :=
  totalWithdrawFeesValue X und (reqInterest X strat und tr)
def reqNet (X : ContractState) (strat : Address) (und : Uint256) (tr : Address) : Uint256 :=
  EVM.Uint256.sub (EVM.Uint256.add und (reqInterest X strat und tr)) (reqFees X strat und tr)
/-- New `pendingWithdrawFees`. -/
def reqPendingFees (X : ContractState) (strat : Address) (und : Uint256) (tr : Address) : Uint256 :=
  EVM.Uint256.add (X.readSlot pendingWithdrawFeesSlot) (reqFees X strat und tr)
/-- New signed adjustment word (`toUint256 (Int256.add (toInt256 adj) diff)` equals wrapping word addition). -/
def reqAdjustment (X : ContractState) (strat : Address) (und : Uint256) (tr : Address) : Uint256 :=
  EVM.Uint256.add (X.readSlot adjustmentSlot) (Core.Int256.toUint256 (withdrawInterestDiff X strat und tr))

/-- The checked signed `int256` add performed on `interestForOverUnderPerformance` does not overflow `[-2^255, 2^255 - 1]`. -/
def reqAdjustmentChecked (X : ContractState) (strat : Address) (und : Uint256) (tr : Address) : Prop :=
  Core.Int256.safeAdd (toInt256 (X.readSlot adjustmentSlot))
    (withdrawInterestDiff X strat und tr) ≠ none

@[simp] theorem reqAdjustmentChecked_withJ (X : ContractState) e c r a b tr :
    reqAdjustmentChecked (withJ X e c r) a b tr = reqAdjustmentChecked X a b tr := rfl

/-- The two scalar writes before the strategy request. -/
def reqPreState (X : ContractState) (strat : Address) (und : Uint256) (tr : Address) : ContractState :=
  (X.writeSlot pendingWithdrawFeesSlot (reqPendingFees X strat und tr)).writeSlot adjustmentSlot
    (reqAdjustment X strat und tr)

/-- Post-state of the non-instant tail of `requestWithdraw`. -/
def reqNormalState (X : ContractState) (strat : Address) (amt und : Uint256) (tr : Address) : ContractState :=
  withdrawOpsState
    (hopEffect (reqPreState X strat und tr) strat (fun w =>
      strategyWithdrawState w (reqNet X strat und tr) X.sender und
        (w.storageWords (.contractSlot X.thisAddress.toNat 290)))) tr amt und

/-- Post-state of the instant tail of `requestWithdraw`. -/
def reqInstantState (X : ContractState) (strat : Address) (amt und : Uint256) (tr : Address) : ContractState :=
  withdrawOpsState (hopEffect X strat (fun w => instantRequestState w und X.sender)) tr amt und

@[simp] theorem reqInterest_withJ (X : ContractState) e c r a b tr : reqInterest (withJ X e c r) a b tr = reqInterest X a b tr := rfl
@[simp] theorem reqFees_withJ (X : ContractState) e c r a b tr : reqFees (withJ X e c r) a b tr = reqFees X a b tr := rfl
@[simp] theorem reqNet_withJ (X : ContractState) e c r a b tr : reqNet (withJ X e c r) a b tr = reqNet X a b tr := rfl
@[simp] theorem reqPendingFees_withJ (X : ContractState) e c r a b tr : reqPendingFees (withJ X e c r) a b tr = reqPendingFees X a b tr := rfl
@[simp] theorem reqAdjustment_withJ (X : ContractState) e c r a b tr : reqAdjustment (withJ X e c r) a b tr = reqAdjustment X a b tr := rfl

@[simp] theorem reqPreState_thisAddress (X : ContractState) a b tr : (reqPreState X a b tr).thisAddress = X.thisAddress := rfl
@[simp] theorem reqPreState_sender (X : ContractState) a b tr : (reqPreState X a b tr).sender = X.sender := rfl

theorem reqPreState_withJ (X : ContractState) e c r a b tr :
    reqPreState (withJ X e c r) a b tr = withJ (reqPreState X a b tr) e c r := rfl

theorem reqNormalState_withJ (X : ContractState) e c r strat amt und tr :
    reqNormalState (withJ X e c r) strat amt und tr = withJ (reqNormalState X strat amt und tr) e c r := by
  unfold reqNormalState
  simp only [reqPreState_withJ, reqNet_withJ, withJ_sender, withJ_thisAddress]
  rw [hopEffect_withJ (f := fun w => strategyWithdrawState w (reqNet X strat und tr) X.sender und
        (w.storageWords (.contractSlot X.thisAddress.toNat 290)))
      (fun Y e c r => by
        simp only [strategyWithdrawState_withJ, withJ_storageWords])]
  exact withdrawOpsState_withJ _ _ _ _ _ _ _

theorem reqInstantState_withJ (X : ContractState) e c r strat amt und tr :
    reqInstantState (withJ X e c r) strat amt und tr = withJ (reqInstantState X strat amt und tr) e c r := by
  unfold reqInstantState
  simp only [withJ_sender]
  rw [hopEffect_withJ (f := fun w => instantRequestState w und X.sender)
      (fun Y e c r => instantRequestState_withJ Y e c r _ _)]
  exact withdrawOpsState_withJ _ _ _ _ _ _ _


theorem reqNormal_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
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
    v = reqNet X strat und tr ∧ Jrnl (reqNormalState X strat amt und tr) t ∧
      reqAdjustmentChecked X strat und tr := by
  subst hsnd
  peel dsc s1 hci
  obtain ⟨hciv, hcij⟩ := calcInterestWithdrawRequest_value href hw hci
  obtain ⟨e1a, c1a, r1a, rfl⟩ := hcij.exists'
  subst hciv
  dsimp only at h
  peel tf s2 htf
  obtain ⟨htfv, htff⟩ := totalWithdrawFees_value htf
  have hj2 : Jrnl (withJ X e1a c1a r1a) s2 := frame_jrnl htff
  have hj : Jrnl X s2 := by
    unfold Jrnl at hj2 ⊢
    exact hj2
  obtain ⟨e1, c1, r1, rfl⟩ := hj.exists'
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
  have hJ := strategyRequestWithdraw_hop (href_of_keep href hk) (hw.of_keep hk) hreq
  rw [totalWithdrawFeesValue_withJ] at htfv
  have hadj' : adj = X.readSlot adjustmentSlot := by
    rw [hadj]
    simp only [adjustmentSlot, pendingWithdrawFeesSlot]
    rw [ContractState.readSlot_writeSlot_other _ (by decide)]
    rfl
  have hpw' : pw = X.readSlot pendingWithdrawFeesSlot := by rw [hpw]; rfl
  have hfn' : fn = reqPendingFees X strat und tr := by
    rw [hfn, hpw']; unfold reqPendingFees reqFees reqInterest; rw [htfv]
  have han' : toUint256 an = reqAdjustment X strat und tr := by
    rw [han, hadj']; rfl
  have hnet' : net = reqNet X strat und tr := by
    rw [hnet, hgross]; unfold reqNet reqFees reqInterest; rw [htfv]
  have hS : ((((withJ X e1 c1 r1).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot fn).writeSlot
      IdleCDOEpochVariant.interestForOverUnderPerformance.slot (toUint256 an))) = withJ (reqPreState X strat und tr) e1 c1 r1 := by
    rw [hfn', han']; rfl
  rw [hS] at hJ
  subst hnet'
  simp only [withJ_thisAddress, withJ_sender, reqPreState_thisAddress] at hJ
  rw [hopEffect_withJ (f := fun w => strategyWithdrawState w (reqNet X strat und tr) X.sender und
        (w.storageWords (.contractSlot X.thisAddress.toNat 290)))
      (fun Y e c r => by simp only [strategyWithdrawState_withJ, withJ_storageWords])] at hJ
  obtain ⟨e2, c2, r2, rfl⟩ := hJ.of_withJ.exists'
  peel _u s6 hwo
  obtain ⟨hv, ht⟩ := pure_success.mp h
  subst hv
  have hJ2 := withdrawOps_success (by simpa using htr) hwo
  refine ⟨rfl, ?_, ?_⟩
  · rw [← ht]
    rw [withdrawOpsState_withJ] at hJ2
    unfold reqNormalState
    exact hJ2.of_withJ
  · unfold reqAdjustmentChecked
    rw [← hadj']
    intro hnone
    rw [hnone] at hchk
    cases hchk


theorem reqInstant_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amt und : Uint256} {snd : Address} {X t : ContractState} {v : Uint256}
    (hw : CdoWired strat tok aa bb X) (htr : X.thisAddress ≠ tr) (hsnd : snd = X.sender)
    (h : (do
      IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx strat und snd
      IdleCDOEpochVariant._withdrawOps ctx amt und tr
      Pure.pure und : Contract Uint256) X = .success v t) :
    v = und ∧ Jrnl (reqInstantState X strat amt und tr) t := by
  subst hsnd
  peel _r s1 hreq
  have hJ := strategyRequestInstantWithdraw_hop hw hreq
  obtain ⟨e1, c1, r1, rfl⟩ := hJ.exists'
  peel _u s2 hwo
  obtain ⟨hv, ht⟩ := pure_success.mp h
  subst hv
  have hJ2 := withdrawOps_success (by simpa using htr) hwo
  refine ⟨rfl, ?_⟩
  rw [← ht]
  rw [withdrawOpsState_withJ] at hJ2
  unfold reqInstantState
  exact hJ2.of_withJ


/-- The per-tranche request gate read by `requestWithdraw` (pre-state). -/
def withdrawAllowed (s : ContractState) (tr : Address) : Prop :=
  if tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot then s.readSlot allowAAWithdrawRequestSlot ≠ 0
  else s.readSlot allowBBWithdrawRequestSlot ≠ 0

/-- State after the skim of donated assets and the epoch accounting step. -/
def epochPrelude (s : ContractState) (strat tok : Address) : ContractState :=
  updateAccountingState sdEpoch (skimState s tok) strat tok

/-- The tranche amount requested (`0` means the caller's whole balance). -/
def reqAmount (U : ContractState) (tr : Address) (amount0 : Uint256) : Uint256 :=
  if amount0 == 0 then trancheBalanceValue U tr U.sender else amount0

/-- The underlyings the tranche amount is worth. -/
def reqUnderlyings (U : ContractState) (tr : Address) (amount0 : Uint256) : Uint256 :=
  trancheToUnderlyingsValue U (reqAmount U tr amount0) tr

/-- Instant withdrawals are enabled and the last epoch APR exceeds the current one by the delta. -/
def instantTaken (U : ContractState) (strat : Address) : Prop :=
  instantEnabledValue U = true ∧
    U.readSlot lastEpochAprSlot >
      EVM.Uint256.add (strategyUnscaledAprValue U strat) (U.readSlot instantWithdrawAprDeltaSlot)

instance (U : ContractState) (strat : Address) : Decidable (instantTaken U strat) := by
  unfold instantTaken; infer_instance

/-- Explicit post-state of `IdleCDOEpochVariant.requestWithdraw`. -/
def requestWithdrawState (s : ContractState) (strat tok tr : Address) (amount0 : Uint256) : ContractState :=
  let U := epochPrelude s strat tok
  if instantTaken U strat then
    reqInstantState U strat (reqAmount U tr amount0) (reqUnderlyings U tr amount0) tr
  else reqNormalState U strat (reqAmount U tr amount0) (reqUnderlyings U tr amount0) tr

/-- Explicit return value of `IdleCDOEpochVariant.requestWithdraw`. -/
def requestWithdrawReturn (s : ContractState) (strat tok tr : Address) (amount0 : Uint256) : Uint256 :=
  let U := epochPrelude s strat tok
  if instantTaken U strat then reqUnderlyings U tr amount0
  else reqNet U strat (reqUnderlyings U tr amount0) tr

theorem cdo_requestWithdraw_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    (tr = aa ∨ tr = bb) ∧ withdrawAllowed s tr ∧
    v = requestWithdrawReturn s strat tok tr amount ∧
    Jrnl (requestWithdrawState s strat tok tr amount) t ∧
    (¬ instantTaken (epochPrelude s strat tok) strat →
      reqAdjustmentChecked (epochPrelude s strat tok) strat
        (reqUnderlyings (epochPrelude s strat tok) tr amount) tr) := by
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

end ParetoCreditVault.Audit.Verity.Source.Steps
