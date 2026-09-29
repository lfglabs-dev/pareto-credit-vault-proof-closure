import ParetoCreditVault.Audit.Verity.Source.Steps.Witnesses

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-!
Per-channel projections of the explicit post-states of the Steps track, stated with named slot
constants. Every corollary reads one storage channel of the post-state of a success theorem
(`Steps.depositAA_success`, `Steps.cdo_requestWithdraw_success`, ...) and gives its value as a
function of the pre-state.
-/
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-! ### Named slot constants (CDO scalar channels and tranche / strategy words) -/

/-- The ERC-20 `_totalSupply` word of a tranche, in the tranche's own world. -/
abbrev trancheSupplySlot : Nat := 2
/-- `IdleCreditVault.pendingWithdraws` (strategy world). -/
abbrev stratPendingWithdrawsSlot : Nat := Strategy.IdleCreditVault.pendingWithdraws.slot
/-- `IdleCreditVault.pendingInstantWithdraws` (strategy world). -/
abbrev stratPendingInstantSlot : Nat := Strategy.IdleCreditVault.pendingInstantWithdraws.slot

/-! ### Accounting channels after `_updateAccounting` -/

theorem sdParent_readSlot (u : ContractState) (n : Nat) : (sdParent u).readSlot n = u.readSlot n := rfl

theorem sdEpoch_readSlot_nav (u : ContractState) (n : Nat) (h1 : n ≠ pausedSlot)
    (h2 : n ≠ allowBBWithdrawRequestSlot) (h3 : n ≠ skipDefaultCheckSlot) :
    (sdEpoch u).readSlot n = u.readSlot n := by
  unfold sdEpoch
  rw [ContractState.readSlot_writeSlot_other _ h3, ContractState.readSlot_writeSlot_other _ h2]
  split
  · rfl
  · rw [ContractState.readSlot_writeSlot_other _ h1]

/-- Saved AA price after the accounting step. -/
theorem updateAccounting_priceAA (sd : ContractState → ContractState) (s : ContractState) (strat tok : Address) :
    (updateAccountingState sd s strat tok).readSlot priceAASlot =
      (if uaShutdown s strat tok && uaNav s strat tok == 0 then 0 else (uaAA s strat tok).1) := by
  unfold updateAccountingState
  dsimp only
  rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_same]

/-- Saved BB price after the accounting step. -/
theorem updateAccounting_priceBB (sd : ContractState → ContractState) (s : ContractState) (strat tok : Address) :
    (updateAccountingState sd s strat tok).readSlot priceBBSlot = (uaBB s strat tok).1 := by
  unfold updateAccountingState
  dsimp only
  rw [ContractState.readSlot_writeSlot_same]


theorem uaNavState_lastNAVAA (s : ContractState) (strat tok : Address) :
    (uaNavState s strat tok).readSlot lastNAVAASlot = uaNewNavAA s strat tok := by
  unfold uaNavState
  rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_same]

theorem uaNavState_lastNAVBB (s : ContractState) (strat tok : Address) :
    (uaNavState s strat tok).readSlot lastNAVBBSlot = uaNewNavBB s strat tok := by
  unfold uaNavState
  rw [ContractState.readSlot_writeSlot_same]

/-- Saved AA NAV after the accounting step, for a shutdown hook that leaves it alone. -/
theorem updateAccounting_lastNAVAA (sd : ContractState → ContractState)
    (hsd : ∀ u, (sd u).readSlot lastNAVAASlot = u.readSlot lastNAVAASlot)
    (s : ContractState) (strat tok : Address) :
    (updateAccountingState sd s strat tok).readSlot lastNAVAASlot = uaNewNavAA s strat tok := by
  unfold updateAccountingState
  dsimp only
  rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide)]
  split
  · rw [hsd]; exact uaNavState_lastNAVAA s strat tok
  · exact uaNavState_lastNAVAA s strat tok

/-- Saved BB NAV after the accounting step, for a shutdown hook that leaves it alone. -/
theorem updateAccounting_lastNAVBB (sd : ContractState → ContractState)
    (hsd : ∀ u, (sd u).readSlot lastNAVBBSlot = u.readSlot lastNAVBBSlot)
    (s : ContractState) (strat tok : Address) :
    (updateAccountingState sd s strat tok).readSlot lastNAVBBSlot = uaNewNavBB s strat tok := by
  unfold updateAccountingState
  dsimp only
  rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide)]
  split
  · rw [hsd]; exact uaNavState_lastNAVBB s strat tok
  · exact uaNavState_lastNAVBB s strat tok

/-- Unclaimed fees after the accounting step: accrued management fees plus the performance fee
on a positive gain. -/
def uaUnclaimedFees (s : ContractState) (strat tok : Address) : Uint256 :=
  if uaNav s strat tok > uaLastNAV s then
    EVM.Uint256.add (accruedManagementFees s strat)
      (EVM.Uint256.div (EVM.Uint256.mul (EVM.Uint256.sub (uaNav s strat tok) (uaLastNAV s))
        (s.readSlot feeSlot)) IdleCDOCreditVault.FULL_ALLOC)
  else accruedManagementFees s strat

theorem managementAccrued_unclaimedFees (s : ContractState) (strat : Address) :
    (managementAccruedState s strat).readSlot unclaimedFeesSlot = accruedManagementFees s strat := by
  unfold managementAccruedState
  rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_same]

theorem managementAccrued_fee (s : ContractState) (strat : Address) :
    (managementAccruedState s strat).readSlot feeSlot = s.readSlot feeSlot := by
  unfold managementAccruedState
  rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide)]

theorem managementAccrued_harvest (s : ContractState) (strat : Address) :
    (managementAccruedState s strat).readSlot latestHarvestBlockSlot = s.blockTimestamp := by
  unfold managementAccruedState
  rw [ContractState.readSlot_writeSlot_same]

theorem uaFeeState_unclaimedFees (s : ContractState) (strat tok : Address) :
    (uaFeeState s strat tok).readSlot unclaimedFeesSlot = uaUnclaimedFees s strat tok := by
  unfold uaFeeState uaUnclaimedFees
  dsimp only
  split
  · rw [ContractState.readSlot_writeSlot_same, managementAccrued_unclaimedFees, managementAccrued_fee]
  · exact managementAccrued_unclaimedFees s strat

/-- Unclaimed fees after the accounting step, for a shutdown hook that leaves them alone. -/
theorem updateAccounting_unclaimedFees (sd : ContractState → ContractState)
    (hsd : ∀ u, (sd u).readSlot unclaimedFeesSlot = u.readSlot unclaimedFeesSlot)
    (s : ContractState) (strat tok : Address) :
    (updateAccountingState sd s strat tok).readSlot unclaimedFeesSlot = uaUnclaimedFees s strat tok := by
  unfold updateAccountingState
  dsimp only
  rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide)]
  have hn : (uaNavState s strat tok).readSlot unclaimedFeesSlot = uaUnclaimedFees s strat tok := by
    unfold uaNavState
    rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide)]
    exact uaFeeState_unclaimedFees s strat tok
  split
  · rw [hsd]; exact hn
  · exact hn

/-- The harvest timestamp after the accounting step is the current block time. -/
theorem updateAccounting_latestHarvestBlock (sd : ContractState → ContractState)
    (hsd : ∀ u, (sd u).readSlot latestHarvestBlockSlot = u.readSlot latestHarvestBlockSlot)
    (s : ContractState) (strat tok : Address) :
    (updateAccountingState sd s strat tok).readSlot latestHarvestBlockSlot = s.blockTimestamp := by
  unfold updateAccountingState
  dsimp only
  rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide)]
  have hn : (uaNavState s strat tok).readSlot latestHarvestBlockSlot = s.blockTimestamp := by
    unfold uaNavState uaFeeState
    dsimp only
    rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide)]
    split
    · rw [ContractState.readSlot_writeSlot_other _ (by decide)]
      exact managementAccrued_harvest s strat
    · exact managementAccrued_harvest s strat
  split
  · rw [hsd]; exact hn
  · exact hn

theorem sdEpoch_nav_aa (u : ContractState) : (sdEpoch u).readSlot lastNAVAASlot = u.readSlot lastNAVAASlot :=
  sdEpoch_readSlot_nav u _ (by decide) (by decide) (by decide)
theorem sdEpoch_nav_bb (u : ContractState) : (sdEpoch u).readSlot lastNAVBBSlot = u.readSlot lastNAVBBSlot :=
  sdEpoch_readSlot_nav u _ (by decide) (by decide) (by decide)
theorem sdEpoch_unclaimedFees (u : ContractState) : (sdEpoch u).readSlot unclaimedFeesSlot = u.readSlot unclaimedFeesSlot :=
  sdEpoch_readSlot_nav u _ (by decide) (by decide) (by decide)
theorem sdEpoch_latestHarvestBlock (u : ContractState) :
    (sdEpoch u).readSlot latestHarvestBlockSlot = u.readSlot latestHarvestBlockSlot :=
  sdEpoch_readSlot_nav u _ (by decide) (by decide) (by decide)


theorem readSlot_eq_sw (s : ContractState) (n : Nat) : s.readSlot n = s.storageWords (.slot n) := rfl

/-! ### `requestWithdraw`: channels relative to the post-accounting state `U = epochPrelude s` -/

/-- Outside the NAV slots, the split ratio, the two fee/adjustment scalars, the burn keys and the
strategy request keys, `requestWithdraw` leaves every key as the accounting step left it. -/
theorem requestWithdrawState_relU {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : CdoWired strat tok aa bb s) (k : StorageKey)
    (hk : ¬ OwnAlias s.thisAddress.toNat k) (hwf : WfKey k)
    (hN1 : k ≠ .slot lastNAVAASlot) (hN2 : k ≠ .slot lastNAVBBSlot)
    (hSp : k ≠ .slot trancheAPRSplitRatioSlot) (hPf : k ≠ .slot pendingWithdrawFeesSlot)
    (hAd : k ≠ .slot adjustmentSlot) (hB : ¬ BurnW s tr k) (hSt : ¬ StratReqW s.thisAddress strat s.sender k) :
    (requestWithdrawState s strat tok tr amount).storageWords k =
      (epochPrelude s strat tok).storageWords k := by
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hsend : (epochPrelude s strat tok).sender = s.sender := hkU.sender_eq
  have hkU' : ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat k := by rw [hthis]; exact hk
  have hB' : ¬ BurnW (epochPrelude s strat tok) tr k := by simpa [BurnW, hsend] using hB
  have hSt' : ¬ StratReqW (epochPrelude s strat tok).thisAddress strat (epochPrelude s strat tok).sender k := by
    rw [hthis, hsend]; exact hSt
  unfold requestWithdrawState
  dsimp only
  split
  · exact reqInstant_frame (tr := tr) _ _ _ k hkU' hwf (by simp only [not_or]; exact ⟨hN1, hN2, hSp, hB', hSt'⟩)
  · exact reqNormal_frame (tr := tr) _ _ _ k hkU' hwf
      (by simp only [not_or]; exact ⟨hN1, hN2, hSp, hPf, hAd, hB', hSt'⟩)


theorem cdo_requestWithdraw_expectedEpochInterest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    t.readSlot expectedEpochInterestSlot = s.readSlot expectedEpochInterestSlot := by
  rw [readSlot_eq_sw, readSlot_eq_sw]
  refine cdo_requestWithdraw_frame href hw hkey h (.slot expectedEpochInterestSlot) (by simp [OwnAlias]) trivial ?_
  simp [RequestW, AccW, SkimW, BurnW, StratReqW]
  decide


/-- The shared hypotheses of the `requestWithdraw` channel corollaries. -/
theorem cdo_requestWithdraw_sw {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) (k : StorageKey) :
    t.storageWords k = (requestWithdrawState s strat tok tr amount).storageWords k := by
  rw [(cdo_requestWithdraw_success href hw hkey h).2.2.2.1.sw]

theorem cdo_requestWithdraw_priceAA {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    t.readSlot priceAASlot =
      (if uaShutdown (skimState s tok) strat tok && uaNav (skimState s tok) strat tok == 0 then 0
       else (uaAA (skimState s tok) strat tok).1) := by
  rw [readSlot_eq_sw, cdo_requestWithdraw_sw href hw hkey h,
    requestWithdrawState_relU (tr := tr) amount hw (.slot priceAASlot) (by simp [OwnAlias]) (by simp [WfKey]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simp [BurnW]) (by simp [StratReqW]),
    ← readSlot_eq_sw]
  exact updateAccounting_priceAA sdEpoch (skimState s tok) strat tok

theorem cdo_requestWithdraw_priceBB {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    t.readSlot priceBBSlot = (uaBB (skimState s tok) strat tok).1 := by
  rw [readSlot_eq_sw, cdo_requestWithdraw_sw href hw hkey h,
    requestWithdrawState_relU (tr := tr) amount hw (.slot priceBBSlot) (by simp [OwnAlias]) (by simp [WfKey]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simp [BurnW]) (by simp [StratReqW]),
    ← readSlot_eq_sw]
  exact updateAccounting_priceBB sdEpoch (skimState s tok) strat tok

theorem cdo_requestWithdraw_unclaimedFees {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    t.readSlot unclaimedFeesSlot = uaUnclaimedFees (skimState s tok) strat tok := by
  rw [readSlot_eq_sw, cdo_requestWithdraw_sw href hw hkey h,
    requestWithdrawState_relU (tr := tr) amount hw (.slot unclaimedFeesSlot) (by simp [OwnAlias]) (by simp [WfKey]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simp [BurnW]) (by simp [StratReqW]),
    ← readSlot_eq_sw]
  exact updateAccounting_unclaimedFees sdEpoch (fun u => sdEpoch_unclaimedFees u) (skimState s tok) strat tok


/-! ### `requestWithdraw`: fee and adjustment channels -/

theorem cdo_requestWithdraw_pendingWithdrawFees {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    t.readSlot pendingWithdrawFeesSlot =
      (if instantTaken (epochPrelude s strat tok) strat then s.readSlot pendingWithdrawFeesSlot
       else reqPendingFees (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr) := by
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hsend : (epochPrelude s strat tok).sender = s.sender := hkU.sender_eq
  have hkU' : ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat (.slot pendingWithdrawFeesSlot) := by
    simp [OwnAlias]
  have hpre : (epochPrelude s strat tok).storageWords (.slot pendingWithdrawFeesSlot) =
      s.storageWords (.slot pendingWithdrawFeesSlot) :=
    prelude_frame hw _ (by simp [OwnAlias]) (by simp [WfKey]) (by simp [AccW]; decide) (by simp [SkimW])
  rw [readSlot_eq_sw, cdo_requestWithdraw_sw href hw hkey h]
  unfold requestWithdrawState
  dsimp only
  split
  · rw [reqInstant_frame (tr := tr) _ _ _ _ hkU' (by simp [WfKey])
      (by simp [BurnW, StratReqW]; decide), hpre]
    rfl
  · rw [reqNormal_frame_pre (strat := strat) (tr := tr) _ _ _ _ hkU' (by simp [WfKey])
      (by simp [BurnW, StratReqW]; decide)]
    unfold reqPreState
    rw [ContractState.storageWords_writeSlot, if_neg (by simp; decide)]
    rw [ContractState.storageWords_writeSlot]
    simp


theorem cdo_requestWithdraw_adjustment {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    t.readSlot adjustmentSlot =
      (if instantTaken (epochPrelude s strat tok) strat then s.readSlot adjustmentSlot
       else reqAdjustment (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr) := by
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hkU' : ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat (.slot adjustmentSlot) := by
    simp [OwnAlias]
  have hpre : (epochPrelude s strat tok).storageWords (.slot adjustmentSlot) =
      s.storageWords (.slot adjustmentSlot) :=
    prelude_frame hw _ (by simp [OwnAlias]) (by simp [WfKey]) (by simp [AccW]; decide) (by simp [SkimW])
  rw [readSlot_eq_sw, cdo_requestWithdraw_sw href hw hkey h]
  unfold requestWithdrawState
  dsimp only
  split
  · rw [reqInstant_frame (tr := tr) _ _ _ _ hkU' (by simp [WfKey])
      (by simp [BurnW, StratReqW]; decide), hpre]
    rfl
  · rw [reqNormal_frame_pre (strat := strat) (tr := tr) _ _ _ _ hkU' (by simp [WfKey])
      (by simp [BurnW, StratReqW]; decide)]
    unfold reqPreState
    rw [ContractState.storageWords_writeSlot]
    simp

/-! ### `requestWithdraw`: saved NAVs -/

theorem withdrawOps_lastNAVAA (S : ContractState) (tr : Address) (amt und : Uint256)
    (hne : S.thisAddress ≠ tr) :
    (withdrawOpsState S tr amt und).readSlot lastNAVAASlot =
      (if tr == S.readAddrSlot aaTrancheSlot then EVM.Uint256.sub (S.readSlot lastNAVAASlot) und
       else S.readSlot lastNAVAASlot) := by
  unfold withdrawOpsState
  dsimp only
  rw [readSlot_eq_sw, updateSplit_frame _ _ _ (by decide), ← readSlot_eq_sw]
  unfold burnSharesState
  dsimp only
  have hb := hopEffect_readSlot (s := S) (callee := tr) (f := fun w => erc20Burn w S.sender amt) (natne hne)
    (erc20Burn_ownWorld _ _ _) lastNAVAASlot
  split
  · rw [ContractState.readSlot_writeSlot_same]
  · rw [ContractState.readSlot_writeSlot_other _ (by decide)]
    exact hb

theorem withdrawOps_lastNAVBB (S : ContractState) (tr : Address) (amt und : Uint256)
    (hne : S.thisAddress ≠ tr) :
    (withdrawOpsState S tr amt und).readSlot lastNAVBBSlot =
      (if tr == S.readAddrSlot aaTrancheSlot then S.readSlot lastNAVBBSlot
       else EVM.Uint256.sub (S.readSlot lastNAVBBSlot) und) := by
  unfold withdrawOpsState
  dsimp only
  rw [readSlot_eq_sw, updateSplit_frame _ _ _ (by decide), ← readSlot_eq_sw]
  unfold burnSharesState
  dsimp only
  have hb := hopEffect_readSlot (s := S) (callee := tr) (f := fun w => erc20Burn w S.sender amt) (natne hne)
    (erc20Burn_ownWorld _ _ _) lastNAVBBSlot
  split
  · rw [ContractState.readSlot_writeSlot_other _ (by decide)]
    exact hb
  · rw [ContractState.readSlot_writeSlot_same]


/-- The state `requestWithdraw` reaches just before `_withdrawOps`: after the strategy request. -/
def reqHopState (U : ContractState) (strat : Address) (und : Uint256) (tr : Address) : ContractState :=
  if instantTaken U strat then hopEffect U strat (fun w => instantRequestState w und U.sender)
  else hopEffect (reqPreState U strat und tr) strat (fun w =>
    strategyWithdrawState w (reqNet U strat und tr) U.sender und
      (w.storageWords (.contractSlot U.thisAddress.toNat 290)))

theorem requestWithdrawState_eq_ops (s : ContractState) (strat tok tr : Address) (amount : Uint256) :
    requestWithdrawState s strat tok tr amount =
      withdrawOpsState (reqHopState (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr)
        tr (reqAmount (epochPrelude s strat tok) tr amount) (reqUnderlyings (epochPrelude s strat tok) tr amount) := by
  unfold requestWithdrawState reqInstantState reqNormalState reqHopState
  dsimp only
  split_ifs <;> rfl

@[simp] theorem reqHopState_thisAddress (U : ContractState) (strat : Address) (und : Uint256) (tr : Address) :
    (reqHopState U strat und tr).thisAddress = U.thisAddress := by
  unfold reqHopState; split <;> rfl

@[simp] theorem reqHopState_sender (U : ContractState) (strat : Address) (und : Uint256) (tr : Address) :
    (reqHopState U strat und tr).sender = U.sender := by
  unfold reqHopState; split <;> rfl

theorem reqHopState_sw (U : ContractState) (strat : Address) (und : Uint256) (tr : Address) (k : StorageKey)
    (hk : ¬ OwnAlias U.thisAddress.toNat k) (hwf : WfKey k)
    (hPf : k ≠ .slot pendingWithdrawFeesSlot) (hAd : k ≠ .slot adjustmentSlot)
    (hSt : ¬ StratReqW U.thisAddress strat U.sender k) :
    (reqHopState U strat und tr).storageWords k = U.storageWords k := by
  unfold reqHopState
  split
  · exact strategyInstantHop_frame U strat und U.sender k hk hwf hSt
  · have h1 := strategyWithdrawHop_frame (reqPreState U strat und tr) strat (reqNet U strat und tr) und U.sender k
      (by simpa using hk) hwf (by simpa using hSt)
    refine h1.trans ?_
    unfold reqPreState
    simp only [ContractState.writeSlot]
    rw [if_neg (by simpa using hAd), if_neg (by simpa using hPf)]

/-- Saved AA NAV after `requestWithdraw`, relative to the post-accounting state. -/
theorem cdo_requestWithdraw_lastNAVAA_U {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    t.readSlot lastNAVAASlot =
      (if tr == s.readAddrSlot aaTrancheSlot then
        EVM.Uint256.sub ((epochPrelude s strat tok).readSlot lastNAVAASlot)
          (reqUnderlyings (epochPrelude s strat tok) tr amount)
       else (epochPrelude s strat tok).readSlot lastNAVAASlot) := by
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hne : s.thisAddress ≠ tr := by
    obtain ⟨htr, -⟩ := cdo_requestWithdraw_success href hw hkey h
    rcases htr with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  have hkU' : ∀ k, ¬ OwnAlias s.thisAddress.toNat k → ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat k :=
    fun k hk => by rw [hthis]; exact hk
  have hSN : (reqHopState (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr).readSlot
      lastNAVAASlot = (epochPrelude s strat tok).readSlot lastNAVAASlot := by
    rw [readSlot_eq_sw, readSlot_eq_sw]
    exact reqHopState_sw _ _ _ _ _ (hkU' _ (by simp [OwnAlias])) (by simp [WfKey]) (by decide) (by decide)
      (by simp [StratReqW])
  have hSA : (reqHopState (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr).readAddrSlot
      aaTrancheSlot = s.readAddrSlot aaTrancheSlot := by
    have h1 := reqHopState_sw (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr
      (.addr aaTrancheSlot) (hkU' _ (by simp [OwnAlias])) (by simp [WfKey]) (by simp) (by simp)
      (by simp [StratReqW])
    have h2 := hkU.keys (.addr aaTrancheSlot) trivial
    show wordToAddress _ = wordToAddress _
    rw [h1, h2]
  rw [readSlot_eq_sw t, cdo_requestWithdraw_sw href hw hkey h, requestWithdrawState_eq_ops, ← readSlot_eq_sw,
    withdrawOps_lastNAVAA _ _ _ _ (by rw [reqHopState_thisAddress, hthis]; exact hne), hSN, hSA]


/-- Saved BB NAV after `requestWithdraw`, relative to the post-accounting state. -/
theorem cdo_requestWithdraw_lastNAVBB_U {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    t.readSlot lastNAVBBSlot =
      (if tr == s.readAddrSlot aaTrancheSlot then (epochPrelude s strat tok).readSlot lastNAVBBSlot
       else EVM.Uint256.sub ((epochPrelude s strat tok).readSlot lastNAVBBSlot)
          (reqUnderlyings (epochPrelude s strat tok) tr amount)) := by
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hne : s.thisAddress ≠ tr := by
    obtain ⟨htr, -⟩ := cdo_requestWithdraw_success href hw hkey h
    rcases htr with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  have hkU' : ∀ k, ¬ OwnAlias s.thisAddress.toNat k → ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat k :=
    fun k hk => by rw [hthis]; exact hk
  have hSN : (reqHopState (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr).readSlot
      lastNAVBBSlot = (epochPrelude s strat tok).readSlot lastNAVBBSlot := by
    rw [readSlot_eq_sw, readSlot_eq_sw]
    exact reqHopState_sw _ _ _ _ _ (hkU' _ (by simp [OwnAlias])) (by simp [WfKey]) (by decide) (by decide)
      (by simp [StratReqW])
  have hSA : (reqHopState (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr).readAddrSlot
      aaTrancheSlot = s.readAddrSlot aaTrancheSlot := by
    have h1 := reqHopState_sw (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr
      (.addr aaTrancheSlot) (hkU' _ (by simp [OwnAlias])) (by simp [WfKey]) (by simp) (by simp)
      (by simp [StratReqW])
    have h2 := hkU.keys (.addr aaTrancheSlot) trivial
    show wordToAddress _ = wordToAddress _
    rw [h1, h2]
  rw [readSlot_eq_sw t, cdo_requestWithdraw_sw href hw hkey h, requestWithdrawState_eq_ops, ← readSlot_eq_sw,
    withdrawOps_lastNAVBB _ _ _ _ (by rw [reqHopState_thisAddress, hthis]; exact hne), hSN, hSA]


/-- Saved AA NAV after `requestWithdraw` as a function of the pre-state `s`. -/
theorem cdo_requestWithdraw_lastNAVAA {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    t.readSlot lastNAVAASlot =
      (if tr == s.readAddrSlot aaTrancheSlot then
        EVM.Uint256.sub (uaNewNavAA (skimState s tok) strat tok)
          (reqUnderlyings (epochPrelude s strat tok) tr amount)
       else uaNewNavAA (skimState s tok) strat tok) := by
  rw [cdo_requestWithdraw_lastNAVAA_U href hw hkey h]
  have := updateAccounting_lastNAVAA sdEpoch (fun u => sdEpoch_nav_aa u) (skimState s tok) strat tok
  unfold epochPrelude
  rw [this]

/-- Saved BB NAV after `requestWithdraw` as a function of the pre-state `s`. -/
theorem cdo_requestWithdraw_lastNAVBB {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    t.readSlot lastNAVBBSlot =
      (if tr == s.readAddrSlot aaTrancheSlot then uaNewNavBB (skimState s tok) strat tok
       else EVM.Uint256.sub (uaNewNavBB (skimState s tok) strat tok)
          (reqUnderlyings (epochPrelude s strat tok) tr amount)) := by
  rw [cdo_requestWithdraw_lastNAVBB_U href hw hkey h]
  have := updateAccounting_lastNAVBB sdEpoch (fun u => sdEpoch_nav_bb u) (skimState s tok) strat tok
  unfold epochPrelude
  rw [this]


/-! ### `requestWithdraw`: tranche supply and share balance -/

theorem hopEffect_sw_val (s : ContractState) (callee : Address) (f : ContractState → ContractState)
    (k : StorageKey) (hp : HopKey callee.toNat k) :
    (hopEffect s callee f).storageWords k =
      (f (s.enterHop s.thisAddress callee)).storageWords (toInner s.thisAddress.toNat callee.toNat k) := by
  unfold hopEffect
  simp only [withJ_storageWords]
  exact exit_sw _ _ _ _ _ hp

theorem erc20Burn_supply (e : ContractState) (a : Address) (n : Uint256) :
    (erc20Burn e a n).storageWords (.slot trancheSupplySlot) =
      EVM.Uint256.sub (e.storageWords (.slot trancheSupplySlot)) n := by
  unfold erc20Burn
  simp only [ContractState.storageWords_writeSlot, if_true, beq_self_eq_true]
  congr 1

theorem erc20Burn_balance (e : ContractState) (a : Address) (n : Uint256) :
    (erc20Burn e a n).storageWords (.map 0 a) = EVM.Uint256.sub (e.storageWords (.map 0 a)) n := by
  unfold erc20Burn
  rw [ContractState.storageWords_writeSlot, if_neg (by simp)]
  simp [mapState, ContractState.storageWords_writeMap, ContractState.readMap]
  rfl

theorem burnShares_sw_val (S : ContractState) (tr : Address) (user : Address) (amt und : Uint256) (k : StorageKey)
    (hk : k ≠ .slot lastNAVAASlot) (hk2 : k ≠ .slot lastNAVBBSlot) (hp : HopKey tr.toNat k) :
    (burnSharesState S tr user amt und).storageWords k =
      (erc20Burn (S.enterHop S.thisAddress tr) user amt).storageWords (toInner S.thisAddress.toNat tr.toNat k) := by
  unfold burnSharesState
  dsimp only
  split
  · simp only [ContractState.writeSlot]
    rw [if_neg (by simpa using hk)]
    exact hopEffect_sw_val S tr (fun w => erc20Burn w user amt) k hp
  · simp only [ContractState.writeSlot]
    rw [if_neg (by simpa using hk2)]
    exact hopEffect_sw_val S tr (fun w => erc20Burn w user amt) k hp

theorem withdrawOps_supply (S : ContractState) (tr : Address) (amt und : Uint256) :
    (withdrawOpsState S tr amt und).storageWords (.contractSlot tr.toNat trancheSupplySlot) =
      EVM.Uint256.sub (S.storageWords (.contractSlot tr.toNat trancheSupplySlot)) amt := by
  unfold withdrawOpsState
  dsimp only
  rw [updateSplit_frame _ _ _ (by simp),
    burnShares_sw_val S tr S.sender amt und _ (by simp) (by simp) (by simp [HopKey])]
  have hi : toInner S.thisAddress.toNat tr.toNat (.contractSlot tr.toNat trancheSupplySlot) = .slot trancheSupplySlot := by
    simp [toInner]
  rw [hi, erc20Burn_supply]
  rw [ClaimCore.enterHop_slot]

theorem withdrawOps_shareBalance (S : ContractState) (tr : Address) (amt und : Uint256) :
    (withdrawOpsState S tr amt und).storageWords (.scoped tr.toNat (.map 0 S.sender)) =
      EVM.Uint256.sub (S.storageWords (.scoped tr.toNat (.map 0 S.sender))) amt := by
  unfold withdrawOpsState
  dsimp only
  rw [updateSplit_frame _ _ _ (by simp),
    burnShares_sw_val S tr S.sender amt und _ (by simp) (by simp) (by simp [HopKey, StorageKey.isPlainNonSlot])]
  have hi : toInner S.thisAddress.toNat tr.toNat (.scoped tr.toNat (.map 0 S.sender)) = .map 0 S.sender := by
    simp [toInner]
  rw [hi, erc20Burn_balance]
  rw [ClaimCore.enterHop_plainNonSlot (s := S) (A := S.thisAddress) (B := tr) (StorageKey.map 0 S.sender) rfl]


/-- The requester's tranche is one of the two wired tranches, hence not the CDO. -/
theorem cdo_requestWithdraw_tranche_ne {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : s.thisAddress ≠ tr := by
  obtain ⟨htr, -⟩ := cdo_requestWithdraw_success href hw hkey h
  rcases htr with e | e
  · rw [e]; exact hw.ne_aa
  · rw [e]; exact hw.ne_bb

/-- The tranche's total supply after `requestWithdraw`: the burned shares are removed. -/
theorem cdo_requestWithdraw_trancheSupply {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    t.storageWords (.contractSlot tr.toNat trancheSupplySlot) =
      EVM.Uint256.sub (s.storageWords (.contractSlot tr.toNat trancheSupplySlot))
        (reqAmount (epochPrelude s strat tok) tr amount) := by
  have hne := cdo_requestWithdraw_tranche_ne href hw hkey h
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hk : ¬ OwnAlias s.thisAddress.toNat (.contractSlot tr.toNat trancheSupplySlot) := by
    simp only [OwnAlias]; exact fun e => hne (Verity.Core.Address.toNat_injective _ _ e).symm
  have hkU' : ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat (.contractSlot tr.toNat trancheSupplySlot) := by
    rw [hthis]; exact hk
  rw [cdo_requestWithdraw_sw href hw hkey h, requestWithdrawState_eq_ops, withdrawOps_supply,
    reqHopState_sw _ _ _ _ _ hkU' (by simp [WfKey]) (by simp) (by simp) (by simp [StratReqW]),
    prelude_frame hw _ hk (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])]

/-- The requester's share balance after `requestWithdraw`, relative to the post-accounting state. -/
theorem cdo_requestWithdraw_shareBalance_U {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    t.storageWords (.scoped tr.toNat (.map 0 s.sender)) =
      EVM.Uint256.sub ((epochPrelude s strat tok).storageWords (.scoped tr.toNat (.map 0 s.sender)))
        (reqAmount (epochPrelude s strat tok) tr amount) := by
  have hne := cdo_requestWithdraw_tranche_ne href hw hkey h
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hsend : (epochPrelude s strat tok).sender = s.sender := hkU.sender_eq
  have hkU' : ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat (.scoped tr.toNat (.map 0 s.sender)) := by
    rw [hthis]; simp only [OwnAlias]; exact fun e => hne (Verity.Core.Address.toNat_injective _ _ e).symm
  rw [cdo_requestWithdraw_sw href hw hkey h, requestWithdrawState_eq_ops]
  have := withdrawOps_shareBalance (reqHopState (epochPrelude s strat tok) strat
    (reqUnderlyings (epochPrelude s strat tok) tr amount) tr) tr (reqAmount (epochPrelude s strat tok) tr amount)
    (reqUnderlyings (epochPrelude s strat tok) tr amount)
  rw [reqHopState_sender, hsend] at this
  rw [this, reqHopState_sw _ _ _ _ _ hkU' (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp) (by simp)
    (by simp [StratReqW])]


/-! ### Strategy `pendingWithdraws` after a request -/

/-- `pendingWithdraws` as lazy initialization leaves it (a not yet initialized strategy resets it). -/
def requestInit211 (e : ContractState) : Uint256 :=
  if e.readSlot 231 != 0 then e.readSlot 211 else 0

theorem requestInitialized_slot211 (e : ContractState) :
    (requestInitializedState e).readSlot 211 = requestInit211 e := by
  unfold requestInitializedState requestInit211
  split
  · rfl
  · dsimp only
    by_cases h1 : (e.readSlot 211 != 0) = true
    · simp only [h1, if_true]
      rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide),
        ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_same]
    · simp only [h1, if_false]
      rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide)]
      simpa using h1

/-- `pendingWithdraws` after the strategy `requestWithdraw` body. -/
theorem strategyWithdrawState_slot211 (e : ContractState) (a : Uint256) (u : Address) (p d : Uint256) :
    (strategyWithdrawState e a u p d).readSlot 211 =
      (if a == 0 then requestInit211 e
       else if (requestInitializedState e).readSlot 225 != 0 then requestInit211 e
       else if d == 0 then requestInit211 e
       else EVM.Uint256.add (requestInit211 e) a) := by
  unfold strategyWithdrawState
  dsimp only
  split
  · exact requestInitialized_slot211 e
  · split
    · rw [readSlot_eq_sw, mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simp),
        strategyMoveState_frame _ _ _ _ _ (by simp) (by simp) (by simp), ← readSlot_eq_sw]
      exact requestInitialized_slot211 e
    · unfold normalWithdrawState
      dsimp only
      rw [readSlot_eq_sw]
      have hmv : (strategyMoveState (requestInitializedState e) p a u).storageWords (.slot 211) =
          (requestInitializedState e).storageWords (.slot 211) :=
        strategyMoveState_frame _ _ _ _ _ (by simp) (by simp) (by simp)
      have hi := requestInitialized_slot211 e
      rw [readSlot_eq_sw] at hi
      split
      · rw [apr0RequestState_frame _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp),
          mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simp)]
        split
        · rename_i hd
          rw [hmv, hi]
        · rename_i hd
          rw [ContractState.storageWords_writeSlot]
          simp [hd, requestInitialized_slot211]
      · rw [ContractState.storageWords_writeMapChain, if_neg (by simp), mapState_storageWords,
          ContractState.storageWords_writeMap, if_neg (by simp), mapState_storageWords,
          ContractState.storageWords_writeMap, if_neg (by simp)]
        split
        · rename_i hd
          rw [hmv, hi]
        · rename_i hd
          rw [ContractState.storageWords_writeSlot]
          simp [hd, requestInitialized_slot211]


theorem storageWords_writeMapUint_slot (s : ContractState) (n : Nat) (a : Uint256) (v : Uint256) (m : Nat) :
    (s.writeMapUint n a v).storageWords (.slot m) = s.storageWords (.slot m) := rfl

theorem instantRequestState_slot211 (e : ContractState) (a : Uint256) (u : Address) :
    (instantRequestState e a u).readSlot 211 = requestInit211 e := by
  rw [readSlot_eq_sw]
  unfold instantRequestState
  dsimp only
  rw [ContractState.storageWords_writeSlot, if_neg (by simp), storageWords_writeMapUint_slot,
    ContractState.storageWords_writeMapChain, if_neg (by simp),
    mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simp),
    mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simp),
    mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simp), ← readSlot_eq_sw]
  exact requestInitialized_slot211 e

/-- `pendingWithdraws` of the strategy as lazy initialization leaves it, from the CDO's view. -/
def stratInit211 (s : ContractState) (strat : Address) : Uint256 :=
  if s.storageWords (.contractSlot strat.toNat 231) != 0 then s.storageWords (.contractSlot strat.toNat 211) else 0

theorem enter_requestInit211 (X : ContractState) (A strat : Address) :
    requestInit211 (X.enterHop A strat) = stratInit211 X strat := by
  unfold requestInit211 stratInit211
  rw [readSlot_eq_sw, readSlot_eq_sw, ClaimCore.enterHop_slot, ClaimCore.enterHop_slot]


/-- The callee sees the caller's plain world parked under the caller's `contractSlot` channel. -/
theorem enterHop_callerSlot (s : ContractState) (A B : Address) (n : Nat) :
    (s.enterHop A B).storageWords (.contractSlot A.toNat n) = s.storageWords (.slot n) := by
  simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]

theorem reqPreState_contractSlot (U : ContractState) (strat : Address) (und : Uint256) (tr : Address)
    (c n : Nat) :
    (reqPreState U strat und tr).storageWords (.contractSlot c n) = U.storageWords (.contractSlot c n) := by
  unfold reqPreState
  simp only [ContractState.writeSlot]
  rw [if_neg (by simp), if_neg (by simp)]

theorem reqPreState_epochEnd (U : ContractState) (strat : Address) (und : Uint256) (tr : Address) :
    (reqPreState U strat und tr).storageWords (.slot epochEndDateSlot) = U.storageWords (.slot epochEndDateSlot) := by
  unfold reqPreState
  simp only [ContractState.writeSlot]
  rw [if_neg (by simp; decide), if_neg (by simp; decide)]

/-- `pendingWithdraws` of the strategy just after the strategy request of `requestWithdraw`. -/
theorem reqHopState_pending (U : ContractState) (strat : Address) (und : Uint256) (tr : Address) :
    (reqHopState U strat und tr).storageWords (.contractSlot strat.toNat stratPendingWithdrawsSlot) =
      (if instantTaken U strat then stratInit211 U strat
       else if reqNet U strat und tr == 0 then stratInit211 U strat
       else if U.storageWords (.contractSlot strat.toNat 225) != 0 then stratInit211 U strat
       else if U.storageWords (.slot epochEndDateSlot) == 0 then stratInit211 U strat
       else EVM.Uint256.add (stratInit211 U strat) (reqNet U strat und tr)) := by
  have hI211 : toInner U.thisAddress.toNat strat.toNat (.contractSlot strat.toNat stratPendingWithdrawsSlot) =
      .slot 211 := by
    have h211 : stratPendingWithdrawsSlot = 211 := by decide
    simp [toInner, h211]
  have hPre : stratInit211 (reqPreState U strat und tr) strat = stratInit211 U strat := by
    unfold stratInit211
    rw [reqPreState_contractSlot, reqPreState_contractSlot]
  unfold reqHopState
  split
  · rename_i hI
    rw [hopEffect_sw_val _ _ _ _ (by simp [HopKey]), hI211, ← readSlot_eq_sw, instantRequestState_slot211,
      enter_requestInit211]
  · rename_i hI
    rw [hopEffect_sw_val _ _ _ _ (by simp [HopKey]), reqPreState_thisAddress, hI211, ← readSlot_eq_sw, strategyWithdrawState_slot211,
      enter_requestInit211, hPre]
    have h225 : (requestInitializedState ((reqPreState U strat und tr).enterHop U.thisAddress
        strat)).readSlot 225 = U.storageWords (.contractSlot strat.toNat 225) := by
      rw [requestInitialized_readSlot _ _ (by decide) (by decide) (by decide) (by decide), readSlot_eq_sw,
        ClaimCore.enterHop_slot, reqPreState_contractSlot]
    have hend : ((reqPreState U strat und tr).enterHop U.thisAddress strat).storageWords
        (.contractSlot U.thisAddress.toNat 290) = U.storageWords (.slot epochEndDateSlot) := by
      rw [enterHop_callerSlot]
      exact reqPreState_epochEnd U strat und tr
    rw [h225, hend]


/-- The strategy's `pendingWithdraws` after `requestWithdraw`, as a function of the pre-state. -/
theorem cdo_requestWithdraw_stratPendingWithdraws {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    t.storageWords (.contractSlot strat.toNat stratPendingWithdrawsSlot) =
      (if instantTaken (epochPrelude s strat tok) strat then stratInit211 s strat
       else if reqNet (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr == 0
         then stratInit211 s strat
       else if s.storageWords (.contractSlot strat.toNat 225) != 0 then stratInit211 s strat
       else if s.storageWords (.slot epochEndDateSlot) == 0 then stratInit211 s strat
       else EVM.Uint256.add (stratInit211 s strat)
         (reqNet (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr)) := by
  have hkU := epochPrelude_keep hw
  have hpre : ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ AccW k → ¬ SkimW s tok k →
      (epochPrelude s strat tok).storageWords k = s.storageWords k :=
    fun k hk hwf hA hS => prelude_frame hw k hk hwf hA hS
  have hne : s.thisAddress.toNat ≠ strat.toNat := natne hw.ne_strat
  have hk : ∀ c n, c ≠ s.thisAddress.toNat → ¬ OwnAlias s.thisAddress.toNat (.contractSlot c n) := by
    intro c n hc; simp only [OwnAlias]; exact hc
  have hstrat : strat.toNat ≠ s.thisAddress.toNat := fun e => hne e.symm
  have h231 := hpre (.contractSlot strat.toNat 231) (hk _ _ hstrat) (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])
  have h211 := hpre (.contractSlot strat.toNat 211) (hk _ _ hstrat) (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])
  have h225 := hpre (.contractSlot strat.toNat 225) (hk _ _ hstrat) (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])
  have hend := hpre (.slot epochEndDateSlot) (by simp [OwnAlias]) (by simp [WfKey]) (by simp [AccW]; decide) (by simp [SkimW])
  have hI : stratInit211 (epochPrelude s strat tok) strat = stratInit211 s strat := by
    unfold stratInit211; rw [h231, h211]
  rw [cdo_requestWithdraw_sw href hw hkey h, requestWithdrawState_eq_ops,
    withdrawOps_frame _ _ _ _ _ (by
      have hth : (reqHopState (epochPrelude s strat tok) strat
          (reqUnderlyings (epochPrelude s strat tok) tr amount) tr).thisAddress = s.thisAddress := by
        rw [reqHopState_thisAddress]; exact hkU.this_eq
      rw [hth]; exact hk _ _ hstrat) (by simp [WfKey]) (by simp [show stratPendingWithdrawsSlot = 211 by decide]),
    reqHopState_pending, hI, h225, hend]

end ParetoCreditVault.Audit.Verity.Source.Steps
