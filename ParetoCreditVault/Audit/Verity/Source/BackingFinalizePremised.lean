import ParetoCreditVault.Audit.Verity.Source.BackingPending
import ParetoCreditVault.Audit.Verity.Source.Steps.Claims

/-!
# B7 (`finalizeDefault` preserves `BackingInv`), premised variant (b)

`Pending.BackingFinalizeUnpremised` is false (see `BackingShardFinalize.backingFinalize_false`).
`backingFinalize_prePremised` proves it under `PreAccountingPremise`, whose premises
are stated on the CDO world `m` just before forced accounting (after the skim, the
recovery hop and its exit):

* `cash_zero`: CDO underlying cash is `0` (so `_updateAccounting` books zero gain);
* `bal_lt`: CDO strategy-token balance `< 2^255` (the signed gain arithmetic is exact);
* `aa_live`: `0 < supplyAA` (`supplyZero` for AA is non-vacuous);
* `bb_empty`: `supplyBB = 0 → bb = 0` (recovered BB NAV vanishes with BB supply).

It does not import the `InvariantEpochKeyring` chain; the lemmas it needs from
`BackingFinalize.lean` are re-proved locally.

## Towards the unpremised variant (a): comment only, nothing here is proved
Plausibly derivable from `BackingInv s` + `DeploymentWiring s` by frame lemmas:
* `aa_live` / `bb_empty`: tranche supplies (`.contractSlot tr 2`) are framed through
  `Jrnl`, `skimState` (an underlying hop: touches only token scopes), the recovery
  hop (`RecoveryFinalPost`, strategy scope) and `exitHop`; `bb_empty` additionally
  needs `finalBBNAV = 0` from saved BB NAV `0` (`bbNAV_of_savedBB_zero` in
  `BackingFinalize.lean`), which `BackingInv.supplyZero` supplies. But `aa_live`
  is a genuine extra premise: with `supplyAA = 0` the counterexample applies.
* `cash_zero`: `skimState` sends the whole CDO underlying balance to the fee
  receiver; it remains to show the recovery transfer (`RecoveryFinalPost`) does
  not credit the CDO's underlying balance, i.e. a recovery-transfer analysis.
* `bal_lt`: likely *not* derivable; nothing in `BackingInv` bounds balances
  below `2^255`. This needs a deployment/supply bound premise.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingFinalizePremised
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open BackingDefs Cdo Invariant Steps ClaimCore

theorem netGain_zero (s : ContractState) (n : Uint256) :
    accountingNetGain s n n 0 = Core.Int256.ofUint256 0 := by
  unfold accountingNetGain
  simp [Core.Int256.add, Core.Int256.sub, Core.Int256.ofUint256]

theorem toInt_zero : ((Core.Int256.ofUint256 0 : Core.Int256) : Int) = 0 := by
  unfold Core.Int256.toInt
  simp [Core.Int256.ofUint256, Core.Int256.signBit]

theorem bbLoss_zero (b : Uint256) (hb : b.val < 2 ^ 255) :
    (if Core.Int256.ofUint256 0 > Core.Int256.sub (toInt256 0) (toInt256 b) then Core.Int256.ofUint256 0
      else Core.Int256.sub (toInt256 0) (toInt256 b)) = Core.Int256.ofUint256 0 := by
  by_cases hz : b.val = 0
  · have : b = 0 := Core.Uint256.ext (by simpa using hz)
    subst this
    simp [Core.Int256.sub]
  · rw [if_pos]
    have hm : Core.Uint256.modulus = 2 ^ 256 := rfl
    have hv : (Core.Uint256.sub 0 b).val = 2 ^ 256 - b.val := by
      have h := Core.Uint256.sub_val_of_gt (a := 0) (b := b) (by simp; omega)
      rw [h, hm, Core.Uint256.val_zero, Nat.sub_zero, Nat.mod_eq_of_lt (by omega)]
    show ((Core.Int256.ofUint256 (Core.Uint256.sub 0 b) : Core.Int256) : Int) <
      ((Core.Int256.ofUint256 0 : Core.Int256) : Int)
    rw [toInt_zero]
    unfold Core.Int256.toInt
    simp only [Core.Int256.ofUint256, Core.Int256.signBit, Core.Int256.modulus, hm, hv,
      Int.ofNat_eq_natCast]
    split_ifs with h1
    · omega
    · omega

theorem int_sub_zero (x : Core.Int256) : Core.Int256.sub x (toInt256 0) = x := by
  cases x; simp [Core.Int256.sub, Core.Int256.ofUint256, toInt256]

theorem trancheGainOf_zero (s : ContractState) (tr : Address) (L T : Uint256)
    (hT : T.val ≤ L.val) (hL : L.val < 2 ^ 255) :
    trancheGainOf s tr L T 0 (Core.Int256.ofUint256 0) = Core.Int256.ofUint256 0 := by
  have hz : ∀ x : Uint256, EVM.Uint256.div (EVM.Uint256.mul 0 x) L = 0 := fun x => by
    rw [show EVM.Uint256.mul 0 x = 0 from Core.Uint256.zero_mul x]
    exact Core.Uint256.zero_div L
  have hAA : (EVM.Uint256.sub L T).val < 2 ^ 255 := by
    rw [show EVM.Uint256.sub L T = L - T from rfl, Core.Uint256.sub_eq_of_le hT]; omega
  have hBB : T.val < 2 ^ 255 := by omega
  have hng : ¬ (Core.Int256.ofUint256 0 > toInt256 0) := by
    simp only [toInt256, gt_iff_lt, Core.Int256.lt_def]; exact lt_irrefl _
  have hs0 : EVM.Uint256.sub (0 : Uint256) 0 = 0 := Core.Uint256.sub_self 0
  have fin : ∀ x : Uint256, x = 0 → Core.Int256.sub (Core.Int256.ofUint256 x) (toInt256 0) =
      Core.Int256.ofUint256 0 := fun x hx => by subst hx; exact int_sub_zero _
  have s00 : ∀ a : Uint256, EVM.Uint256.sub a 0 = a := Core.Uint256.sub_zero
  unfold trancheGainOf
  dsimp only
  rw [hz]
  by_cases hA : (tr == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true
  · simp only [hA, if_true]
    rw [bbLoss_zero _ hAA]
    by_cases hLT : (L == T) = true
    · simp only [hLT, if_true]; exact fin _ hs0
    · simp only [hLT, hng, if_false, Bool.false_eq_true]
      exact fin _ (by simp [Core.Int256.ofUint256, Core.Int256.toUint256, toInt256]; exact hs0)
  · simp only [hA, if_false, Bool.false_eq_true]
    rw [bbLoss_zero _ hBB]
    by_cases hLT : (L == T) = true
    · simp only [hLT, if_true]; exact int_sub_zero _
    · simp only [hLT, hng, if_false, Bool.false_eq_true]; exact int_sub_zero _


section seed
variable (m : ContractState) (strat tok : Address) (bb : Uint256)

/-- Strategy-token balance of the CDO in the pre-forced-accounting world. -/
abbrev preBal : Uint256 := m.storageWords (.scoped strat.toNat (.map 101 m.thisAddress))
/-- Underlying cash of the CDO in the pre-forced-accounting world. -/
abbrev preCash : Uint256 := m.storageWords (.scoped tok.toNat (.map 0 m.thisAddress))

abbrev seedQ : ContractState := (defaultAccountingSeed m strat bb).writeSlot 1211023 1

theorem seedQ_slot (n : Nat) (v : Uint256)
    (h : (seedQ m strat bb).readSlot n = v) : (seedQ m strat bb).readSlot n = v := h

theorem seedQ_222 : (seedQ m strat bb).readSlot 222 = preBal m strat - bb := by
  simp [defaultAccountingSeed, ContractState.readSlot, ContractState.storage, ContractState.writeSlot]
theorem seedQ_223 : (seedQ m strat bb).readSlot 223 = bb := by
  simp [defaultAccountingSeed, ContractState.readSlot, ContractState.storage, ContractState.writeSlot]

theorem seedQ_delta : accruedManagementFeeDelta (seedQ m strat bb) strat = 0 := by
  unfold accruedManagementFeeDelta managementFeeValue
  split_ifs
  · rfl
  · have h0 : (seedQ m strat bb).readSlot managementFeeSlot = 0 := by
      simp [defaultAccountingSeed, managementFeeSlot, IdleCDOCreditVault.managementFee,
        ContractState.readSlot, ContractState.storage, ContractState.writeSlot]
    rw [h0]
    show Core.Uint256.div (Core.Uint256.mul (Core.Uint256.mul _ 0) _) _ = 0
    rw [show Core.Uint256.mul (managedValue (seedQ m strat bb) strat) 0 = 0 from
      Core.Uint256.mul_zero _]
    rw [show Core.Uint256.mul 0 _ = 0 from Core.Uint256.zero_mul _]
    exact Core.Uint256.zero_div _

theorem seedQ_pendingMgmt : accruedPendingManagementFees (seedQ m strat bb) strat = 0 := by
  unfold accruedPendingManagementFees
  rw [seedQ_delta]
  simp [defaultAccountingSeed, pendingManagementFeesSlot, IdleCDOCreditVault.pendingManagementFees,
    ContractState.readSlot, ContractState.storage, ContractState.writeSlot]
  rfl

theorem seedQ_mgmt : accruedManagementFees (seedQ m strat bb) strat = 0 := by
  unfold accruedManagementFees
  rw [seedQ_delta]
  simp [defaultAccountingSeed, unclaimedFeesSlot, IdleCDOCreditVault.unclaimedFees,
    ContractState.readSlot, ContractState.storage, ContractState.writeSlot]
  rfl

theorem seedQ_lastNAV :
    uaLastNAV (seedQ m strat bb) = preBal m strat := by
  unfold uaLastNAV
  have h2 := seedQ_222 m strat bb
  have h3 := seedQ_223 m strat bb
  simp only [lastNAVAASlot, lastNAVBBSlot, IdleCDOCreditVault.lastNAVAA, IdleCDOCreditVault.lastNAVBB]
  rw [h2, h3]
  exact Core.Uint256.sub_add_cancel_left _ _

theorem seedQ_nav (hcash : preCash m tok = 0) :
    uaNav (seedQ m strat bb) strat tok = preBal m strat := by
  unfold uaNav contractValue
  have hu : (managementAccruedState (seedQ m strat bb) strat).readSlot
      IdleCDOCreditVault.unclaimedFees.slot = 0 := by
    have := seedQ_mgmt m strat bb
    unfold managementAccruedState
    rw [ContractState.readSlot_writeSlot_other _ (by decide),
      ContractState.readSlot_writeSlot_same]
    exact this
  rw [hu]
  simp only [preCash] at hcash
  simp only [managementAccruedState, defaultAccountingSeed, ContractState.writeSlot]
  simp [hcash]
  show Core.Uint256.sub (Core.Uint256.add _ 0) 0 = _
  rw [show Core.Uint256.add (preBal m strat) 0 = preBal m strat from Core.Uint256.add_zero _]
  exact Core.Uint256.sub_zero _

/-- At the forced-accounting seed with zero underlying cash and a strategy balance
below `2^255`, `_updateAccounting` books zero gain on both tranches. -/
theorem seedQ_gain_zero (hcash : preCash m tok = 0) (hb : bb.val ≤ (preBal m strat).val)
    (hlt : (preBal m strat).val < 2 ^ 255) :
    uaNewNavAA (seedQ m strat bb) strat tok = preBal m strat - bb ∧
    uaNewNavBB (seedQ m strat bb) strat tok = bb := by
  have hN := seedQ_nav m strat tok bb hcash
  have hL := seedQ_lastNAV m strat bb
  have hM := seedQ_pendingMgmt m strat bb
  have h2 := seedQ_222 m strat bb
  have h3 := seedQ_223 m strat bb
  have hAA : (preBal m strat - bb).val ≤ (preBal m strat).val := by
    rw [Core.Uint256.sub_eq_of_le hb]; omega
  have key : ∀ (tr : Address) (T : Uint256), T.val ≤ (preBal m strat).val →
      (virtualPriceValue (uaFeeState (seedQ m strat bb) strat tok) tr (preBal m strat)
        (preBal m strat) T 0).2 = Core.Int256.ofUint256 0 := by
    intro tr T hT
    unfold virtualPriceValue
    split_ifs
    · rfl
    · rfl
    · rfl
    · show accountingTrancheGain _ _ _ _ _ _ = _
      unfold accountingTrancheGain
      rw [netGain_zero]
      exact trancheGainOf_zero _ _ _ _ hT hlt
  constructor
  · unfold uaNewNavAA uaAA
    simp only [lastNAVAASlot, IdleCDOCreditVault.lastNAVAA] at h2 ⊢
    rw [hN, hL, hM, h2, key _ _ hAA]
    exact Core.Uint256.add_zero _
  · unfold uaNewNavBB uaBB
    simp only [lastNAVBBSlot, IdleCDOCreditVault.lastNAVBB] at h3 ⊢
    rw [hN, hL, hM, h3, key _ _ hb]
    exact Core.Uint256.add_zero _

end seed


/-! Frames of the post-recovery tail (seed, forced accounting, epoch tail, APR hop). -/

theorem seed_contractSlot (s : ContractState) (strat : Address) (bb : Uint256) (c n : Nat) :
    (defaultAccountingSeed s strat bb).storageWords (.contractSlot c n) =
      s.storageWords (.contractSlot c n) := by
  simp [defaultAccountingSeed, ContractState.writeSlot, ContractState.withStorageWords]

theorem forced_contractSlot (s : ContractState) (strat tok : Address) (c n : Nat) :
    (forcedAccountingState s strat tok).storageWords (.contractSlot c n) =
      s.storageWords (.contractSlot c n) := by
  unfold forcedAccountingState updateAccountingState uaPostSplit uaFullSplitState uaNavState uaFeeState managementAccruedState sdEpoch
  dsimp only
  split_ifs <;> simp [ContractState.writeSlot, ContractState.withStorageWords]

theorem tail_contractSlot (s : ContractState) (c n : Nat) :
    (defaultEpochTail s).storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
  simp [defaultEpochTail, ContractState.writeSlot, ContractState.withStorageWords]

theorem apr_contractSlot (s : ContractState) (strat : Address) (c n : Nat)
    (hcs : c ≠ strat.toNat) (hct : c ≠ s.thisAddress.toNat) :
    (defaultAprState s strat).storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
  simp [defaultAprState, hopEffect, ContractState.exitHop, ContractState.enterHop,
    ContractState.switchSlotWorld, ContractState.withStorageWords, ContractState.writeSlot, hcs, hct]

theorem apr_scoped (s : ContractState) (strat : Address) (k : StorageKey) (hk : k.isPlainNonSlot = true)
    (hne : s.thisAddress ≠ strat) :
    (defaultAprState s strat).storageWords (.scoped strat.toNat k) = s.storageWords (.scoped strat.toNat k) := by
  simp [defaultAprState, hopEffect, ContractState.exitHop, ContractState.enterHop,
    ContractState.switchSlotWorld, ContractState.withStorageWords, ContractState.writeSlot, hk,
    Ne.symm (natne hne)]
  rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;>
    simp_all [StorageKey.isPlainNonSlot]

theorem forced_pending (s : ContractState) (strat tok : Address) :
    (forcedAccountingState s strat tok).readSlot 243 = 0 := by
  unfold forcedAccountingState updateAccountingState uaPostSplit uaFullSplitState uaNavState sdEpoch
  dsimp only
  split_ifs <;>
    simp [pendingManagementFeesSlot, IdleCDOCreditVault.pendingManagementFees,
      trancheAPRSplitRatioSlot, IdleCDOCreditVault.trancheAPRSplitRatio,
      skipDefaultCheckSlot, pausedSlot, allowBBWithdrawRequestSlot, lastNAVAASlot, lastNAVBBSlot,
      priceAASlot, priceBBSlot, IdleCDOCreditVault.skipDefaultCheck,
      IdleCDOCreditVault.lastNAVAA, IdleCDOCreditVault.lastNAVBB, IdleCDOCreditVault.priceAA,
      IdleCDOCreditVault.priceBB, IdleCDOEpochVariant.allowBBWithdrawRequest,
      ContractState.readSlot, ContractState.storage, ContractState.writeSlot, ContractState.withStorageWords]

theorem tail_pending (s : ContractState) : (defaultEpochTail s).readSlot 243 = s.readSlot 243 := by
  simp [defaultEpochTail, ContractState.readSlot, ContractState.storage, ContractState.writeSlot]


/-- Premises on the CDO world `m` just before forced accounting (after the skim
and the strategy recovery hop) and on the recovered BB NAV `bb`. -/
structure PreAccountingPremise (s m : ContractState) (bb : Uint256) : Prop where
  cash_zero : preCash m (tokenOf s) = 0
  bal_lt : (preBal m (strategyOf s)).val < 2 ^ 255
  aa_live : 0 < (m.storageWords (.contractSlot (aaOf s).toNat 2)).val
  bb_empty : (m.storageWords (.contractSlot (bbOf s).toNat 2)).val = 0 → bb = 0

theorem backingFinalize_prePremised {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {source : Address} {s t : ContractState}
    (hw : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hb : BackingInv s)
    (hpre : ∀ a d z : ContractState, ∀ bb : Uint256,
      Jrnl s a → Jrnl (skimState a (tokenOf s)) d →
      RecoveryFinalPost (d.enterHop d.thisAddress (strategyOf s)) z source amount bb →
      PreAccountingPremise s (d.exitHop z d.thisAddress (strategyOf s)) bb)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    BackingInv t := by
  have hI := deployment_cdoFrm hw (fun _ => True)
  have hf := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hw FinalizeCdoKeep) h).1
  have huf := finalizeDefault_unclaimedFees hI h
  obtain ⟨a,d,z,bb,ja,jd,hr,hBound,hfinal⟩ := finalizeDefault_success href hI hw.cdo h
  have P := hpre a d z bb ja jd hr
  generalize hstrat : strategyOf s = strat at *
  generalize htok : tokenOf s = tok at *
  have hneS : s.thisAddress ≠ strat := hstrat ▸ hw.cdo.ne_strat
  have hstS : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat := hstrat ▸ hw.cdo.stratTok_eq
  have haS : aaOf s ≠ strat := hstrat ▸ hw.tranche_fresh.2.1
  have hbS : bbOf s ≠ strat := hstrat ▸ hw.tranche_fresh.2.2.2
  have ha : a.thisAddress = s.thisAddress := by
    have := congrArg ContractState.thisAddress ja; exact this
  have hd : d.thisAddress = s.thisAddress := by
    have := congrArg ContractState.thisAddress jd
    exact this.trans ((skimState_this a tok).trans ha)
  generalize hmdef : d.exitHop z d.thisAddress strat = m at *
  have hm : m.thisAddress = s.thisAddress := by rw [← hmdef]; exact hd
  have hcash : preCash m tok = 0 := htok ▸ P.cash_zero
  have hlt : (preBal m strat).val < 2 ^ 255 := hstrat ▸ P.bal_lt
  generalize hSeed : defaultAccountingSeed m strat bb = seed at hfinal
  generalize hF : forcedAccountingState seed strat tok = f at hfinal
  generalize hTail : defaultEpochTail f = tail at hfinal
  have hSeedThis : seed.thisAddress = s.thisAddress := by rw [← hSeed]; exact hm
  have hfThis : f.thisAddress = s.thisAddress := by
    rw [← hF, forcedAccountingState_this]; exact hSeedThis
  have hTailThis : tail.thisAddress = s.thisAddress := by rw [← hTail]; exact hfThis
  have hne : tail.thisAddress ≠ strat := by rw [hTailThis]; exact hneS
  have hsw := hfinal.sw
  have htThis : t.thisAddress = s.thisAddress := hf.this_eq
  -- saved NAVs
  have hread : ∀ n, (n = 222 ∨ n = 223 ∨ n = 220 ∨ n = 221) → t.readSlot n = f.readSlot n := by
    intro n hk
    have e1 : t.readSlot n = (defaultAprState tail strat).readSlot n := by
      simp only [ContractState.readSlot, ContractState.storage, hsw]
    rw [e1, defaultAprState_readSlot hne, ← hTail, defaultEpochTail_accounting f n hk]
  have hv := forcedAccountingState_readNAV seed strat tok
  dsimp only at hv
  rw [hF] at hv
  have hq : seed.writeSlot 1211023 1 = seedQ m strat bb := by rw [← hSeed]
  rw [hq] at hv
  obtain ⟨g1, g2⟩ := seedQ_gain_zero m strat tok bb hcash hBound hlt
  have hAA : t.readSlot 222 = preBal m strat - bb := (hread 222 (Or.inl rfl)).trans (hv.1.trans g1)
  have hBB : t.readSlot 223 = bb := (hread 223 (Or.inr (Or.inl rfl))).trans (hv.2.1.trans g2)
  -- pending fees
  have hpend : t.readSlot 243 = 0 := by
    have e1 : t.readSlot 243 = (defaultAprState tail strat).readSlot 243 := by
      simp only [ContractState.readSlot, ContractState.storage, hsw]
    rw [e1, defaultAprState_readSlot hne, ← hTail, tail_pending, ← hF, forced_pending]
  -- strategy-token balance
  have hst : t.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat := by
    rw [hf.addr_eq]; exact hstS
  have hbal : t.storageWords (.scoped strat.toNat (.map 101 t.thisAddress)) = preBal m strat := by
    rw [hsw, apr_scoped _ _ _ (by simp [StorageKey.isPlainNonSlot]) hne, ← hTail,
      defaultEpochTail_scoped, ← hF, forcedAccountingState_scoped, ← hSeed,
      defaultAccountingSeed_scoped, htThis, ← hm]
  -- tranche supplies
  have hsup : ∀ tr : Address, tr ≠ s.thisAddress → tr ≠ strat →
      t.storageWords (.contractSlot tr.toNat 2) = m.storageWords (.contractSlot tr.toNat 2) := by
    intro tr h1 h2
    rw [hsw, apr_contractSlot _ _ _ _ (natne h2) (by rw [hTailThis]; exact natne h1), ← hTail,
      tail_contractSlot, ← hF, forced_contractSlot, ← hSeed, seed_contractSlot]
  have hsupAA : Price1Proof.supplyOf t (t.readAddrSlot IdleCDOCreditVault.AATranche.slot) =
      m.storageWords (.contractSlot (aaOf s).toNat 2) := by
    have hta : t.readAddrSlot IdleCDOCreditVault.AATranche.slot = aaOf s := hf.addr_eq _
    rw [hta]; unfold Price1Proof.supplyOf
    rw [if_neg (by rw [htThis]; exact hw.cdo.ne_aa)]
    exact hsup _ (Ne.symm hw.cdo.ne_aa) haS
  have hsupBB : Price1Proof.supplyOf t (t.readAddrSlot IdleCDOCreditVault.BBTranche.slot) =
      m.storageWords (.contractSlot (bbOf s).toNat 2) := by
    have hta : t.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bbOf s := hf.addr_eq _
    rw [hta]; unfold Price1Proof.supplyOf
    rw [if_neg (by rw [htThis]; exact hw.cdo.ne_bb)]
    exact hsup _ (Ne.symm hw.cdo.ne_bb) hbS
  have hsub : (preBal m strat - bb).val = (preBal m strat).val - bb.val :=
    Core.Uint256.sub_eq_of_le hBound
  have hu0 : unclaimedFeesOf t = 0 := by
    change (t.readSlot IdleCDOEpochVariant.unclaimedFees.slot).val = 0
    rw [huf]; rfl
  have hp0 : pendingMgmtFeesOf t = 0 := by
    change (t.readSlot 243).val = 0
    rw [hpend]; rfl
  have hnA : navAAOf t = (preBal m strat).val - bb.val := by
    change (t.readSlot 222).val = _; rw [hAA, hsub]
  have hnB : navBBOf t = bb.val := by
    change (t.readSlot 223).val = _; rw [hBB]
  have hsb : stratBalOf t = (preBal m strat).val := by
    unfold stratBalOf; rw [hst, hbal]
  have hle : bb.val ≤ (preBal m strat).val := hBound
  refine ⟨by omega, by omega, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro hz
    rw [hsupAA] at hz
    exact absurd hz (Nat.pos_iff_ne_zero.mp P.aa_live)
  · intro hz
    rw [hsupBB] at hz
    rw [hnB, P.bb_empty hz]; rfl
  · rw [hf.addr_eq, hf.this_eq]; exact hb.feeReceiver_ne
  · rw [hf.addr_eq, hf.this_eq]; exact hb.owner_ne

end ParetoCreditVault.Audit.Verity.Source.BackingFinalizePremised
