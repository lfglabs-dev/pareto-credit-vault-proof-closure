import ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting
import ParetoCreditVault.Audit.Verity.Source.BackingShardRequest
import ParetoCreditVault.Audit.Verity.Source.Interest1Stop

/-!
Gen-2 Backing, B4 (`Pending.BackingWriteOff`). WIP.

On base 20f325cc `CdoWired` carries `aa_ne_bb`, so `Pending.BackingWriteOff` needs no
separate tranche-distinctness premise. The accounting step is still an open interface
(`BackingShardAccounting.UpdateAccountingBacking`), used as the hypothesis `hacc`.

Proof plan (open): skim keeps `BackingInv` and zeroes the cash word; `hacc` gives
`BackingInv U`; `_withdrawOps` lowers the tranche NAV by `und` (checked subtraction, so
`und ≤ nav ≤ stratBal`); the strategy burn lowers `stratBal` by the same `und` without
wrap; fees and address slots are framed. `StratBalLeSupply` is not needed: the burn is
a subtraction bounded by the saved NAV.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Invariant
open BackingDefs BackingShardAccounting

/-- Arithmetic core of B4: the NAV and the strategy balance drop by the same `und`. -/
theorem writeOff_backing_arith (navT navO feeGap bal und : Nat)
    (hle : und ≤ navT) (h : navT + navO + feeGap ≤ bal) :
    (navT - und) + navO + feeGap ≤ bal - und := by
  omega

/-- The same, with the tranche order swapped. -/
theorem writeOff_backing_arith' (navO navT feeGap bal und : Nat)
    (hle : und ≤ navT) (h : navO + navT + feeGap ≤ bal) :
    navO + (navT - und) + feeGap ≤ bal - und := by
  omega

/-- No wrap in the strategy burn: `und ≤ stratBal`. -/
theorem writeOff_burn_le (navT navO feeGap bal und : Nat)
    (hle : und ≤ navT) (h : navT + navO + feeGap ≤ bal) : und ≤ bal := by
  omega

/-- Supply-zero core: burning the whole supply converts to the whole saved NAV. -/
theorem writeOff_full_burn (supply nav : Nat) (hs : 0 < supply) :
    supply * nav / supply = nav :=
  Nat.mul_div_cancel_left nav hs

/-- `BackingInv` transfers along any step that keeps addresses, the four accounting
slots, both tranche supplies and the strategy-token balance word. -/
theorem backingInv_of_frame {s u : ContractState} (hb : BackingInv s) (hk : AddrKeep s u)
    (h222 : u.readSlot 222 = s.readSlot 222) (h223 : u.readSlot 223 = s.readSlot 223)
    (h225 : u.readSlot 225 = s.readSlot 225) (h243 : u.readSlot 243 = s.readSlot 243)
    (hsa : Price1Proof.supplyOf u (s.readAddrSlot 214) = Price1Proof.supplyOf s (s.readAddrSlot 214))
    (hsb : Price1Proof.supplyOf u (s.readAddrSlot 215) = Price1Proof.supplyOf s (s.readAddrSlot 215))
    (hst : u.storageWords (.scoped (s.readAddrSlot 213).toNat (.map 101 s.thisAddress)) =
      s.storageWords (.scoped (s.readAddrSlot 213).toNat (.map 101 s.thisAddress))) :
    BackingInv u := by
  have hadr (n : Nat) : u.readAddrSlot n = s.readAddrSlot n :=
    congrArg wordToAddress (hk.keys (.addr n) trivial)
  have h0 := hb.supplyZero
  unfold SupplyZeroImpliesNavZero at h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hb.fees_le
    simp only [pendingMgmtFeesOf, unclaimedFeesOf, Price1.pendingManagementFeesOf,
      Price1.unclaimedFeesOf] at this ⊢
    show (u.readSlot 243).val ≤ (u.readSlot 225).val
    rw [h243, h225]; exact this
  · have := hb.backing
    simp only [navAAOf, navBBOf, stratBalOf, pendingMgmtFeesOf, unclaimedFeesOf,
      Price1.pendingManagementFeesOf, Price1.unclaimedFeesOf] at this ⊢
    show (u.readSlot 222).val + (u.readSlot 223).val + ((u.readSlot 225).val - (u.readSlot 243).val) ≤
      (u.storageWords (.scoped (u.readAddrSlot 213).toNat (.map 101 u.thisAddress))).val
    rw [h222, h223, h225, h243, hadr, hk.this_eq, hst]
    exact this
  · unfold SupplyZeroImpliesNavZero
    show ((Price1Proof.supplyOf u (u.readAddrSlot 214)).val = 0 → (u.readSlot 222).val = 0) ∧
      ((Price1Proof.supplyOf u (u.readAddrSlot 215)).val = 0 → (u.readSlot 223).val = 0)
    rw [hadr, hadr, hsa, hsb, h222, h223]
    exact h0
  · show u.readAddrSlot 228 ≠ u.thisAddress
    rw [hadr, hk.this_eq]; exact hb.feeReceiver_ne
  · show u.readAddrSlot 101 ≠ u.thisAddress
    rw [hadr, hk.this_eq]; exact hb.owner_ne

theorem backingInv_withJ {s : ContractState} e c r (hb : BackingInv s) : BackingInv (withJ s e c r) :=
  backingInv_of_frame hb (keep_withJ s e c r) rfl rfl rfl rfl rfl rfl rfl

/-- The donated-asset skim keeps `BackingInv`. -/
theorem backingInv_skimState {s : ContractState} {strat tok aa bb : Address}
    (hw : CdoWired strat tok aa bb s) (hb : BackingInv s) : BackingInv (skimState s tok) := by
  have htok : s.readAddrSlot tokenAddrSlot = tok := hw.tok_eq
  have hk : AddrKeep s (skimState s tok) := by
    have := keep_underlyingsTo s (s.readAddrSlot feeReceiverSlot)
      (s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress))) (by rw [htok]; exact natne hw.ne_tok)
    exact this
  have hp (n : Nat) : (skimState s tok).readSlot n = s.readSlot n := by
    unfold skimState
    exact underlyingsTo_frame s _ _ (.slot n) (by simp [OwnAlias]) (by simp [WfKey]) (by simp)
  have hs (tr : Address) : Price1Proof.supplyOf (skimState s tok) tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hk.this_eq]
    by_cases hne : s.thisAddress = tr
    · rw [if_pos hne, if_pos hne]; exact hp _
    · rw [if_neg hne, if_neg hne]
      unfold skimState
      exact underlyingsTo_frame s _ _ (.contractSlot tr.toNat _)
        (by simp [OwnAlias, natne (Ne.symm hne)]) (by simp [WfKey]) (by simp)
  have h213 : s.readAddrSlot 213 = strat := hw.stratTok_eq
  refine backingInv_of_frame hb hk (hp _) (hp _) (hp _) (hp _) (hs _) (hs _) ?_
  unfold skimState
  refine underlyingsTo_frame s _ _ _ (by simp [OwnAlias, h213, natne hw.ne_strat.symm])
    (by simp [WfKey, StorageKey.isPlainNonSlot]) ?_
  rw [htok, h213]
  simp [natne hw.strat_ne_tok]

theorem backingInv_of_jrnl {X t : ContractState} (hb : BackingInv X) (hj : Jrnl X t) : BackingInv t := by
  obtain ⟨e, c, r, rfl⟩ := hj.exists'
  exact backingInv_withJ e c r hb

/-- Generated conversion: checked product, so a plain floor (copy of
`Invariant.request_trancheToUnderlyings_checked_floor`, kept light on imports). -/
theorem writeOff_conv_floor {s t : ContractState} {amount v : Uint256} {tr : Address}
    (h : IdleCDOEpochVariant._trancheToUnderlyings amount tr s = .success v t) :
    v.val = amount.val * (lastSavedNAVValue s tr).val / (supplyAt s tr).val := by
  unfold IdleCDOEpochVariant._trancheToUnderlyings at h
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    have haz : amount.val = 0 := by
      have ha : amount = 0 := by simpa using hz
      rw [ha]
      rfl
    simp [haz]
  · rw [if_neg hz] at h
    simp only [pure_bind_c] at h
    peel nav s1 hnav
    obtain ⟨hnavv, rfl⟩ := lastSavedNAV_value hnav
    peel sup s2 hsup
    obtain ⟨hsupv, c1, r1, rfl⟩ := trancheSupply_inv hsup
    peel pr s3 hpr
    obtain ⟨hm, rfl⟩ := mulU_success.mp hpr
    peel q s4 hq
    obtain ⟨hd, rfl⟩ := divU_success.mp hq
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    rw [(safeDivU_some hd).2, (safeMulU_some hm).1, hnavv, hsupv]

theorem jrnl_lastSaved_supplyAt {X t : ContractState} (hj : Jrnl X t) (tr : Address) :
    lastSavedNAVValue t tr = lastSavedNAVValue X tr ∧ supplyAt t tr = supplyAt X tr := by
  obtain ⟨e, c, r, rfl⟩ := hj.exists'
  exact ⟨rfl, rfl⟩

/-- `_withdrawOps` succeeds only if the checked NAV subtraction does: `und ≤ nav`. -/
theorem withdrawOps_und_le {ctx : Contracts.ExecutableCallContext}
    {tr : Address} {amount und : Uint256} {s t : ContractState} {x : Unit}
    (hne : s.thisAddress ≠ tr)
    (h : IdleCDOEpochVariant._withdrawOps ctx amount und tr s = .success x t) :
    und.val ≤ (lastSavedNAVValue s tr).val := by
  unfold IdleCDOEpochVariant._withdrawOps at h
  peel snd s0 hsnd
  obtain ⟨rfl, hs0⟩ := msgSender_inv hsnd
  obtain rfl := hs0.symm
  peel _y s1 hm
  unfold IdleCDOEpochVariant._trancheBurn at hm
  have hJ := hopCall_effect hne (fun u t w hb => (tranche_burn_success hb)) hm
  obtain ⟨e1, c1, r1, rfl⟩ := hJ.exists'
  clear hm hJ
  peel aa s2 haa
  obtain ⟨haa', hs2⟩ := getStorageAddr_inv haa
  obtain rfl := hs2.symm
  have hOW := erc20Burn_ownWorld (s.enterHop s.thisAddress tr) s.sender amount
  have hne' : s.thisAddress.toNat ≠ tr.toNat := natne hne
  have hra := hopEffect_readAddrSlot (f := fun w => erc20Burn w s.sender amount) hne' hOW
    IdleCDOEpochVariant.AATranche.slot
  have hrs22 := hopEffect_readSlot (f := fun w => erc20Burn w s.sender amount) hne' hOW
    IdleCDOEpochVariant.lastNAVAA.slot
  have hrs23 := hopEffect_readSlot (f := fun w => erc20Burn w s.sender amount) hne' hOW
    IdleCDOEpochVariant.lastNAVBB.slot
  simp only [withJ_readAddrSlot] at haa'
  rw [hra] at haa'
  subst haa'
  unfold lastSavedNAVValue
  by_cases hA : (tr == s.readAddrSlot IdleCDOEpochVariant.AATranche.slot) = true
  · have hA' : (tr == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true := hA
    rw [if_pos hA] at h
    rw [if_pos hA']
    gget nv hnv
    rw [bindM_success] at h
    obtain ⟨nx, _, hs, h⟩ := h
    obtain ⟨ha, -⟩ := subU_success.mp hs
    have hle := (safeSubU_some ha).1
    rw [hnv, withJ_readSlot, hrs22] at hle
    exact hle
  · have hA' : ¬ (tr == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true := hA
    rw [if_neg hA] at h
    rw [if_neg hA']
    gget nv hnv
    rw [bindM_success] at h
    obtain ⟨nx, _, hs, h⟩ := h
    obtain ⟨ha, -⟩ := subU_success.mp hs
    have hle := (safeSubU_some ha).1
    rw [hnv, withJ_readSlot, hrs23] at hle
    exact hle

theorem withdrawOps_this (u : ContractState) (tr : Address) (amount und : Uint256) :
    (withdrawOpsState u tr amount und).thisAddress = u.thisAddress := by
  unfold withdrawOpsState burnSharesState updateSplitState
  dsimp only
  split <;> split <;> rfl

theorem withdrawOps_addr (u : ContractState) (tr : Address) (amount und : Uint256) (n : Nat) :
    (withdrawOpsState u tr amount und).readAddrSlot n = u.readAddrSlot n :=
  congrArg wordToAddress (withdrawOps_frame u tr amount und (.addr n) (by simp [OwnAlias]) trivial (by simp))

theorem withdrawOps_fee (u : ContractState) (tr : Address) (amount und : Uint256) (n : Nat)
    (hn : n = 225 ∨ n = 243) :
    (withdrawOpsState u tr amount und).readSlot n = u.readSlot n := by
  rw [readSlot_eq_sw, readSlot_eq_sw]
  refine withdrawOps_frame u tr amount und (.slot n) (by simp [OwnAlias]) trivial ?_
  rcases hn with rfl | rfl <;>
    simp [lastNAVAASlot, lastNAVBBSlot, trancheAPRSplitRatioSlot, IdleCDOCreditVault.lastNAVAA,
      IdleCDOCreditVault.lastNAVBB, IdleCDOCreditVault.trancheAPRSplitRatio]

theorem burn_readSlot (W : ContractState) (strat : Address) (und : Uint256)
    (hne : W.thisAddress ≠ strat) (n : Nat) :
    (stopLossBurnState W strat und).readSlot n = W.readSlot n := by
  unfold stopLossBurnState
  apply hopEffect_readSlot (natne hne)
  exact ClaimCore.ownWorld_trans (ownWorld_mapState _ _ _ _) (ownWorld_writeSlot _ _ _)

theorem burn_contractSlot (W : ContractState) (strat x : Address) (und : Uint256)
    (hxW : W.thisAddress ≠ x) (hxs : x ≠ strat) (n : Nat) :
    (stopLossBurnState W strat und).storageWords (.contractSlot x.toNat n) =
      W.storageWords (.contractSlot x.toNat n) := by
  unfold stopLossBurnState
  refine hopEffect_sw _ (by simp only [OwnAlias]; exact natne hxW.symm) trivial ?_
  simp [toInner, natne hxs, strategyBurn, ContractState.storageWords_writeSlot,
    ContractState.storageWords_writeMap]

theorem burn_stratBal (W : ContractState) (strat : Address) (und : Uint256)
    (hne : W.thisAddress ≠ strat) :
    (stopLossBurnState W strat und).storageWords (.scoped strat.toNat (.map 101 W.thisAddress)) =
      EVM.Uint256.sub (W.storageWords (.scoped strat.toNat (.map 101 W.thisAddress))) und := by
  have he : (W.enterHop W.thisAddress strat).readMap 101 W.thisAddress =
      W.storageWords (.scoped strat.toNat (.map 101 W.thisAddress)) := by
    have h0 := enter_sw W W.thisAddress strat (.scoped strat.toNat (.map 101 W.thisAddress))
      (by simp only [OwnAlias]; exact natne hne.symm) (by intro _; rfl)
    simp only [toInner, if_true, ite_true] at h0
    exact h0
  unfold stopLossBurnState
  rw [hopEffect_sw_val _ _ _ _ (by intro _; rfl)]
  simp only [toInner, if_pos rfl]
  rw [← he]
  unfold strategyBurn
  simp [ContractState.storageWords_writeSlot, ContractState.storageWords_writeMap, ContractState.readMap,
    ContractState.storageMap, ContractState.enterHop]

theorem sub_val_zero {a b : Uint256} (h : (EVM.Uint256.sub a b).val = 0) : a.val = b.val := by
  have ha := a.isLt
  have hb := b.isLt
  have hm : Verity.Core.Uint256.modulus = Verity.Core.UINT256_MODULUS := rfl
  change (Verity.Core.Uint256.sub a b).val = 0 at h
  unfold Verity.Core.Uint256.sub at h
  split at h
  · rw [Verity.Core.Uint256.val_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Verity.Core.Uint256.val_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem backingInv_writeSlot_289 {z : ContractState} (v : Uint256) (hb : BackingInv z) :
    BackingInv (z.writeSlot 289 v) := by
  have hsup (x : Address) : Price1Proof.supplyOf (z.writeSlot 289 v) x = Price1Proof.supplyOf z x := by
    unfold Price1Proof.supplyOf
    rw [show (z.writeSlot 289 v).thisAddress = z.thisAddress from rfl]
    split
    · exact ContractState.readSlot_writeSlot_other _ (by decide) _
    · simp [ContractState.storageWords_writeSlot]
  exact backingInv_of_frame hb (AddrKeep.writeSlot _ _ _)
    (ContractState.readSlot_writeSlot_other _ (by decide) _)
    (ContractState.readSlot_writeSlot_other _ (by decide) _)
    (ContractState.readSlot_writeSlot_other _ (by decide) _)
    (ContractState.readSlot_writeSlot_other _ (by decide) _)
    (hsup _) (hsup _) (by simp [ContractState.storageWords_writeSlot])

set_option maxHeartbeats 4000000 in
/-- Core of B4: `_withdrawOps` followed by the strategy burn of the same `und`. -/
theorem backingInv_writeOffCore {u : ContractState} {strat tok aa bb tr : Address}
    {amount und : Uint256}
    (hb : BackingInv u) (hw : CdoWired strat tok aa bb u)
    (haS : aa ≠ strat) (hbS : bb ≠ strat) (htr : tr = aa ∨ tr = bb)
    (hle : und.val ≤ (lastSavedNAVValue u tr).val)
    (hund : und.val = amount.val * (lastSavedNAVValue u tr).val / (supplyAt u tr).val) :
    BackingInv (stopLossBurnState (withdrawOpsState u tr amount und) strat und) := by
  have hWthis := withdrawOps_this u tr amount und
  have hneW : (withdrawOpsState u tr amount und).thisAddress ≠ strat := by
    rw [hWthis]; exact hw.ne_strat
  have hkZ := keep_stopLossBurn (s := withdrawOpsState u tr amount und) und hneW
  have hZthis : (stopLossBurnState (withdrawOpsState u tr amount und) strat und).thisAddress =
      u.thisAddress := hkZ.this_eq.trans hWthis
  have hadr (n : Nat) : (stopLossBurnState (withdrawOpsState u tr amount und) strat und).readAddrSlot n =
      u.readAddrSlot n :=
    (congrArg wordToAddress (hkZ.keys (.addr n) trivial)).trans (withdrawOps_addr u tr amount und n)
  have hslot (n : Nat) := burn_readSlot (withdrawOpsState u tr amount und) strat und hneW n
  have hneTr : u.thisAddress ≠ tr := by
    rcases htr with rfl | rfl
    · exact hw.ne_aa
    · exact hw.ne_bb
  have h225 := (hslot 225).trans (withdrawOps_fee u tr amount und 225 (.inl rfl))
  have h243 := (hslot 243).trans (withdrawOps_fee u tr amount und 243 (.inr rfl))
  have h222 := (hslot 222).trans (withdrawOps_lastNAVAA u tr amount und hneTr)
  have h223 := (hslot 223).trans (withdrawOps_lastNAVBB u tr amount und hneTr)
  have h213 : u.readAddrSlot 213 = strat := hw.stratTok_eq
  have hbal : (stopLossBurnState (withdrawOpsState u tr amount und) strat und).storageWords
      (.scoped strat.toNat (.map 101 u.thisAddress)) =
      EVM.Uint256.sub (u.storageWords (.scoped strat.toNat (.map 101 u.thisAddress))) und := by
    have := burn_stratBal (withdrawOpsState u tr amount und) strat und hneW
    rw [hWthis] at this
    rw [this, withdrawOps_frame u tr amount und _ (by simp [OwnAlias, natne hw.ne_strat.symm])
      (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp)]
  have hsup (x : Address) (hxu : u.thisAddress ≠ x) (hxs : x ≠ strat) :
      Price1Proof.supplyOf (stopLossBurnState (withdrawOpsState u tr amount und) strat und) x =
        if x = tr then EVM.Uint256.sub (Price1Proof.supplyOf u x) amount
        else Price1Proof.supplyOf u x := by
    unfold Price1Proof.supplyOf
    rw [hZthis, if_neg hxu, if_neg hxu]
    have hxW : (withdrawOpsState u tr amount und).thisAddress ≠ x := by rw [hWthis]; exact hxu
    rw [burn_contractSlot _ strat x und hxW hxs]
    by_cases hx : x = tr
    · subst hx; rw [if_pos rfl]; exact withdrawOps_supply u x amount und
    · rw [if_neg hx]
      exact withdrawOps_frame u tr amount und _ (by simp [OwnAlias, natne hxu.symm]) trivial
        (by simp [natne hx])
  have hsupAt (x : Address) (hxu : u.thisAddress ≠ x) :
      (supplyAt u x).val = (Price1Proof.supplyOf u x).val := by
    unfold supplyAt Price1Proof.supplyOf
    rw [if_neg hxu, if_neg hxu]
    rfl
  have haa : u.readAddrSlot 214 = aa := hw.aa_eq
  have hbb : u.readAddrSlot 215 = bb := hw.bb_eq
  have hsZ := hb.supplyZero
  unfold SupplyZeroImpliesNavZero at hsZ
  have hback : (u.readSlot 222).val + (u.readSlot 223).val +
      ((u.readSlot 225).val - (u.readSlot 243).val) ≤
      (u.storageWords (.scoped strat.toNat (.map 101 u.thisAddress))).val := by
    have := hb.backing
    rw [← h213]; exact this
  have hfees : (u.readSlot 243).val ≤ (u.readSlot 225).val := hb.fees_le
  have hsZA : (Price1Proof.supplyOf u aa).val = 0 → (u.readSlot 222).val = 0 := by
    rw [← haa]; exact hsZ.1
  have hsZB : (Price1Proof.supplyOf u bb).val = 0 → (u.readSlot 223).val = 0 := by
    rw [← hbb]; exact hsZ.2
  have hsupA := hsup aa hw.ne_aa haS
  have hsupB := hsup bb hw.ne_bb hbS
  have hfeeZ : (stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 243 =
      u.readSlot 243 ∧
      (stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 225 =
      u.readSlot 225 := ⟨h243, h225⟩
  have hnavs : ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 222).val +
      ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 223).val +
      (((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 225).val -
        ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 243).val) ≤
      ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).storageWords
        (.scoped strat.toNat (.map 101 u.thisAddress))).val ∧
      (((Price1Proof.supplyOf (stopLossBurnState (withdrawOpsState u tr amount und) strat und) aa).val = 0 →
        ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 222).val = 0) ∧
      ((Price1Proof.supplyOf (stopLossBurnState (withdrawOpsState u tr amount und) strat und) bb).val = 0 →
        ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 223).val = 0)) := by
    rw [h225, h243, hbal, hsupA, hsupB]
    rcases htr with rfl | rfl
    · have hA1 : (tr == u.readAddrSlot aaTrancheSlot) = true := beq_iff_eq.mpr haa.symm
      have hA2 : (tr == u.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true := beq_iff_eq.mpr haa.symm
      rw [if_pos hA1] at h222 h223
      unfold lastSavedNAVValue at hle hund
      rw [if_pos hA2] at hle hund
      rw [hsupAt tr hneTr] at hund
      have hle' : und.val ≤ (u.readSlot 222).val := hle
      have hund' : und.val = amount.val * (u.readSlot 222).val / (Price1Proof.supplyOf u tr).val := hund
      have hn22 : ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 222).val =
          (u.readSlot 222).val - und.val := by rw [h222]; exact Verity.Core.Uint256.subNoWrap hle'
      have hn23 : ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 223).val =
          (u.readSlot 223).val := by rw [h223]; rfl
      rw [hn22, hn23, if_pos rfl, if_neg hw.aa_ne_bb.symm,
        Verity.Core.Uint256.subNoWrap (show und.val ≤ _ by omega)]
      refine ⟨by omega, ?_, hsZB⟩
      intro h0
      have heq := sub_val_zero h0
      by_cases hs0 : (Price1Proof.supplyOf u tr).val = 0
      · have := hsZA hs0; omega
      · rw [heq, Nat.mul_div_cancel_left _ (by omega)] at hund'
        omega
    · have hnA1 : ¬ (tr == u.readAddrSlot aaTrancheSlot) = true := by
        rw [beq_iff_eq]; intro e; exact hw.aa_ne_bb ((e.trans haa).symm)
      have hnA2 : ¬ (tr == u.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true := hnA1
      rw [if_neg hnA1] at h222 h223
      unfold lastSavedNAVValue at hle hund
      rw [if_neg hnA2] at hle hund
      rw [hsupAt tr hneTr] at hund
      have hle' : und.val ≤ (u.readSlot 223).val := hle
      have hund' : und.val = amount.val * (u.readSlot 223).val / (Price1Proof.supplyOf u tr).val := hund
      have hn23 : ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 223).val =
          (u.readSlot 223).val - und.val := by rw [h223]; exact Verity.Core.Uint256.subNoWrap hle'
      have hn22 : ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 222).val =
          (u.readSlot 222).val := by rw [h222]; rfl
      rw [hn22, hn23, if_pos rfl, if_neg hw.aa_ne_bb,
        Verity.Core.Uint256.subNoWrap (show und.val ≤ _ by omega)]
      refine ⟨by omega, hsZA, ?_⟩
      intro h0
      have heq := sub_val_zero h0
      by_cases hs0 : (Price1Proof.supplyOf u tr).val = 0
      · have := hsZB hs0; omega
      · rw [heq, Nat.mul_div_cancel_left _ (by omega)] at hund'
        omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 243).val ≤
      ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 225).val
    rw [h243, h225]; exact hfees
  · show ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 222).val +
      ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 223).val +
      (((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 225).val -
        ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 243).val) ≤
      ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).storageWords
        (.scoped ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readAddrSlot 213).toNat
          (.map 101 (stopLossBurnState (withdrawOpsState u tr amount und) strat und).thisAddress))).val
    rw [hadr, hZthis, h213]; exact hnavs.1
  · unfold SupplyZeroImpliesNavZero
    show ((Price1Proof.supplyOf (stopLossBurnState (withdrawOpsState u tr amount und) strat und)
        ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readAddrSlot 214)).val = 0 →
        ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 222).val = 0) ∧
      ((Price1Proof.supplyOf (stopLossBurnState (withdrawOpsState u tr amount und) strat und)
        ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readAddrSlot 215)).val = 0 →
        ((stopLossBurnState (withdrawOpsState u tr amount und) strat und).readSlot 223).val = 0)
    rw [hadr, hadr, haa, hbb]; exact hnavs.2
  · show (stopLossBurnState (withdrawOpsState u tr amount und) strat und).readAddrSlot 228 ≠
      (stopLossBurnState (withdrawOpsState u tr amount und) strat und).thisAddress
    rw [hadr, hZthis]; exact hb.feeReceiver_ne
  · show (stopLossBurnState (withdrawOpsState u tr amount und) strat und).readAddrSlot 101 ≠
      (stopLossBurnState (withdrawOpsState u tr amount und) strat und).thisAddress
    rw [hadr, hZthis]; exact hb.owner_ne

end ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff
