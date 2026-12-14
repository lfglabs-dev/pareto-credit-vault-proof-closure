import ParetoCreditVault.Audit.Verity.Source.BackingAccountingSum
import ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff

/-!
Gen-2 Backing, accounting shard: proofs of `UpdateAccountingBackingNe`,
`BackingAccountingNe` and `Pending.BackingAccounting`.

The closed form `Steps.epochUpdateAccounting_success` fixes the post-state;
`BackingAccountingFacts.uaBody_facts` re-extracts the no-wrap side conditions;
`BackingAccountingSum.sum_le` bounds the new saved NAVs by the contract NAV.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardAccountingProof
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.BackingDefs
open ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting
open ParetoCreditVault.Audit.Verity.Source.BackingAccountingFacts
open ParetoCreditVault.Audit.Verity.Source.BackingAccountingSum
open ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff

set_option maxRecDepth 8192

theorem ua_pending_zero (s : ContractState) (strat tok : Address) :
    (updateAccountingState sdEpoch s strat tok).readSlot pendingManagementFeesSlot = 0 := by
  unfold updateAccountingState
  dsimp only
  rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide)]
  have hn : (uaNavState s strat tok).readSlot pendingManagementFeesSlot = 0 := by
    unfold uaNavState; exact ContractState.readSlot_writeSlot_same _ _ _
  split
  · rw [sdEpoch_readSlot_nav _ _ (by decide) (by decide) (by decide)]
    unfold uaPostSplit uaFullSplitState
    split
    · exact hn
    · split
      · rw [ContractState.readSlot_writeSlot_other _ (by decide)]; exact hn
      · exact hn
  · exact hn

theorem accrued_sw (s : ContractState) (strat : Address) (k : StorageKey)
    (hk : ∀ n, k ≠ .slot n) : (managementAccruedState s strat).storageWords k = s.storageWords k := by
  unfold managementAccruedState
  simp only [ContractState.storageWords_writeSlot]
  have e : ∀ n, (k == StorageKey.slot n) = false := fun n => by simpa using hk n
  simp only [e, Bool.false_eq_true, if_false]

/-- B0, internal form: `_updateAccounting` keeps `BackingInv` on a cash-free entry. -/
theorem updateAccounting_backing_ne : UpdateAccountingBackingNe := by
  intro ctx strat tok aa bb entry out flag href hw hab hb hcash h
  have hF := uaBody_facts href hw.ne_strat hw.ne_tok hw.strat_ne_tok hw.stratTok_eq hw.tok_eq h
  obtain ⟨-, -, hj⟩ := epochUpdateAccounting_success href hw.ne_strat hw.ne_tok hw.strat_ne_tok
    hw.stratTok_eq hw.tok_eq h
  obtain ⟨e, c, r, rfl⟩ := hj.exists'
  obtain ⟨hF2, -, -, hF1, hfA, hfB⟩ := hF
  have hk : AddrKeep entry (updateAccountingState sdEpoch entry strat tok) :=
    keep_updateAccounting sdEpoch keep_sdEpoch entry strat tok
  have hadr (n : Nat) : (updateAccountingState sdEpoch entry strat tok).readAddrSlot n = entry.readAddrSlot n :=
    congrArg wordToAddress (hk.keys (.addr n) trivial)
  refine ⟨backingInv_withJ e c r ?_, hk.this_eq, hadr _, hadr _⟩
  generalize hU : updateAccountingState sdEpoch entry strat tok = U at hk hadr
  have h222 : U.readSlot 222 = uaNewNavAA entry strat tok := by
    rw [← hU]; exact updateAccounting_lastNAVAA sdEpoch sdEpoch_nav_aa entry strat tok
  have h223 : U.readSlot 223 = uaNewNavBB entry strat tok := by
    rw [← hU]; exact updateAccounting_lastNAVBB sdEpoch sdEpoch_nav_bb entry strat tok
  have h225 : U.readSlot 225 = accruedManagementFees entry strat := by
    rw [← hU]; exact updateAccounting_unclaimedFees sdEpoch sdEpoch_unclaimedFees entry strat tok
  have h243 : U.readSlot 243 = 0 := by rw [← hU]; exact ua_pending_zero entry strat tok
  have hsw (k : StorageKey) (hk' : ¬ AccW k) : U.storageWords k = entry.storageWords k := by
    rw [← hU]; exact updateAccounting_sw sdEpoch sdEpoch_sw entry strat tok k hk'
  have hstratK : (managementAccruedState entry strat).storageWords (.scoped strat.toNat (.map 101 entry.thisAddress)) =
      entry.storageWords (.scoped strat.toNat (.map 101 entry.thisAddress)) :=
    accrued_sw _ _ _ (fun n => by simp)
  have htokK : (managementAccruedState entry strat).storageWords (.scoped tok.toNat (.map 0 entry.thisAddress)) =
      entry.storageWords (.scoped tok.toNat (.map 0 entry.thisAddress)) :=
    accrued_sw _ _ _ (fun n => by simp)
  rw [hstratK, htokK, hcash] at hF1
  have haa : entry.readAddrSlot 214 = aa := hw.aa_eq
  have hbb : entry.readAddrSlot 215 = bb := hw.bb_eq
  have hsupAt (x : Address) (hx : entry.thisAddress ≠ x) :
      (supplyAt (uaFeeState entry strat tok) x).val = (Price1Proof.supplyOf entry x).val := by
    unfold supplyAt Price1Proof.supplyOf
    rw [uaFeeState_thisAddress, if_neg hx, if_neg hx]
    unfold uaFeeState
    rw [accrued_sw _ _ _ (fun n => by simp)]
    rfl
  have hsupU (x : Address) (hx : entry.thisAddress ≠ x) :
      Price1Proof.supplyOf U x = Price1Proof.supplyOf entry x := by
    unfold Price1Proof.supplyOf
    rw [hk.this_eq, if_neg hx, if_neg hx]
    exact hsw _ (by simp [AccW])
  have hsZ : ((Price1Proof.supplyOf entry aa).val = 0 → (entry.readSlot lastNAVAASlot).val = 0) ∧
      ((Price1Proof.supplyOf entry bb).val = 0 → (entry.readSlot lastNAVBBSlot).val = 0) := by
    have h0 := hb.supplyZero
    unfold SupplyZeroImpliesNavZero at h0
    rw [show entry.readAddrSlot IdleCDOCreditVault.AATranche.slot = aa from hw.aa_eq,
      show entry.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bb from hw.bb_eq] at h0
    exact h0
  have hzA : (supplyAt (uaFeeState entry strat tok) (entry.readAddrSlot aaTrancheSlot) == 0) = true →
      (entry.readSlot lastNAVAASlot).val = 0 := by
    intro hz
    have h0 := congrArg Core.Uint256.val (beq_u hz)
    change (supplyAt (uaFeeState entry strat tok) (entry.readAddrSlot 214)).val = 0 at h0
    rw [haa, hsupAt aa hw.ne_aa] at h0
    exact hsZ.1 h0
  have hzB : (supplyAt (uaFeeState entry strat tok) (entry.readAddrSlot bbTrancheSlot) == 0) = true →
      (entry.readSlot lastNAVBBSlot).val = 0 := by
    intro hz
    have h0 := congrArg Core.Uint256.val (beq_u hz)
    change (supplyAt (uaFeeState entry strat tok) (entry.readAddrSlot 215)).val = 0 at h0
    rw [hbb, hsupAt bb hw.ne_bb] at h0
    exact hsZ.2 h0
  have hAA : (entry.readAddrSlot aaTrancheSlot ==
      (uaFeeState entry strat tok).readAddrSlot IdleCDOCreditVault.AATranche.slot) = true := by
    rw [uaFeeState_readAddrSlot]; exact beq_self_eq_true _
  have hBB : ¬ (entry.readAddrSlot bbTrancheSlot ==
      (uaFeeState entry strat tok).readAddrSlot IdleCDOCreditVault.AATranche.slot) = true := by
    rw [uaFeeState_readAddrSlot]
    change ¬ (entry.readAddrSlot 215 == entry.readAddrSlot 214) = true
    rw [haa, hbb]
    simpa using hab.symm
  have hS : (uaNewNavAA entry strat tok).val + (uaNewNavBB entry strat tok).val ≤ (uaNav entry strat tok).val :=
    sum_le (uaFeeState entry strat tok) _ _ (uaNav entry strat tok) _ _ _ hAA hBB hzA hzB hF2 hfA hfB
  have hgA : (supplyAt (uaFeeState entry strat tok) (entry.readAddrSlot aaTrancheSlot) == 0) = true →
      (uaNewNavAA entry strat tok).val = 0 := by
    intro hz
    have e0 : (uaAA entry strat tok).2 = toInt256 0 := by
      unfold uaAA; rw [vpv_zeroSupply hz]
    unfold uaNewNavAA
    rw [e0]
    show (Core.Int256.add (toInt256 _) (toInt256 0)).word.val = 0
    rw [gain_zero]; exact hzA hz
  have hgB : (supplyAt (uaFeeState entry strat tok) (entry.readAddrSlot bbTrancheSlot) == 0) = true →
      (uaNewNavBB entry strat tok).val = 0 := by
    intro hz
    have e0 : (uaBB entry strat tok).2 = toInt256 0 := by
      unfold uaBB; rw [vpv_zeroSupply hz]
    unfold uaNewNavBB
    rw [e0]
    show (Core.Int256.add (toInt256 _) (toInt256 0)).word.val = 0
    rw [gain_zero]; exact hzB hz
  have hsupBeq (x : Address) (hx : entry.thisAddress ≠ x) (h0 : (Price1Proof.supplyOf entry x).val = 0) :
      (supplyAt (uaFeeState entry strat tok) x == 0) = true := by
    simp only [beq_iff_eq]; apply weq; rw [hsupAt x hx, h0]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (U.readSlot 243).val ≤ (U.readSlot 225).val
    rw [h243]; exact Nat.zero_le _
  · show (U.readSlot 222).val + (U.readSlot 223).val + ((U.readSlot 225).val - (U.readSlot 243).val) ≤
      (U.storageWords (.scoped (U.readAddrSlot 213).toNat (.map 101 U.thisAddress))).val
    rw [h222, h223, h225, h243, hadr, hk.this_eq, hw.stratTok_eq, hsw _ (by simp [AccW])]
    simp only [Core.Uint256.val_zero, Nat.sub_zero, Nat.add_zero] at hF1 ⊢
    omega
  · unfold SupplyZeroImpliesNavZero
    show ((Price1Proof.supplyOf U (U.readAddrSlot 214)).val = 0 → (U.readSlot 222).val = 0) ∧
      ((Price1Proof.supplyOf U (U.readAddrSlot 215)).val = 0 → (U.readSlot 223).val = 0)
    rw [hadr, hadr, haa, hbb, hsupU aa hw.ne_aa, hsupU bb hw.ne_bb, h222, h223]
    refine ⟨fun h0 => hgA ?_, fun h0 => hgB ?_⟩
    · change (supplyAt _ (entry.readAddrSlot 214) == 0) = true
      rw [haa]; exact hsupBeq aa hw.ne_aa h0
    · change (supplyAt _ (entry.readAddrSlot 215) == 0) = true
      rw [hbb]; exact hsupBeq bb hw.ne_bb h0
  · show U.readAddrSlot 228 ≠ U.thisAddress
    rw [hadr, hk.this_eq]; exact hb.feeReceiver_ne
  · show U.readAddrSlot 101 ≠ U.thisAddress
    rw [hadr, hk.this_eq]; exact hb.owner_ne

theorem backingInv_writeSkip {z : ContractState} (v : Uint256) (hb : BackingInv z) :
    BackingInv (z.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot v) := by
  have hsup (x : Address) : Price1Proof.supplyOf (z.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot v) x =
      Price1Proof.supplyOf z x := by
    unfold Price1Proof.supplyOf
    rw [show (z.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot v).thisAddress = z.thisAddress from rfl]
    split
    · exact ContractState.readSlot_writeSlot_other _ (by decide) _
    · simp [ContractState.storageWords_writeSlot]
  exact backingInv_of_frame hb (AddrKeep.writeSlot _ _ _)
    (ContractState.readSlot_writeSlot_other _ (by decide) _)
    (ContractState.readSlot_writeSlot_other _ (by decide) _)
    (ContractState.readSlot_writeSlot_other _ (by decide) _)
    (ContractState.readSlot_writeSlot_other _ (by decide) _)
    (hsup _) (hsup _) (by simp [ContractState.storageWords_writeSlot])

/-- B0, public form: `updateAccounting` keeps `BackingInv` when the tranches are distinct. -/
theorem backingAccounting_ne : BackingAccountingNe := by
  intro ctx strat tok aa bb s t href hw hab hb h
  have h' : (do
    IdleCDOEpochVariant._checkOnlyOwnerOrGuardian
    IdleCDOEpochVariant._skimDonatedAssets ctx
    IdleCDOEpochVariant._forceUpdateAccounting ctx) s = .success () t := by
    simpa only [IdleCDOEpochVariant.updateAccounting, IdleCDOEpochVariant._skimDonatedAssets, bind_assoc_c] using h
  clear h
  have h := h'
  clear h'
  peel auth s1 hauth
  have hs1 := Price1Proof.epoch_checkOnlyOwnerOrGuardian_inv hauth
  subst s1
  peel sk s2 hsk
  have hz := Pending.skim_cash_of_success href hw hb hsk
  obtain ⟨ev, ca, re, rfl⟩ := (skim_success href hw hsk).exists'
  have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := by
    exact fun e => hw.ne_tok (Verity.Core.Address.toNat_injective _ _
      (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
  have hkeep : AddrKeep s (withJ (skimState s tok) ev ca re) :=
    (keep_underlyingsTo s _ _ hAB).trans (keep_withJ _ ev ca re)
  have hb2 : BackingInv (withJ (skimState s tok) ev ca re) := backingInv_withJ ev ca re (backingInv_skimState hw hb)
  generalize hS2 : withJ (skimState s tok) ev ca re = S2 at hkeep hb2 hz h
  unfold IdleCDOEpochVariant._forceUpdateAccounting at h
  peel was ss hread
  obtain ⟨-, hss⟩ := getStorage_inv hread
  rw [hss] at h
  clear hread hss
  peel w s3 hs3
  obtain rfl := setStorage_inv hs3
  have hk3 := hkeep.trans (AddrKeep.writeSlot S2 IdleCDOEpochVariant.skipDefaultCheck.slot 1)
  peel shutdown s4 hacc
  have hcash : (S2.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1).storageWords
      (.scoped tok.toNat (.map 0 (S2.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1).thisAddress)) = 0 := by
    rw [hk3.this_eq]
    simpa [ContractState.storageWords_writeSlot] using hz
  obtain ⟨hb4, -, -, -⟩ := updateAccounting_backing_ne (href_of_keep href hk3) (hw.of_keep hk3) hab
    (backingInv_writeSkip 1 hb2) hcash hacc
  split at h
  · obtain ⟨-, rfl⟩ := pure_success.mp h
    exact hb4
  · obtain rfl := setStorage_inv h
    exact backingInv_writeSkip _ hb4

/-- B0: `Pending.BackingAccounting`. -/
theorem backingAccounting_proved : Pending.BackingAccounting :=
  backingAccounting_of_ne backingAccounting_ne

end ParetoCreditVault.Audit.Verity.Source.BackingShardAccountingProof
