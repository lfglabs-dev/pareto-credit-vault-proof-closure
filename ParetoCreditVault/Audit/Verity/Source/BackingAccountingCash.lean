import ParetoCreditVault.Audit.Verity.Source.BackingDefs
import ParetoCreditVault.Audit.Verity.Source.BackingShardAccountingProof

/-!
Cash-aware accounting backing: a successful `IdleCDOEpochVariant._updateAccounting`
establishes `navAA + navBB + (uf - pmf) ≤ stratBal + tokenBal` (strategy shares plus
idle underlying cash) with `pmf = 0`, together with the other `BackingInv` fields,
requiring only `SupplyZeroImpliesNavZero` and the receiver/owner distinctness on entry.
-/

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

namespace ParetoCreditVault.Audit.Verity.Source.BackingAccountingCash
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.BackingDefs
open ParetoCreditVault.Audit.Verity.Source.BackingAccountingFacts
open ParetoCreditVault.Audit.Verity.Source.BackingAccountingSum
open ParetoCreditVault.Audit.Verity.Source.BackingShardAccountingProof

/-- `BackingInv` with the backing bound widened by the CDO's idle underlying cash. -/
structure CashInv (s : ContractState) : Prop where
  fees_le : pendingMgmtFeesOf s ≤ unclaimedFeesOf s
  backing : navAAOf s + navBBOf s + (unclaimedFeesOf s - pendingMgmtFeesOf s) ≤
    stratBalOf s + tokenBalOf s
  supplyZero : SupplyZeroImpliesNavZero s
  feeReceiver_ne : s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ s.thisAddress
  owner_ne : s.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ s.thisAddress

theorem CashInv.of_backingInv {s : ContractState} (h : BackingInv s) : CashInv s :=
  ⟨h.fees_le, Nat.le_trans h.backing (Nat.le_add_right _ _), h.supplyZero, h.feeReceiver_ne,
    h.owner_ne⟩

theorem CashInv.to_backingInv {s : ContractState} (h : CashInv s) (hcash : tokenBalOf s = 0) :
    BackingInv s :=
  ⟨h.fees_le, by simpa [hcash] using h.backing, h.supplyZero, h.feeReceiver_ne, h.owner_ne⟩

theorem cashInv_withJ {s : ContractState} (e : List Event) (c : List ExternalCall) (r : List Nat)
    (h : CashInv s) : CashInv (withJ s e c r) :=
  ⟨h.fees_le, h.backing, h.supplyZero, h.feeReceiver_ne, h.owner_ne⟩

/-- Core cash-aware accounting lemma: `_updateAccounting` establishes `CashInv` and
clears `pendingManagementFees` while preserving `tokenBalOf` and `stratBalOf`,
without requiring `CashInv.backing` or `CashInv.fees_le` on entry. -/
theorem updateAccounting_cash_core {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {entry out : ContractState} {flag : Bool}
    (href : RefinesPareto ctx entry.thisAddress strat tok) (hw : CdoWired strat tok aa bb entry)
    (hab : aa ≠ bb)
    (hsz : SupplyZeroImpliesNavZero entry)
    (hfr : entry.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ entry.thisAddress)
    (hown : entry.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ entry.thisAddress)
    (h : IdleCDOEpochVariant._updateAccounting ctx entry = .success flag out) :
    CashInv out ∧
      pendingMgmtFeesOf out = 0 ∧
      tokenBalOf out = tokenBalOf entry ∧
      stratBalOf out = stratBalOf entry ∧
      stratBalOf out + tokenBalOf out ≤ _root_.Verity.Core.MAX_UINT256 ∧
      AddrKeep entry out := by
  have hF := uaBody_facts href hw.ne_strat hw.ne_tok hw.strat_ne_tok hw.stratTok_eq hw.tok_eq h
  obtain ⟨-, -, hj⟩ := epochUpdateAccounting_success href hw.ne_strat hw.ne_tok hw.strat_ne_tok
    hw.stratTok_eq hw.tok_eq h
  obtain ⟨e, c, r, rfl⟩ := hj.exists'
  obtain ⟨hF2, hF1Max, -, hF1, hfA, hfB⟩ := hF
  have hk : AddrKeep entry (updateAccountingState sdEpoch entry strat tok) :=
    keep_updateAccounting sdEpoch keep_sdEpoch entry strat tok
  have hkJ : AddrKeep entry (withJ (updateAccountingState sdEpoch entry strat tok) e c r) :=
    hk.trans (keep_withJ _ e c r)
  have hadr (n : Nat) : (updateAccountingState sdEpoch entry strat tok).readAddrSlot n = entry.readAddrSlot n :=
    congrArg wordToAddress (hk.keys (.addr n) trivial)
  generalize hU : updateAccountingState sdEpoch entry strat tok = U at hk hkJ hadr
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
  rw [hstratK, htokK] at hF1 hF1Max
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
    unfold SupplyZeroImpliesNavZero at hsz
    rw [show entry.readAddrSlot IdleCDOCreditVault.AATranche.slot = aa from hw.aa_eq,
      show entry.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bb from hw.bb_eq] at hsz
    exact hsz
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
  have htokEq : tokenBalOf U = tokenBalOf entry := by
    show (U.storageWords (.scoped (U.readAddrSlot 207).toNat (.map 0 U.thisAddress))).val =
      (entry.storageWords (.scoped (entry.readAddrSlot 207).toNat (.map 0 entry.thisAddress))).val
    rw [hadr, hk.this_eq, hsw _ (by simp [AccW])]
  have hstratEq : stratBalOf U = stratBalOf entry := by
    show (U.storageWords (.scoped (U.readAddrSlot 213).toNat (.map 101 U.thisAddress))).val =
      (entry.storageWords (.scoped (entry.readAddrSlot 213).toNat (.map 101 entry.thisAddress))).val
    rw [hadr, hk.this_eq, hsw _ (by simp [AccW])]
  have hpmf0 : pendingMgmtFeesOf U = 0 := by
    show (U.readSlot 243).val = 0
    rw [h243]; rfl
  have hmax : stratBalOf U + tokenBalOf U ≤ _root_.Verity.Core.MAX_UINT256 := by
    rw [hstratEq, htokEq]
    show (entry.storageWords (.scoped (entry.readAddrSlot 213).toNat (.map 101 entry.thisAddress))).val +
      (entry.storageWords (.scoped (entry.readAddrSlot 207).toNat (.map 0 entry.thisAddress))).val ≤ _
    rw [hw.stratTok_eq, hw.tok_eq]
    exact hF1Max
  refine ⟨cashInv_withJ e c r ?_, hpmf0, htokEq, hstratEq, hmax, hkJ⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (U.readSlot 243).val ≤ (U.readSlot 225).val
    rw [h243]; exact Nat.zero_le _
  · show (U.readSlot 222).val + (U.readSlot 223).val + ((U.readSlot 225).val - (U.readSlot 243).val) ≤
      (U.storageWords (.scoped (U.readAddrSlot 213).toNat (.map 101 U.thisAddress))).val +
      (U.storageWords (.scoped (U.readAddrSlot 207).toNat (.map 0 U.thisAddress))).val
    rw [h222, h223, h225, h243, hadr, hadr, hk.this_eq, hw.stratTok_eq, hw.tok_eq,
      hsw _ (by simp [AccW]), hsw _ (by simp [AccW])]
    simp only [Core.Uint256.val_zero, Nat.sub_zero]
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
    rw [hadr, hk.this_eq]; exact hfr
  · show U.readAddrSlot 101 ≠ U.thisAddress
    rw [hadr, hk.this_eq]; exact hown

/-- Main lemma: `_updateAccounting` preserves the cash-aware backing invariant. -/
theorem updateAccounting_cash {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {entry out : ContractState} {flag : Bool}
    (href : RefinesPareto ctx entry.thisAddress strat tok) (hw : CdoWired strat tok aa bb entry)
    (hab : aa ≠ bb) (hb : CashInv entry)
    (h : IdleCDOEpochVariant._updateAccounting ctx entry = .success flag out) :
    CashInv out ∧ out.thisAddress = entry.thisAddress ∧
      out.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot =
        entry.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ∧
      out.readAddrSlot IdleCDOEpochVariant._owner.slot =
        entry.readAddrSlot IdleCDOEpochVariant._owner.slot := by
  obtain ⟨hc, -, -, -, -, hk⟩ := updateAccounting_cash_core href hw hab hb.supplyZero
    hb.feeReceiver_ne hb.owner_ne h
  exact ⟨hc, hk.this_eq,
    congrArg wordToAddress (hk.keys (.addr _) trivial),
    congrArg wordToAddress (hk.keys (.addr _) trivial)⟩

end ParetoCreditVault.Audit.Verity.Source.BackingAccountingCash
