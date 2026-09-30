import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossNormal
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Mint
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Cash
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossBurn
import ParetoCreditVault.Audit.Verity.Source.Steps.Witnesses
import ParetoCreditVault.Audit.Verity.Source.Interest1Start
import ParetoCreditVault.Audit.Verity.Source.Steps.StopNormal
import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintNormal
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseNormal
import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideCash
import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideMint
import ParetoCreditVault.Audit.Verity.Source.Steps.StopFinishValues

/-! M5: stop-side interest reconciliation, using merged generated-step summaries. -/
namespace ParetoCreditVault.Audit.Verity.Source.Interest1Stop
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.StepsCdo

@[simp] theorem underlyingTo_this (s : ContractState) (dst : Address) (amount : Uint256) :
    (underlyingsToState s dst amount).thisAddress = s.thisAddress := by
  unfold underlyingsToState
  split <;> rfl

@[simp] theorem transferFee_this (s : ContractState) (amount : Uint256) :
    (stopTransferFeeState s amount).thisAddress = s.thisAddress := by
  simp only [stopTransferFeeState, underlyingTo_this]

@[simp] theorem cashSettlement_this (s : ContractState) (strat tok : Address)
    (pendingFees gross : Uint256) :
    (stopCashSettlementState s strat tok pendingFees gross).thisAddress = s.thisAddress := by
  unfold stopCashSettlementState stopCashAccountingState
  dsimp only [ContractState.writeSlot]
  rw [transferFee_this,
    (keep_updateAccounting sdEpoch keep_sdEpoch _ strat tok).this_eq]
  unfold stopCashFundingState
  rw [transferFee_this]
  rfl

/-- Gross is the committed interest channel; pending withdrawal principal is absent
from the net-interest formula. Pending fees are paid separately in cash mode. -/
def cashNet (s : ContractState) (strat tok : Address) (gross pendingFees : Uint256) : Uint256 :=
  stopCashNetValue gross pendingFees
    (stopCashFees (stopCashFundingState s strat pendingFees) strat tok gross pendingFees)

theorem cashTail_lastInterest (s : ContractState) (strat tok : Address)
    (apr pendingFees gross : Uint256) (hne : s.thisAddress ≠ strat) :
    (stopCashTailState s strat tok apr pendingFees gross).readSlot
      IdleCDOEpochVariant.lastEpochInterest.slot = cashNet s strat tok gross pendingFees := by
  unfold stopCashTailState cashNet
  change (stopFinishWithDepositState _ strat apr _ _).readSlot _ = _
  apply stopFinishWithDepositState_lastInterest
  rw [cashSettlement_this]
  exact hne

/-- Every successful normal cash settlement records net committed interest,
using the exact generated accounting fee cap and excluding recalled principal. -/
theorem stopEpoch_cash_interest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopNormalCashPullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :
    t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      cashNet (stopPullState (stopNormalCashPrefixState s strat tok) strat
        (EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
          (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))))
        strat tok (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
  have hj := stopEpoch_normal_cash_success href hI hST hC hUT hP hM hReady h
  rw [stopJrnl_readSlot hj]
  unfold stopNormalCashState stopPulledCashState
  apply cashTail_lastInterest
  change (stopNormalCashPrefixState s strat tok).thisAddress ≠ strat
  rw [(keep_stopNormalCashPrefix hI).this_eq]
  exact hI.base.this_ne_strat

@[simp] theorem mintFunding_this (s : ContractState) (strat : Address)
    (pendingFees gross : Uint256) :
    (stopMintFundingState s strat pendingFees gross).thisAddress = s.thisAddress := by
  unfold stopMintFundingState stopMintInterestState
  split <;> rfl

/-- Minted interest is gross less all accrued fees (clamped at zero).
Pending fees are collected in underlying; accounting fees are paid in AA shares. -/
def mintNet (s : ContractState) (strat tok : Address) (gross pendingFees : Uint256) : Uint256 :=
  stopMintNetValue gross
    ((updateAccountingState sdEpoch (stopMintFundingState s strat pendingFees gross) strat tok).readSlot
      IdleCDOEpochVariant.unclaimedFees.slot)

theorem mintTail_lastInterest (s : ContractState) (strat tok aa : Address)
    (apr pendingFees gross : Uint256) (hne : s.thisAddress ≠ strat) (hna : s.thisAddress ≠ aa) :
    (stopMintTailState s strat tok aa apr pendingFees gross).readSlot
      IdleCDOEpochVariant.lastEpochInterest.slot = mintNet s strat tok gross pendingFees := by
  unfold stopMintTailState stopMintAccountingFinishState mintNet
  apply stopFinishWithDepositState_lastInterest
  rw [(keep_stopMintAccounting _ strat tok aa (by rw [mintFunding_this]; exact hna)).this_eq,
    mintFunding_this]
  exact hne

/-- The generated normal minted stop records the same committed gross channel,
with its distinct share-fee treatment, and pulls only pending withdrawal funding. -/
theorem stopEpoch_minted_interest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopNormalMintPullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :
    t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      mintNet (stopPullState (stopNormalCashPrefixState s strat tok) strat
        (EVM.Uint256.add 0 (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))))
        strat tok (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
  have hj := stopEpoch_normal_minted_success href hI hST hC hUT hP hM hReady h
  rw [stopJrnl_readSlot hj]
  unfold stopNormalMintState stopPulledMintState
  apply mintTail_lastInterest
  · change (stopNormalCashPrefixState s strat tok).thisAddress ≠ strat
    rw [(keep_stopNormalCashPrefix hI).this_eq]
    exact hI.base.this_ne_strat
  · change (stopNormalCashPrefixState s strat tok).thisAddress ≠ aa
    rw [(keep_stopNormalCashPrefix hI).this_eq]
    exact hI.this_ne_aa

/-- An override replaces gross committed interest even when the closing APR is fixed. -/
theorem stopEpoch_override_interest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopOverrideCashPullReady ctx s strat tok interest)
    (h : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t) :
    t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      cashNet (stopPullState (stopOverridePrefixState s strat tok interest) strat
        (EVM.Uint256.add interest (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))))
        strat tok interest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
  have hj := stopEpoch_override_cash_success hi href hI hST hC hUT hP hM hReady h
  rw [stopJrnl_readSlot hj]
  unfold stopOverrideCashState stopPulledCashState
  apply cashTail_lastInterest
  change (stopOverridePrefixState s strat tok interest).thisAddress ≠ strat
  rw [(keep_stopOverridePrefix interest hI).this_eq]
  exact hI.base.this_ne_strat

/-- A nonzero, fixed-APR closing epoch: principal 1e6, committed interest 1e6,
zero fees, and a funded/approved borrower. The two-unit override is privileged. -/
def interest2State : ContractState :=
  let s := Witness.cdoBase
  let s := s.writeAddrSlot IdleCDOEpochVariant._owner.slot Witness.user
  let s := s.writeSlot IdleCDOEpochVariant.fee.slot 0
  let s := s.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 1
  let s := s.writeSlot IdleCDOEpochVariant._paused.slot 1
  let s := s.writeSlot IdleCDOEpochVariant.epochEndDate.slot 1000
  let s := s.writeSlot IdleCDOEpochVariant.epochDuration.slot 31536000
  let s := s.writeSlot IdleCDOEpochVariant.latestHarvestBlock.slot 1000
  let s := s.writeSlot IdleCDOEpochVariant.lastNAVAA.slot 1000000
  let s := s.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot 1000000
  let s := Links.writeScopedAddr s Witness.strat IdleCreditVault.borrower.slot Witness.user
  let s := Links.writeKey s (.contractSlot Witness.strat.toNat IdleCreditVault.lastApr.slot) 100000000000000000000
  let s := Links.writeKey s (.contractSlot Witness.strat.toNat IdleCreditVault.unscaledApr.slot) 100000000000000000000
  let s := Links.writeKey s (.contractSlot Witness.strat.toNat IdleCreditVault.oneToken.slot) 1000000
  let s := Links.writeKey s (.contractSlot Witness.strat.toNat 103) 1000000
  let s := Links.writeKey s (.scoped Witness.strat.toNat (.map 101 Witness.cdo)) 1000000
  Links.writeKey s (.contractSlot Witness.aa.toNat 2) 1000000

/-- Kernel evaluation includes the complete generated stop and linked strategy/token calls. -/
def interest2Check : Bool :=
  match (IdleCDOEpochVariant._stopEpoch Witness.ctx 0 2 0).run interest2State with
  | .success _ t => t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot == 2 &&
      t.readSlot IdleCDOEpochVariant.isEpochRunning.slot == 0 &&
      t.readSlot IdleCDOEpochVariant.defaulted.slot == 0
  | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem interest2Check_true : interest2Check = true := by decide +kernel

/-- CE-INTEREST-2: a fixed-APR, nonzero principal epoch with the independent
start commitment succeeds at the two-unit override and credits less interest.
This evaluates the generated model, including the non-default borrower pull. -/
theorem interest2_override_refuted :
    ∃ t, IdleCDOEpochVariant._stopEpoch Witness.ctx 0 2 0 interest2State = .success () t ∧
      ParetoCreditVault.Audit.Spec.CorrectEpochInterest 0 1000000 100000000000000000000 31536000 0
        (interest2State.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val 0 ∧
      (Interest1.strategyApr interest2State).val > 0 ∧
      t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot = 2 ∧
      (t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot).val <
        (interest2State.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val ∧
      t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
  have hc := interest2Check_true
  cases hr : (IdleCDOEpochVariant._stopEpoch Witness.ctx 0 2 0).run interest2State with
  | success v t =>
    simp only [interest2Check, hr, Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨t, run_success_iff.mp hr, ?_, ?_, hc.1.1, ?_, hc.2⟩
    · constructor <;> decide +kernel
    · decide +kernel
    · rw [hc.1.1]; decide +kernel
  | «revert» msg t => simp [interest2Check, hr] at hc

/-- The close sentinel adds recalled strategy principal to the pull, then removes
it from gross interest. Word-level cancellation holds even before success bounds. -/
theorem closeGross_excludes_principal (s : ContractState) (strat tok : Address) :
    stopCloseGross s strat tok = s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot := by
  exact Verity.Core.Uint256.sub_add_cancel _ _

/-- Write-off interest uses signed addition before the cast and scales by the
full epoch plus buffer, preserving source division order. -/
def writeOffInterest (u : ContractState) (interest : Uint256) (diff : Int256) : Nat :=
  (Verity.toUint256 (Verity.Core.Int256.add (Verity.toInt256 interest) diff)).val *
    ((u.readSlot IdleCDOEpochVariant.epochDuration.slot).val +
      (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot).val) /
    (u.readSlot IdleCDOEpochVariant.epochDuration.slot).val

/-- Summary of the previously unsummarized generated L936 write-off. The
observation state `u` is reached by the generated tranche conversion; its
expected-interest and period slots equal the pre-state's. Successful checked
subtraction gives an exact natural-number reconciliation, without word wrap. -/
theorem writeOffDeposit_interest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) :
    ∃ u und interest diff v,
      u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot = s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot ∧
      u.readSlot IdleCDOEpochVariant.epochDuration.slot = s.readSlot IdleCDOEpochVariant.epochDuration.slot ∧
      u.readSlot IdleCDOEpochVariant.bufferPeriod.slot = s.readSlot IdleCDOEpochVariant.bufferPeriod.slot ∧
      IdleCDOEpochVariant._calcInterestWithdrawRequest ctx und tr u = .success (interest, diff) v ∧
      (t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val + writeOffInterest u interest diff =
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val := by
  unfold IdleCDOEpochVariant.writeOffDeposit at h
  peel b s1 hb
  have hj1 := (borrower_value hw.ne_strat hw.strat_eq hb).2
  have hk1 := (AddrKeep.refl s).of_jrnl hj1
  have hw1 := hw.of_keep hk1
  peel snd s2 hsnd
  obtain ⟨rfl, es⟩ := msgSender_inv hsnd; subst s2
  peel running s3 hr
  obtain ⟨rfl, er⟩ := getStorage_inv hr; subst s3
  peel a s4 ha
  obtain ⟨-, ea⟩ := checkNotAllowed_success ha; subst s4
  peel a s5 htrCall
  obtain ⟨htrAllowed, etr⟩ := checkTranche_success htrCall; subst s5
  have hneTr1 : s1.thisAddress ≠ tr := by
    rcases htrAllowed with htr | htr
    · rw [htr, hw1.aa_eq]; exact hw1.ne_aa
    · rw [htr, hw1.bb_eq]; exact hw1.ne_bb
  peel a U hskim
  have hjU := skim_success (href_of_keep href hk1) hw1 hskim
  have hkU : AddrKeep s1 U := (keep_underlyingsTo s1 _ _ (by
    change s1.thisAddress.toNat ≠ (s1.readAddrSlot 207).toNat
    rw [hw1.tok_eq]; exact natne hw1.ne_tok)).of_jrnl hjU
  have hwU := hw1.of_keep hkU
  have hrel := Interest1Start.skim_rel (ctx := ctx)
    (by change s1.thisAddress ≠ s1.readAddrSlot 207; rw [hw1.tok_eq]; exact hw1.ne_tok)
    (by change s1.readAddrSlot 207 ≠ s1.readAddrSlot 212; rw [hw1.tok_eq, hw1.strat_eq]; exact hw1.strat_ne_tok.symm)
    (by change s1.thisAddress ≠ s1.readAddrSlot 212; rw [hw1.strat_eq]; exact hw1.ne_strat) hskim
  have hslots (n : Nat) : U.readSlot n = s.readSlot n := by
    exact (hrel.1 (.slot n) trivial).trans (stopJrnl_readSlot hj1 n)
  peel und u hconv
  have hjconv := frame_jrnl (trancheToUnderlyings_value hconv).2
  have hku := (AddrKeep.refl U).of_jrnl hjconv
  have hwu := hwU.of_keep hku
  have huslots (n : Nat) : u.readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hjconv n).trans (hslots n)
  peel pair v hcalc
  obtain ⟨hpair, hjv⟩ := calcInterestWithdrawRequest_value
    (href_of_keep (href_of_keep href hk1) (hkU.trans hku)) hwu hcalc
  rcases pair with ⟨interest, diff⟩
  have hneTru : u.thisAddress ≠ tr := by rw [hku.this_eq, hkU.this_eq]; exact hneTr1
  have hneTrv : v.thisAddress ≠ tr := by
    rw [((AddrKeep.refl u).of_jrnl hjv).this_eq]; exact hneTru
  peel dur s6 hdur
  obtain ⟨edur, es6⟩ := getStorage_inv hdur; subst s6
  peel iw s7 hiw
  obtain ⟨hsiw, eiw⟩ := addI_success.mp hiw; subst s7
  peel buf s8 hbuf
  obtain ⟨ebuf, es8⟩ := getStorage_inv hbuf; subst s8
  peel full s9 hfull
  obtain ⟨hsfull, efull⟩ := addU_success.mp hfull; subst s9
  peel scaled s10 hscaled
  obtain ⟨hsscaled, escaled⟩ := mulU_success.mp hscaled; subst s10
  peel off s11 hoff
  obtain ⟨hsoff, eoff⟩ := divU_success.mp hoff; subst s11
  peel a w hops
  have hjw := withdrawOps_success hneTrv hops
  have hwslot : w.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot =
      v.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot := by
    rw [stopJrnl_readSlot hjw]
    apply withdrawOps_frame
    · simp [OwnAlias]
    · trivial
    · simp; decide
  have hwnestrat : w.thisAddress ≠ strat := by
    rw [((AddrKeep.refl (withdrawOpsState v tr amount und)).of_jrnl hjw).this_eq]
    have hvne : v.thisAddress ≠ strat := by
      rw [((AddrKeep.refl u).of_jrnl hjv).this_eq]; exact hwu.ne_strat
    simp only [withdrawOpsState, burnSharesState, updateSplitState]
    split <;> split <;> exact hvne
  peel st w1 hst
  obtain ⟨est, ew1⟩ := getStorageAddr_inv hst; subst w1
  have hstval : st = strat := by
    rw [est]
    have ha := withdrawOps_frame v tr amount und (.addr IdleCDOEpochVariant.strategy.slot)
      (by simp [OwnAlias]) trivial (by simp)
    change wordToAddress _ = strat
    rw [((AddrKeep.refl (withdrawOpsState v tr amount und)).of_jrnl hjw).keys (.addr _) trivial, ha,
      ((AddrKeep.refl u).of_jrnl hjv).keys (.addr _) trivial]
    exact hwu.strat_eq
  rw [hstval] at h
  peel a z hburn
  cases a
  have hjz := stopLossBurn_success hwnestrat hburn
  have hzslot : z.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot =
      w.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot := by
    rw [stopJrnl_readSlot hjz]
    unfold stopLossBurnState
    apply hopEffect_readSlot (natne hwnestrat)
    exact ClaimCore.ownWorld_trans (ownWorld_mapState _ _ _ _) (ownWorld_writeSlot _ _ _)
  peel expected z1 hexpected
  obtain ⟨eexpected, ez1⟩ := getStorage_inv hexpected; subst z1
  peel next z2 hnext
  obtain ⟨hsnext, enext⟩ := subU_success.mp hnext; subst z2
  have ht := setStorage_inv h
  subst t
  refine ⟨u, und, interest, diff, v, huslots _, huslots _, huslots _, hcalc, ?_⟩
  rw [ContractState.readSlot_writeSlot_same]
  have ho : off.val = writeOffInterest u interest diff := by
    obtain ⟨-, ev⟩ := safeDivU_some hsoff
    obtain ⟨em, -⟩ := safeMulU_some hsscaled
    obtain ⟨ea, -⟩ := safeAddU_some hsfull
    have ei : iw = Verity.Core.Int256.add (Verity.toInt256 interest) diff := by
      unfold Verity.Core.Int256.safeAdd at hsiw
      dsimp only at hsiw
      split at hsiw
      · exact (Option.some.inj hsiw).symm
      · cases hsiw
    rw [ev, em, ea, edur, ebuf, stopJrnl_readSlot hjv, stopJrnl_readSlot hjv]
    unfold writeOffInterest
    congr 2
    exact congrArg (fun x : Int256 => (Verity.toUint256 x).val) ei
  obtain ⟨bn, en⟩ := safeSubU_some hsnext
  rw [eexpected, hzslot, hwslot, stopJrnl_readSlot hjv, huslots] at en bn
  rw [en, ← ho]
  omega

/-- Nonzero APR0 principal is allocated by the merged preparation summary;
only the resulting active-interest component is passed to the net channel. -/
theorem stopEpoch_apr0_cash_interest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopApr0CashPullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :
    t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      cashNet (stopPullState (stopApr0PrefixState s strat tok) strat
        (EVM.Uint256.add (stopApr0PreparedValues s strat tok).2.2
          ((stopApr0PreparationState s strat tok).storageWords
            (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok
        (stopApr0PreparedValues s strat tok).2.2 (stopApr0PreparedValues s strat tok).2.1 := by
  have hj := stopEpoch_apr0_cash_success href hI hST hC hUT hP hM hReady h
  rw [stopJrnl_readSlot hj]
  unfold stopApr0CashState stopPulledCashState
  apply cashTail_lastInterest
  change (stopApr0PrefixState s strat tok).thisAddress ≠ strat
  rw [(keep_stopApr0Prefix hI).this_eq]
  exact hI.base.this_ne_strat

/-- Nonzero APR0 principal is allocated by the merged preparation summary;
only the resulting active-interest component is passed to the net channel. -/
theorem stopEpoch_apr0_minted_interest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopApr0MintPullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 s = .success () t) :
    t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      mintNet (stopPullState (stopApr0PrefixState s strat tok) strat
        (EVM.Uint256.add 0
          ((stopApr0PreparationState s strat tok).storageWords
            (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok
        (stopApr0PreparedValues s strat tok).2.2 (stopApr0PreparedValues s strat tok).2.1 := by
  have hj := stopEpoch_apr0_minted_success href hI hST hC hUT hP hM hReady h
  rw [stopJrnl_readSlot hj]
  unfold stopApr0MintState stopPulledMintState
  apply mintTail_lastInterest
  · change (stopApr0PrefixState s strat tok).thisAddress ≠ strat
    rw [(keep_stopApr0Prefix hI).this_eq]
    exact hI.base.this_ne_strat
  · change (stopApr0PrefixState s strat tok).thisAddress ≠ aa
    rw [(keep_stopApr0Prefix hI).this_eq]
    exact hI.this_ne_aa

theorem closeFlags_lastInterest (s : ContractState) :
    (stopCloseFlagsState s).readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      s.readSlot IdleCDOEpochVariant.lastEpochInterest.slot := by
  unfold stopCloseFlagsState
  dsimp only
  split <;> repeat' rw [ContractState.readSlot_writeSlot_other _ (by decide)]

theorem closeFinish_lastInterest (s : ContractState) (strat : Address)
    (apr net deposit : Uint256) (hne : s.thisAddress ≠ strat) :
    (stopCloseFinishState s strat apr net deposit).readSlot IdleCDOEpochVariant.lastEpochInterest.slot = net := by
  unfold stopCloseFinishState
  rw [closeFlags_lastInterest, stopSetScaledAprState_readSlot _ _ _
      (by change s.thisAddress ≠ strat; exact hne),
    ContractState.readSlot_writeSlot_other _ (by decide), stopStrategyDepositState_readSlot
      (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot net) strat deposit hne,
    ContractState.readSlot_writeSlot_same]

def closeNet (s : ContractState) (strat tok : Address) (gross pendingFees borrowed : Uint256) : Uint256 :=
  stopCashNetValue gross pendingFees
    (stopCashFees (stopCloseFundingState s strat pendingFees borrowed) strat tok gross pendingFees)

theorem closeTail_lastInterest (s : ContractState) (strat tok : Address)
    (apr pendingFees borrowed gross : Uint256) (hne : s.thisAddress ≠ strat) :
    (stopCloseTailState s strat tok apr pendingFees borrowed gross).readSlot
      IdleCDOEpochVariant.lastEpochInterest.slot = closeNet s strat tok gross pendingFees borrowed := by
  unfold stopCloseTailState closeNet
  apply closeFinish_lastInterest
  unfold stopCloseSettlementState stopCashAccountingState
  dsimp only [ContractState.writeSlot]
  rw [transferFee_this, (keep_updateAccounting sdEpoch keep_sdEpoch _ strat tok).this_eq]
  unfold stopCloseFundingState stopCashFundingState
  rw [underlyingTo_this, transferFee_this]
  exact hne

/-- The close-pool sentinel recalls principal but credits only committed
interest, settles in cash even when the configured mode is minted, and ends
with the close-specific flags and zero duration. -/
theorem stopEpoch_close_interest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hReady : StopClosePullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 1 0 s = .success () t) :
    t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      closeNet (stopPullState (stopClosePrefixState s strat tok) strat
        (EVM.Uint256.add (stopCloseExpected s strat tok)
          (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))))
        strat tok (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) (stopCloseBorrowed s strat tok) := by
  have hj := stopEpoch_close_success href hI hST hC hUT hP hReady h
  rw [stopJrnl_readSlot hj]
  unfold stopCloseState stopPulledCloseState
  rw [closeTail_lastInterest _ _ _ _ _ _ _ (by
    change (stopClosePrefixState s strat tok).thisAddress ≠ strat
    rw [(keep_stopClosePrefix hI).this_eq]; exact hI.base.this_ne_strat), closeGross_excludes_principal]

theorem force_lastInterest (s : ContractState) (strat tok : Address) :
    (stopForceState s strat tok).readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      s.readSlot IdleCDOEpochVariant.lastEpochInterest.slot := by
  unfold stopForceState
  dsimp only
  split
  all_goals
    try rw [ContractState.readSlot_writeSlot_other _ (by decide)]
    change (updateAccountingState sdEpoch _ strat tok).storageWords (.slot IdleCDOEpochVariant.lastEpochInterest.slot) = _
    rw [updateAccounting_sw sdEpoch sdEpoch_sw _ _ _ _ (by simp [AccW]; decide)]
    change (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1).readSlot IdleCDOEpochVariant.lastEpochInterest.slot = _
    exact ContractState.readSlot_writeSlot_other s (by decide) 1

theorem lossFinal_lastInterest (s : ContractState) (strat tok : Address) (loss : Uint256)
    (hne : s.thisAddress ≠ strat) :
    (stopLossFinalState s strat tok loss).readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      s.readSlot IdleCDOEpochVariant.lastEpochInterest.slot := by
  unfold stopLossFinalState
  split
  · rw [force_lastInterest]
    unfold stopLossBurnState
    apply hopEffect_readSlot (natne hne)
    exact ClaimCore.ownWorld_trans (ownWorld_mapState _ _ _ _) (ownWorld_writeSlot _ _ _)
  · rfl

theorem finish_this (s : ContractState) (strat : Address) (apr net deposit : Uint256) :
    (stopFinishWithDepositState s strat apr net deposit).thisAddress = s.thisAddress := by
  unfold stopFinishWithDepositState stopCashFlagsState
  dsimp only
  split <;> rfl

theorem cashAccounting_this (s : ContractState) (strat tok : Address) (gross pendingFees : Uint256) :
    (stopCashAccountingState s strat tok gross pendingFees).thisAddress = s.thisAddress := by
  unfold stopCashAccountingState
  dsimp only [ContractState.writeSlot]
  rw [transferFee_this, (keep_updateAccounting sdEpoch keep_sdEpoch _ strat tok).this_eq]

theorem lossCashFunding_this (s : ContractState) (strat : Address) (pending pendingFees : Uint256) :
    (stopLossCashFundingState s strat pending pendingFees).thisAddress = s.thisAddress := by
  unfold stopLossCashFundingState
  rw [transferFee_this]
  rfl

theorem lossMintFunding_this (s : ContractState) (strat : Address) (pending pendingFees gross : Uint256) :
    (stopLossMintFundingState s strat pending pendingFees gross).thisAddress = s.thisAddress := by
  unfold stopLossMintFundingState stopMintInterestState
  dsimp only
  split <;> rfl

def lossCashNet (s : ContractState) (strat tok : Address) (pending gross pendingFees : Uint256) : Uint256 :=
  stopCashNetValue gross pendingFees
    (stopCashFees (stopLossCashFundingState s strat pending pendingFees) strat tok gross pendingFees)

def lossMintNet (s : ContractState) (strat tok : Address) (pending gross pendingFees : Uint256) : Uint256 :=
  stopMintNetValue gross
    ((updateAccountingState sdEpoch (stopLossMintFundingState s strat pending pendingFees gross) strat tok).readSlot
      IdleCDOEpochVariant.unclaimedFees.slot)

theorem lossCashTail_lastInterest (s : ContractState) (strat tok : Address)
    (apr pending pendingFees gross loss : Uint256) (hne : s.thisAddress ≠ strat) :
    (stopLossCashTailState s strat tok apr pending pendingFees gross loss).readSlot
      IdleCDOEpochVariant.lastEpochInterest.slot = lossCashNet s strat tok pending gross pendingFees := by
  unfold stopLossCashTailState stopLossCashAccountingFinishState stopLossCashFinishState lossCashNet
  rw [lossFinal_lastInterest _ _ _ _ (by rw [finish_this, cashAccounting_this, lossCashFunding_this]; exact hne)]
  apply stopFinishWithDepositState_lastInterest
  rw [cashAccounting_this, lossCashFunding_this]
  exact hne

theorem lossMintTail_lastInterest (s : ContractState) (strat tok aa : Address)
    (apr pending pendingFees gross loss : Uint256) (hne : s.thisAddress ≠ strat) (hna : s.thisAddress ≠ aa) :
    (stopLossMintTailState s strat tok aa apr pending pendingFees gross loss).readSlot
      IdleCDOEpochVariant.lastEpochInterest.slot = lossMintNet s strat tok pending gross pendingFees := by
  have hk := keep_stopMintAccounting (stopLossMintFundingState s strat pending pendingFees gross) strat tok aa
    (by rw [lossMintFunding_this]; exact hna)
  unfold stopLossMintTailState stopLossMintAccountingFinishState stopLossMintFinishState lossMintNet
  rw [lossFinal_lastInterest _ _ _ _ (by rw [finish_this, hk.this_eq, lossMintFunding_this]; exact hne)]
  apply stopFinishWithDepositState_lastInterest
  rw [hk.this_eq, lossMintFunding_this]
  exact hne

/-- The loss path retains the committed gross interest channel while
allocating pending/active principal losses separately. Forced accounting
preserves the recorded net-interest slot. -/
theorem stopEpoch_loss_cash_interest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopLossCashPullReady ctx s strat tok loss)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      lossCashNet (stopPullState (stopNormalCashPrefixState s strat tok) strat
        (stopLossCashPullAmount s strat tok loss)) strat tok
        (stopLossPreviewValue (stopNormalCashPrefixState s strat tok) strat tok loss).1
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
  have hj := stopEpoch_loss_cash_success href hI hST hC hUT hP hM hReady h
  rw [stopJrnl_readSlot hj]
  unfold stopLossCashState stopLossPulledCashState
  dsimp only
  apply lossCashTail_lastInterest
  change (stopNormalCashPrefixState s strat tok).thisAddress ≠ strat
  rw [(keep_stopNormalCashPrefix hI).this_eq]
  exact hI.base.this_ne_strat

/-- The loss path retains the committed gross interest channel while
allocating pending/active principal losses separately. Forced accounting
preserves the recorded net-interest slot. -/
theorem stopEpoch_loss_minted_interest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopLossMintPullReady ctx s strat tok loss)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      lossMintNet (stopPullState (stopNormalCashPrefixState s strat tok) strat
        (stopLossMintPullAmount s strat tok loss)) strat tok
        (stopLossPreviewValue (stopNormalCashPrefixState s strat tok) strat tok loss).1
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
  have hj := stopEpoch_loss_minted_success href hI hST hC hUT hP hM hReady h
  rw [stopJrnl_readSlot hj]
  unfold stopLossMintState stopLossPulledMintState
  dsimp only
  apply lossMintTail_lastInterest
  · change (stopNormalCashPrefixState s strat tok).thisAddress ≠ strat
    rw [(keep_stopNormalCashPrefix hI).this_eq]
    exact hI.base.this_ne_strat
  · change (stopNormalCashPrefixState s strat tok).thisAddress ≠ aa
    rw [(keep_stopNormalCashPrefix hI).this_eq]
    exact hI.this_ne_aa

theorem received_expectedInterest (s : ContractState) (strat tok aa bb : Address) (amount : Uint256)
    (hw : CdoWired strat tok aa bb s) :
    (ddReceived s strat tok amount).readSlot expectedEpochInterestSlot = s.readSlot expectedEpochInterestSlot := by
  rw [readSlot_eq_sw, ddReceived_slot]
  apply prelude_frame hw
  · simp [OwnAlias]
  · trivial
  · simp [AccW]; decide
  · simp [SkimW]

/-- Signed *word-model* deposit adjustment. On successful generated runs the
checked producer has already succeeded; the expression preserves the merged
summary's word arithmetic and the duration/division order in `ddInterest`. -/
def depositDelta (s : ContractState) (strat tok : Address) (amount : Uint256) : Int :=
  if amount == 0 then 0 else
    ((EVM.Uint256.add (s.readSlot expectedEpochInterestSlot)
      (ddInterest (ddReceived s strat tok amount) strat amount s.blockTimestamp)).val : Int) -
      (s.readSlot expectedEpochInterestSlot).val

/-- Certificates of actual generated mid-epoch executions. The write-off
observation/reconciliation fields are conclusions supplied by
`writeOffDeposit_interest`, rather than environmental assumptions. G28 applies
to the request constructor: it covers successful generated requests only. -/
inductive InterestStep (ctx : Contracts.ExecutableCallContext) (strat tok aa bb : Address) :
    ContractState → ContractState → Int → Prop where
  | deposit {s t : ContractState} {amount : Uint256} {tr : Address} {v : Uint256}
      (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
      (hkey : s.readAddrSlot keyringSlot = zeroAddress)
      (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
      InterestStep ctx strat tok aa bb s t (depositDelta s strat tok amount)
  | request {s t : ContractState} {amount : Uint256} {tr : Address} {v : Uint256}
      (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
      (hkey : s.readAddrSlot keyringSlot = zeroAddress)
      (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
      InterestStep ctx strat tok aa bb s t 0
  | writeoff {s t u v : ContractState} {amount und interest : Uint256} {tr : Address} {diff : Int256}
      (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
      (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t)
      (hcalc : IdleCDOEpochVariant._calcInterestWithdrawRequest ctx und tr u = .success (interest, diff) v)
      (hslots : u.readSlot expectedEpochInterestSlot = s.readSlot expectedEpochInterestSlot ∧
        u.readSlot IdleCDOEpochVariant.epochDuration.slot = s.readSlot IdleCDOEpochVariant.epochDuration.slot ∧
        u.readSlot IdleCDOEpochVariant.bufferPeriod.slot = s.readSlot IdleCDOEpochVariant.bufferPeriod.slot)
      (hdecrease : (t.readSlot expectedEpochInterestSlot).val + writeOffInterest u interest diff =
        (s.readSlot expectedEpochInterestSlot).val) :
      InterestStep ctx strat tok aa bb s t (-(writeOffInterest u interest diff : Int))

theorem writeoff_step {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) :
    ∃ u interest diff, InterestStep ctx strat tok aa bb s t (-(writeOffInterest u interest diff : Int)) := by
  obtain ⟨u, und, interest, diff, v, he, hd, hb, hc, hsub⟩ := writeOffDeposit_interest href hw h
  exact ⟨u, interest, diff, InterestStep.writeoff href hw h hc ⟨he, hd, hb⟩ hsub⟩

theorem interestStep_sound {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {delta : Int} (h : InterestStep ctx strat tok aa bb s t delta) :
    ((t.readSlot expectedEpochInterestSlot).val : Int) = (s.readSlot expectedEpochInterestSlot).val + delta := by
  cases h with
  | deposit href hw hkey h =>
    have he := depositDuringEpoch_expectedEpochInterest href hw hkey h
    rw [received_expectedInterest _ _ _ _ _ _ hw] at he
    rw [he]
    unfold depositDelta
    split <;> simp_all
  | request href hw hkey h =>
    rw [cdo_requestWithdraw_expectedEpochInterest href hw hkey h]
    omega
  | writeoff href hw h hc hs hd => omega

/-- Finite sequences of the permitted generated mid-epoch actions. Each
transition carries its own wiring/refinement facts and actual success. -/
inductive InterestTrace (ctx : Contracts.ExecutableCallContext) (strat tok aa bb : Address) :
    ContractState → ContractState → Int → Prop where
  | nil (s : ContractState) : InterestTrace ctx strat tok aa bb s s 0
  | cons {s u t : ContractState} {d rest : Int}
      (step : InterestStep ctx strat tok aa bb s u d)
      (tail : InterestTrace ctx strat tok aa bb u t rest) :
      InterestTrace ctx strat tok aa bb s t (d + rest)

theorem interestTrace_sound {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {delta : Int} (h : InterestTrace ctx strat tok aa bb s t delta) :
    ((t.readSlot expectedEpochInterestSlot).val : Int) = (s.readSlot expectedEpochInterestSlot).val + delta := by
  induction h with
  | nil => omega
  | cons step tail ih => have hs := interestStep_sound step; omega

/-- Instantiates the independent predicate on a generated start followed by
any certified finite adjustment trace. Subtracting the observed mid-epoch
adjustments from the stop pre-state recovers exactly the start commitment;
requests contribute zero to this commitment and affect the next-start channel. -/
theorem start_trace_correctEpochInterest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s started stopping : ContractState} {delta : Int}
    (hne_s : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hne_t : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot)
    (hts : s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hw : StepsStrategy.StratWired s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot))
    (hstart : IdleCDOEpochVariant.startEpoch ctx s = .success () started)
    (htrace : InterestTrace ctx strat tok aa bb started stopping delta) :
    ∃ u nav u', Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue ctx u = .success nav u' ∧
      ParetoCreditVault.Audit.Spec.CorrectEpochInterest
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val (Interest1.strategyApr s).val
        (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val (Interest1.adjustmentOf s)
        (((stopping.readSlot expectedEpochInterestSlot).val : Int) - delta).toNat
        (Interest1.adjustmentOf started) := by
  obtain ⟨u, nav, u', hu, hv, hs⟩ := Interest1Start.startEpoch_expectedEpochInterest
    s started ctx hne_s hne_t hts hpb hw hstart
  have ht := interestTrace_sound htrace
  have he : (((stopping.readSlot expectedEpochInterestSlot).val : Int) - delta).toNat =
      (started.readSlot expectedEpochInterestSlot).val := by
    have ht' : ((stopping.readSlot expectedEpochInterestSlot).val : Int) - delta =
        (started.readSlot expectedEpochInterestSlot).val := by omega
    rw [ht']; simp
  rw [he]
  exact ⟨u, nav, u', hu, hv, hs⟩

/-- Generated start, permitted adjustment trace, and normal cash stop
compose with the independent specification and the exact fee-adjusted credit. -/
theorem start_trace_cash_settlement {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s started stopping settled : ContractState} {delta : Int} {apr : Uint256}
    (hne_s : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hne_t : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot)
    (hts : s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hw : StepsStrategy.StratWired s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot))
    (hstart : IdleCDOEpochVariant.startEpoch ctx s = .success () started)
    (htrace : InterestTrace ctx strat tok aa bb started stopping delta)
    (href : RefinesPareto ctx stopping.thisAddress strat tok) (hI : StopInv strat tok aa stopping)
    (hST : stopping.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok stopping strat IdleCreditVault.idleCDO.slot = stopping.thisAddress)
    (hUT : strat ≠ stratTok stopping strat IdleCreditVault.underlyingToken.slot)
    (hP : stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : stopping.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopNormalCashPullReady ctx stopping strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 stopping = .success () settled) :
    ∃ u nav u', Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue ctx u = .success nav u' ∧
      ParetoCreditVault.Audit.Spec.CorrectEpochInterest
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val (Interest1.strategyApr s).val
        (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val (Interest1.adjustmentOf s)
        (((stopping.readSlot expectedEpochInterestSlot).val : Int) - delta).toNat
        (Interest1.adjustmentOf started) ∧
    settled.readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      cashNet (stopPullState (stopNormalCashPrefixState stopping strat tok) strat
        (EVM.Uint256.add (stopping.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
          (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))))
        strat tok (stopping.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
        (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
  obtain ⟨u, nav, u', hu, hv, hs⟩ := start_trace_correctEpochInterest
    hne_s hne_t hts hpb hw hstart htrace
  exact ⟨u, nav, u', hu, hv, hs, stopEpoch_cash_interest href hI hST hC hUT hP hM hReady h⟩

/-- Generated start, permitted adjustment trace, and normal minted stop
compose with the independent specification and the exact fee-adjusted credit. -/
theorem start_trace_minted_settlement {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s started stopping settled : ContractState} {delta : Int} {apr : Uint256}
    (hne_s : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hne_t : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot)
    (hts : s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hw : StepsStrategy.StratWired s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot))
    (hstart : IdleCDOEpochVariant.startEpoch ctx s = .success () started)
    (htrace : InterestTrace ctx strat tok aa bb started stopping delta)
    (href : RefinesPareto ctx stopping.thisAddress strat tok) (hI : StopInv strat tok aa stopping)
    (hST : stopping.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok stopping strat IdleCreditVault.idleCDO.slot = stopping.thisAddress)
    (hUT : strat ≠ stratTok stopping strat IdleCreditVault.underlyingToken.slot)
    (hP : stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : stopping.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopNormalMintPullReady ctx stopping strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 0 stopping = .success () settled) :
    ∃ u nav u', Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue ctx u = .success nav u' ∧
      ParetoCreditVault.Audit.Spec.CorrectEpochInterest
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val (Interest1.strategyApr s).val
        (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val (Interest1.adjustmentOf s)
        (((stopping.readSlot expectedEpochInterestSlot).val : Int) - delta).toNat
        (Interest1.adjustmentOf started) ∧
    settled.readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      mintNet (stopPullState (stopNormalCashPrefixState stopping strat tok) strat
        (EVM.Uint256.add 0 (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))))
        strat tok (stopping.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
        (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
  obtain ⟨u, nav, u', hu, hv, hs⟩ := start_trace_correctEpochInterest
    hne_s hne_t hts hpb hw hstart htrace
  exact ⟨u, nav, u', hu, hv, hs, stopEpoch_minted_interest href hI hST hC hUT hP hM hReady h⟩

/-- Cash fees split at the source rounding point. Both transfer amounts are
explicit, and the owner's amount is the remainder after the receiver share. -/
theorem cash_fee_split {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {fees : Uint256} {s t : ContractState} (hI : StopInv strat tok aa s)
    (h : IdleCDOEpochVariant._transferFeeUnderlyings ctx fees s = .success () t) :
    Jrnl (underlyingsToState
      (underlyingsToState s (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot)
        (EVM.Uint256.div (EVM.Uint256.mul fees (s.readSlot IdleCDOEpochVariant.feeSplit.slot))
          IdleCDOEpochVariant.FULL_ALLOC))
      (s.readAddrSlot IdleCDOEpochVariant._owner.slot)
      (EVM.Uint256.sub fees (stopFeeReceiverValue s fees))) t := by
  exact stopTransferFee_success hI h

/-- Minted-mode fees use the same underlying-value split, converted separately
to AA shares at the current generated price; share rounding is retained in
`mintAtPriceState`, and these are not underlying cash transfers. -/
theorem minted_fee_split {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {fees : Uint256} {s t : ContractState} (hI : StopInv strat tok aa s)
    (h : stopMintFeePayment ctx fees s = .success () t) :
    Jrnl (if fees != 0 then
      let first := stopMintReceiverState s (stopFeeReceiverValue s fees)
        (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa
      let second := mintAtPriceState first (EVM.Uint256.sub fees (stopFeeReceiverValue s fees))
        (s.readAddrSlot IdleCDOEpochVariant._owner.slot) aa
      updateSplitState second (aaRatioInstant second)
      else s) t := by
  exact stopMintFeePayment_success hI h

theorem closeFlags_sentinel (s : ContractState) :
    (stopCloseFlagsState s).readSlot IdleCDOEpochVariant.epochDuration.slot = 0 ∧
    (stopCloseFlagsState s).readSlot IdleCDOEpochVariant.epochEndDate.slot = 0 ∧
    (stopCloseFlagsState s).readSlot IdleCDOEpochVariant.disableInstantWithdraw.slot = 1 ∧
    (stopCloseFlagsState s).readSlot IdleCDOEpochVariant.expectedEpochInterest.slot = 0 := by
  unfold stopCloseFlagsState
  dsimp only
  split
  all_goals
    constructor
    · rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_same]
    constructor
    · exact ContractState.readSlot_writeSlot_same _ _ _
    constructor
    · repeat' first
      | rw [ContractState.readSlot_writeSlot_same]
      | rw [ContractState.readSlot_writeSlot_other _ (by decide)]
    · repeat' first
      | rw [ContractState.readSlot_writeSlot_same]
      | rw [ContractState.readSlot_writeSlot_other _ (by decide)]

theorem stopEpoch_close_sentinel {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hReady : StopClosePullReady ctx s strat tok)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 1 0 s = .success () t) :
    t.readSlot IdleCDOEpochVariant.epochDuration.slot = 0 ∧
    t.readSlot IdleCDOEpochVariant.epochEndDate.slot = 0 ∧
    t.readSlot IdleCDOEpochVariant.disableInstantWithdraw.slot = 1 ∧
    t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot = 0 := by
  have hj := stopEpoch_close_success href hI hST hC hUT hP hReady h
  simp only [stopJrnl_readSlot hj]
  change (stopCloseFlagsState _).readSlot IdleCDOEpochVariant.epochDuration.slot = 0 ∧ _
  exact closeFlags_sentinel _

end ParetoCreditVault.Audit.Verity.Source.Interest1Stop
