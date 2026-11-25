import ParetoCreditVault.Audit.Verity.Source.BackingDefs
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStopBoundary

namespace ParetoCreditVault.Audit.Verity.Source.BackingStop

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open Cdo BackingDefs

theorem accrue_pending_retained {ctx : Contracts.ExecutableCallContext} {s t : ContractState}
    (h : IdleCDOCreditVault._accrueManagementFee ctx s = .success () t) :
    unclaimedFeesOf s ≤ unclaimedFeesOf t ∧
      pendingMgmtFeesOf t = pendingMgmtFeesOf s + (unclaimedFeesOf t - unclaimedFeesOf s) := by
  obtain ⟨f, p, x, y, _, rfl, hx, hp⟩ := Price1Proof.accrue_shape ctx s t h
  simpa (disch := decide) only [unclaimedFeesOf, pendingMgmtFeesOf, Price1.unclaimedFeesOf,
    Price1.pendingManagementFeesOf, ContractState.readSlot_writeSlot_other,
    ContractState.readSlot_writeSlot_same] using (And.intro hx hp)

theorem accrueManagementFee_backing {ctx : Contracts.ExecutableCallContext} {s t : ContractState}
    (hb : BackingInv s) (h : IdleCDOCreditVault._accrueManagementFee ctx s = .success () t) :
    BackingInv t := by
  obtain ⟨hmono, hpend⟩ := accrue_pending_retained h
  have hfees := hb.fees_le
  have hle : pendingMgmtFeesOf t ≤ unclaimedFeesOf t := by omega
  have hgap : unclaimedFeesOf t - pendingMgmtFeesOf t = unclaimedFeesOf s - pendingMgmtFeesOf s := by
    omega
  obtain ⟨f, p, x, y, hf, rfl, _, _⟩ := Price1Proof.accrue_shape ctx s t h
  have hfr := Price1Proof.frame_readSlot hf
  have hfa := Price1Proof.frame_readAddrSlot hf
  have hfs := Price1Proof.supplyOf_frame hf
  have hfw : f.storageWords = s.storageWords := by obtain ⟨c, r, rfl⟩ := hf; rfl
  have hft : f.thisAddress = s.thisAddress := by obtain ⟨c, r, rfl⟩ := hf; rfl
  refine ⟨hle, ?_, ?_, ?_, ?_⟩
  · rw [hgap]
    simpa (disch := decide) only [navAAOf, navBBOf, ContractState.readSlot_writeSlot_other,
      stratBalOf, Price1Proof.readAddrSlot_writeSlot', ContractState.storageWords_writeSlot,
      ContractState.thisAddress_writeSlot, hfr, hfa, hfw, hft,
      beq_iff_eq, reduceCtorEq, if_false] using hb.backing
  · simpa (disch := decide) only [SupplyZeroImpliesNavZero, Price1Proof.readAddrSlot_writeSlot',
      Price1Proof.supplyOf_writeSlot, navAAOf, navBBOf, ContractState.readSlot_writeSlot_other,
      hfr, hfa, hfs] using hb.supplyZero
  · simpa only [Price1Proof.readAddrSlot_writeSlot', ContractState.thisAddress_writeSlot, hfa, hft]
      using hb.feeReceiver_ne
  · simpa only [Price1Proof.readAddrSlot_writeSlot', ContractState.thisAddress_writeSlot, hfa, hft]
      using hb.owner_ne

section
open Steps StepsCdo Invariant

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem handleBorrowerDefault_this_frame {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {funds : Uint256}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (h : IdleCDOEpochVariant._handleBorrowerDefault ctx funds s = .success () t) :
    t.thisAddress = s.thisAddress := by
  simp only [IdleCDOEpochVariant._handleBorrowerDefault] at h
  peel u q1 h1
  have hq1 := setStorage_inv h1
  subst q1
  peel pb q2 h2
  obtain ⟨rfl, rfl⟩ := getStorage_inv h2
  have hp : (s.writeSlot IdleCDOEpochVariant.defaulted.slot 1).readSlot
      IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by
    rw [ContractState.readSlot_writeSlot_other _ (by decide +kernel)]
    exact hpb
  rw [hp] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false, pure_bind_c,
    IdleCDOEpochVariant.paused, IdleCDOEpochVariant._pause, IdleCDOEpochVariant._msgSender] at h
  vrun
  all_goals try have hPause := (Interest1Start.pause_inv hs).2
  all_goals simp_all [ContractState.writeSlot, withEvent, withCallsRd, mapState]

theorem handleBorrowerDefault_backing {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {funds : Uint256}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0) (hb : BackingInv s)
    (h : IdleCDOEpochVariant._handleBorrowerDefault ctx funds s = .success () t) :
    BackingInv t ∧ pendingMgmtFeesOf t = pendingMgmtFeesOf s := by
  have hthis := handleBorrowerDefault_this_frame hpb h
  have hw := handleBorrowerDefault_world_frame hpb h
  have haddr (n : Nat) : t.readAddrSlot n = s.readAddrSlot n := by
    change wordToAddress _ = wordToAddress _
    rw [hw (.addr n) (by simp)]
  have huf : unclaimedFeesOf t = unclaimedFeesOf s :=
    congrArg (fun w : Uint256 => w.val) (hw (.slot IdleCDOCreditVault.unclaimedFees.slot) (by decide +kernel))
  have hpm : pendingMgmtFeesOf t = pendingMgmtFeesOf s :=
    congrArg (fun w : Uint256 => w.val) (hw (.slot IdleCDOCreditVault.pendingManagementFees.slot) (by decide +kernel))
  have ha : navAAOf t = navAAOf s :=
    congrArg (fun w : Uint256 => w.val) (hw (.slot IdleCDOCreditVault.lastNAVAA.slot) (by decide +kernel))
  have hbb : navBBOf t = navBBOf s :=
    congrArg (fun w : Uint256 => w.val) (hw (.slot IdleCDOCreditVault.lastNAVBB.slot) (by decide +kernel))
  have hbal : stratBalOf t = stratBalOf s := by
    unfold stratBalOf
    rw [haddr, hthis]
    exact congrArg (fun w : Uint256 => w.val)
      (hw (.scoped (s.readAddrSlot IdleCDOCreditVault.strategyToken.slot).toNat (.map 101 s.thisAddress))
        (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;> cases he))
  have hsupply (a : Address) : Price1Proof.supplyOf t a = Price1Proof.supplyOf s a := by
    simp only [Price1Proof.supplyOf, hthis]
    by_cases he : s.thisAddress = a
    · rw [if_pos he, if_pos he]
      exact hw (.slot Tokens.IdleCDOTranche._totalSupply.slot) (by decide +kernel)
    · rw [if_neg he, if_neg he]
      exact hw (.contractSlot a.toNat Tokens.IdleCDOTranche._totalSupply.slot)
        (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> cases hk)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hpm⟩
  · rw [hpm, huf]; exact hb.fees_le
  · rw [ha, hbb, huf, hpm, hbal]; exact hb.backing
  · unfold SupplyZeroImpliesNavZero
    simp only [haddr, hsupply, ha, hbb]
    exact hb.supplyZero
  · rw [haddr, hthis]; exact hb.feeReceiver_ne
  · rw [haddr, hthis]; exact hb.owner_ne

theorem reverted_pull_backing {ctx : Contracts.ExecutableCallContext}
    {s t attempted : ContractState} {reason : String}
    {amountToPullFromBorrower pendingWithdraws toPull : Uint256} {funded : Unit → Contract Unit}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0) (hb : BackingInv s)
    (hr : (IdleCDOEpochVariant.getFundsFromBorrower ctx toPull).selfCall s = .revert reason attempted)
    (h : (IdleCDOEpochVariant.getFundsFromBorrower ctx toPull).selfCall.tryWith funded
      (fun _ => do
        let requested ← Verity.Stdlib.Math.AddPanic.addPanic amountToPullFromBorrower pendingWithdraws
        IdleCDOEpochVariant._handleBorrowerDefault ctx requested) s = .success () t) :
    BackingInv t ∧ pendingMgmtFeesOf t = pendingMgmtFeesOf s := by
  rcases tryWith_success.mp h with ⟨_, _, hok, _⟩ | ⟨_, _, _, hc⟩
  · rw [hr] at hok
    cases hok
  · have hc' : (Verity.Stdlib.Math.AddPanic.addPanic amountToPullFromBorrower pendingWithdraws >>=
        fun requested => IdleCDOEpochVariant._handleBorrowerDefault ctx requested) s =
        .success () t := hc
    obtain ⟨requested, q, hadd, hc2⟩ := bindM_success.mp hc'
    obtain ⟨_, rfl⟩ := addU_success.mp hadd
    exact handleBorrowerDefault_backing hpb hb hc2

end

def performanceFee (interest management rate : Nat) : Nat :=
  (interest - management) * rate / 100000

theorem performanceFee_success {interest management paid : Uint256} {s t : ContractState}
    (h : IdleCDOEpochVariant._performanceFee interest management s = .success paid t) :
    paid.val = performanceFee interest.val management.val
      (s.readSlot IdleCDOEpochVariant.fee.slot).val ∧ t = s := by
  unfold IdleCDOEpochVariant._performanceFee at h
  try dsimp only at h
  split at h
  · obtain ⟨diff, s₁, hd, h1⟩ := bindM_success.mp h
    obtain ⟨hd', rfl⟩ := subU_success.mp hd
    obtain ⟨rate, s₂, hr, h2⟩ := bindM_success.mp h1
    obtain ⟨rfl, rfl⟩ := getStorage_inv hr
    obtain ⟨prod, s₃, hp, h3⟩ := bindM_success.mp h2
    obtain ⟨hp', rfl⟩ := mulU_success.mp hp
    obtain ⟨q, s₄, hq, h4⟩ := bindM_success.mp h3
    obtain ⟨hq', rfl⟩ := divU_success.mp hq
    obtain ⟨rfl, rfl⟩ := pure_success.mp h4
    refine ⟨?_, rfl⟩
    rw [(safeDivU_some hq').2, (safeMulU_some hp').1, (safeSubU_some hd').2] <;> rfl
  · rename_i hn
    obtain ⟨e, et⟩ := pure_success.mp h
    have hle : interest.val ≤ management.val := by
      simpa only [decide_eq_true_eq, Core.Uint256.lt_def, not_lt] using hn
    rw [← e]
    exact ⟨by simp [performanceFee, Nat.sub_eq_zero_of_le hle], et.symm⟩

def stopBookedFees (gross withdrawal unclaimed opening rate : Nat) : Nat :=
  unclaimed + performanceFee (gross - withdrawal) (unclaimed - opening) rate

theorem cash_settle_backing (gross withdrawal unclaimed opening rate balance nav saved : Nat)
    (hread : nav + stopBookedFees gross withdrawal unclaimed opening rate =
      balance + (gross - withdrawal)) (hsaved : saved ≤ nav) :
    let active := gross - withdrawal
    let fees := stopBookedFees gross withdrawal unclaimed opening rate
    let paid := min fees active
    saved + (fees - paid) ≤ balance + (active - paid) := by
  dsimp only
  have hf := Nat.min_le_left (stopBookedFees gross withdrawal unclaimed opening rate)
    (gross - withdrawal)
  have ha := Nat.min_le_right (stopBookedFees gross withdrawal unclaimed opening rate)
    (gross - withdrawal)
  omega

theorem mint_settle_backing (gross withdrawal unclaimed opening rate balance nav saved receiver : Nat)
    (hread : nav + (stopBookedFees gross withdrawal unclaimed opening rate + withdrawal) = balance)
    (hsaved : saved ≤ nav)
    (hreceiver : receiver ≤ stopBookedFees gross withdrawal unclaimed opening rate + withdrawal) :
    let fees := stopBookedFees gross withdrawal unclaimed opening rate + withdrawal
    saved + receiver + (fees - receiver) ≤ balance := by
  dsimp only
  omega

end ParetoCreditVault.Audit.Verity.Source.BackingStop
