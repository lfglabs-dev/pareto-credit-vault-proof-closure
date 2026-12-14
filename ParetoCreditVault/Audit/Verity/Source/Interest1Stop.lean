import ParetoCreditVault.Audit.Verity.Source.Pending
import ParetoCreditVault.Audit.Verity.Source.KeyringRequest
import ParetoCreditVault.Audit.Verity.Source.FeeFloorShardDeposit
import ParetoCreditVault.Audit.Verity.Source.FeeFloorShardA
import ParetoCreditVault.Audit.Verity.Source.Interest1StopSpec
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

set_option Elab.async false

/-! M5: stop-side interest reconciliation, using merged generated-step summaries. -/
namespace ParetoCreditVault.Audit.Verity.Source.Interest1Stop
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem performanceFee_success {s t : ContractState} {interest management paid : Uint256}
    (h : IdleCDOEpochVariant._performanceFee interest management s = .success paid t) :
    t = s ∧ paid.val = (interest.val - management.val) *
      (s.readSlot IdleCDOEpochVariant.fee.slot).val / IdleCDOEpochVariant.FULL_ALLOC.val := by
  unfold IdleCDOEpochVariant._performanceFee at h
  split at h
  · peel diff s1 hd
    obtain ⟨qd, rfl⟩ := subU_success.mp hd
    peel rate s2 hr
    obtain ⟨rfl, rfl⟩ := getStorage_inv hr
    peel prod s3 hp
    obtain ⟨qp, rfl⟩ := mulU_success.mp hp
    peel value s4 hv
    obtain ⟨qv, rfl⟩ := divU_success.mp hv
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    exact ⟨rfl, by rw [(safeDivU_some qv).2, (safeMulU_some qp).1, (safeSubU_some qd).2]⟩
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    have hle : interest.val ≤ management.val := by simpa [Core.Uint256.lt_def] using hn
    simp [Nat.sub_eq_zero_of_le hle]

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
  rw [stopPerfChargeState_thisAddress, stopCashPayState, transferFee_this]
  rfl

/-- Gross is the committed interest channel; pending withdrawal principal is absent
from the net-interest formula. Pending fees are paid separately in cash mode. -/
def cashNet (s : ContractState) (strat tok : Address) (gross pendingFees : Uint256) : Uint256 :=
  stopCashNetValue gross pendingFees
    (stopCashFees (stopCashFundingState s strat pendingFees gross) strat tok gross pendingFees)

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

/-- A nonzero, positive-APR multi-tranche closing epoch (`isBBDepositEnabled = 1`
from `Witness.cdoBase`): principal 1e6, committed interest 1e6, zero fees, and a
funded/approved borrower. Under `4b5b4a5b90`, the two-unit override succeeds
only on multi-tranche vaults when `_newApr = currentApr`. -/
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
  match (IdleCDOEpochVariant._stopEpoch Witness.ctx 100000000000000000000 2 0).run interest2State with
  | .success _ t => t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot == 2 &&
      t.readSlot IdleCDOEpochVariant.isEpochRunning.slot == 0 &&
      t.readSlot IdleCDOEpochVariant.defaulted.slot == 0
  | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem interest2Check_true : interest2Check = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem interest2_stopInv : StopInv Witness.strat Witness.tok Witness.aa interest2State := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem interest2_pull_ready : StopOverrideCashPullReady Witness.ctx interest2State Witness.strat Witness.tok 2 := by
  intro e c r
  obtain ⟨v, u, h⟩ := Witness.ok_of_okB
    (r := Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower Witness.ctx
      (EVM.Uint256.add 2 (interest2State.storageWords (.contractSlot Witness.strat.toNat IdleCreditVault.pendingWithdraws.slot))))
      (withJ (stopOverridePrefixState interest2State Witness.strat Witness.tok 2) e c r)) (by rfl)
  cases v
  exact ⟨u, h⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
/-- CE-INTEREST-2: NAV comes from generated getContractValue on the actual
pre-state, not an independently chosen literal. The pre-state satisfies the
stop invariant, faithful-link refinement, and A-M3b2-4 non-default readiness.
Under `4b5b4a5b90`, the multi-tranche override (`isBBDepositEnabled = 1`) with
`_newApr = currentApr = 10^20` and `_interest = 2` still succeeds and records
`lastEpochInterest = 2 < expectedEpochInterest`. -/
theorem interest2_override_refuted :
    ∃ nav u t, IdleCDOEpochVariant.getContractValue Witness.ctx interest2State = .success nav u ∧
      IdleCDOEpochVariant._stopEpoch Witness.ctx 100000000000000000000 2 0 interest2State = .success () t ∧
      ParetoCreditVault.Audit.Spec.CorrectEpochInterest
        (interest2State.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val
        (Interest1.strategyApr interest2State).val (interest2State.readSlot epochDurationSlot).val
        (Interest1.adjustmentOf interest2State)
        (interest2State.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val 0 ∧
      StopInv Witness.strat Witness.tok Witness.aa interest2State ∧
      RefinesPareto Witness.ctx interest2State.thisAddress Witness.strat Witness.tok ∧
      StopOverrideCashPullReady Witness.ctx interest2State Witness.strat Witness.tok 2 ∧
      (Interest1.strategyApr interest2State).val > 0 ∧
      t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot = 2 ∧
      (t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot).val <
        (interest2State.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val ∧
      t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
  have hc := interest2Check_true
  cases hr : (IdleCDOEpochVariant._stopEpoch Witness.ctx 100000000000000000000 2 0).run interest2State with
  | success v t =>
    simp only [interest2Check, hr, Bool.and_eq_true, beq_iff_eq] at hc
    have hnavok : Witness.okB (IdleCDOEpochVariant.getContractValue Witness.ctx interest2State) = true := by decide +kernel
    obtain ⟨nav, u, hn⟩ := Witness.ok_of_okB hnavok
    have hnv : nav.val = 1000000 := by
      have hread : (match IdleCDOEpochVariant.getContractValue Witness.ctx interest2State with
        | .success n _ => n.val == 1000000 | .revert _ _ => false) = true := by decide +kernel
      simpa [hn] using hread
    refine ⟨nav, u, t, hn, run_success_iff.mp hr, ?_, interest2_stopInv,
      pareto_refines Witness.cdo Witness.strat Witness.tok, interest2_pull_ready,
      ?_, hc.1.1, ?_, hc.2⟩
    · rw [hnv]; constructor <;> decide +kernel
    · decide +kernel
    · rw [hc.1.1]; decide +kernel
  | «revert» msg t => simp [interest2Check, hr] at hc

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
/-- Under `4b5b4a5b90`, the old CE-INTEREST-2 call (`_newApr = 0`) reverts on
`interest2State` (`_newApr != currentApr`), and on a single-tranche fixed-rate
vault (`isBBDepositEnabled = 0`) overriding below `expectedEpochInterest` reverts
even when `_newApr = currentApr`. -/
theorem interest2_single_tranche_reverts :
    Witness.okB ((IdleCDOEpochVariant._stopEpoch Witness.ctx 0 2 0).run interest2State) = false ∧
    Witness.okB ((IdleCDOEpochVariant._stopEpoch Witness.ctx 100000000000000000000 2 0).run
      (interest2State.writeSlot IdleCDOEpochVariant.isBBDepositEnabled.slot 0)) = false := by
  decide +kernel

/-- The close sentinel adds recalled strategy principal to the pull, then removes
it from gross interest. Word-level cancellation holds even before success bounds. -/
theorem closeGross_excludes_principal (s : ContractState) (strat tok : Address) :
    stopCloseGross s strat tok = s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot := by
  rfl

/-- Summary of the previously unsummarized generated L936 write-off. The
observation state `u` is reached by the generated tranche conversion; its
expected-interest and period slots equal the pre-state's. Successful checked
subtraction gives an exact natural-number reconciliation, without word wrap. -/
theorem writeOffDeposit_interest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) :
    ∃ U u und,
      Jrnl (epochPrelude s strat tok) U ∧
      IdleCDOEpochVariant._trancheToUnderlyings amount tr U = .success und u ∧
      RefinesPareto ctx u.thisAddress strat tok ∧ CdoWired strat tok aa bb u ∧
      u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot =
        s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot ∧
      u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot =
        s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot ∧
      u.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot =
        s.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot ∧
      (t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val =
        writeOffPostExpected u und ∧
      ((s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val ≤
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val →
        (t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val +
          writeOffInterest u und =
          (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val) := by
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
  peel a S hskim
  have hjS := skim_success (href_of_keep href hk1) hw1 hskim
  have hskimobs : Jrnl (skimState s tok) S := by
    obtain ⟨e, c, r, he⟩ := hj1.exists'
    rw [he, skimState_withJ] at hjS
    exact hjS.of_withJ
  have hkS : AddrKeep s1 S := (keep_underlyingsTo s1 _ _ (by
    change s1.thisAddress.toNat ≠ (s1.readAddrSlot 207).toNat
    rw [hw1.tok_eq]; exact natne hw1.ne_tok)).of_jrnl hjS
  have hwS := hw1.of_keep hkS
  peel acc U hacc
  obtain ⟨-, -, hjU⟩ := epochUpdateAccounting_success
    (href_of_keep href (hk1.trans hkS)) hwS.ne_strat hwS.ne_tok
    hwS.strat_ne_tok hwS.stratTok_eq hwS.tok_eq hacc
  have hobs : Jrnl (epochPrelude s strat tok) U := by
    obtain ⟨e, c, r, he⟩ := hskimobs.exists'
    rw [he, updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hjU
    exact hjU.of_withJ
  have hkU : AddrKeep S U := (keep_updateAccounting sdEpoch keep_sdEpoch S strat tok).of_jrnl hjU
  have hwU := hwS.of_keep hkU
  peel und u hconv
  have hjconv := frame_jrnl (trancheToUnderlyings_value hconv).2
  have hku := (AddrKeep.refl U).of_jrnl hjconv
  have hwu := hwU.of_keep hku
  have huslots (n : Nat) (hn : ¬ AccW (.slot n)) : u.readSlot n = s.readSlot n := by
    rw [stopJrnl_readSlot hjconv, stopJrnl_readSlot hobs, readSlot_eq_sw]
    exact prelude_frame hw (.slot n) (by simp [OwnAlias]) trivial hn (by simp [SkimW])
  have hE := huslots IdleCDOEpochVariant.expectedEpochInterest.slot (by simp [AccW]; decide)
  have hF := huslots IdleCDOEpochVariant.pendingWithdrawFees.slot (by simp [AccW]; decide)
  have hO := huslots IdleCDOEpochVariant.openingUnclaimedFees.slot (by simp [AccW]; decide)
  have hneTru : u.thisAddress ≠ tr := by
    rw [hku.this_eq, hkU.this_eq, hkS.this_eq]; exact hneTr1
  refine ⟨U, u, und, hobs, hconv,
    href_of_keep href (hk1.trans (hkS.trans (hkU.trans hku))), hwu, hE, hF, hO, ?_⟩
  suffices ht : (t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val =
      writeOffPostExpected u und by
    refine ⟨ht, ?_⟩
    intro hle
    rw [ht, ← hE]
    rw [← hE, ← hF] at hle
    unfold writeOffPostExpected writeOffInterest
    dsimp only
    split <;> simp only [Nat.min_def] <;> split <;> omega
  peel expected s6 hexpected
  obtain ⟨ee, es6⟩ := getStorage_inv hexpected
  subst s6; subst expected
  peel floor s7 hfloor
  obtain ⟨ef, es7⟩ := getStorage_inv hfloor
  subst s7; subst floor
  have hziff : und = 0 ↔ und.val = 0 :=
    ⟨fun e => congrArg Core.Uint256.val e, fun e => Core.Uint256.ext e⟩
  dsimp only at h
  split at h
  on_goal 1 =>
    rename_i hz
    peelu
    have hoffvalue : (0 : Uint256).val = writeOffRawInterest u und := by
      have hz' : und.val = 0 ∨ (u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val ≤
          (u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val := by
        simpa only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Core.Uint256.le_def,
          hziff] using hz
      simp only [writeOffRawInterest, hz', ↓reduceIte, Core.Uint256.val_zero]
    generalize hoff : (0 : Uint256) = off at h hoffvalue
  on_goal 2 =>
    rename_i hn
    peel active z1 hactive
    obtain ⟨hsactive, ez1⟩ := subU_success.mp hactive; subst z1
    peel prod z2 hprod
    obtain ⟨hsprod, ez2⟩ := mulU_success.mp hprod; subst z2
    peel navA z3 hnavA
    obtain ⟨enavA, ez3⟩ := getStorage_inv hnavA; subst z3; subst navA
    peel navB z4 hnavB
    obtain ⟨enavB, ez4⟩ := getStorage_inv hnavB; subst z4; subst navB
    peel sum z5 hsum
    obtain ⟨hssum, ez5⟩ := addU_success.mp hsum; subst z5
    peel fees z6 hfees
    obtain ⟨efees, ez6⟩ := getStorage_inv hfees; subst z6; subst fees
    peel total z7 htotal
    obtain ⟨hstotal, ez7⟩ := addU_success.mp htotal; subst z7
    peel opening z8 hopening
    obtain ⟨eopening, ez8⟩ := getStorage_inv hopening; subst z8; subst opening
    peel base z9 hbase
    obtain ⟨hsbase, ez9⟩ := subU_success.mp hbase; subst z9
    peel off z10 hi
    obtain ⟨hsi, ez10⟩ := divU_success.mp hi; subst z10
    peelu
    have hoffvalue : off.val = writeOffRawInterest u und := by
      obtain ⟨-, ei⟩ := safeDivU_some hsi
      obtain ⟨-, eb⟩ := safeSubU_some hsbase
      obtain ⟨et, -⟩ := safeAddU_some hstotal
      obtain ⟨es, -⟩ := safeAddU_some hssum
      obtain ⟨ep, -⟩ := safeMulU_some hsprod
      obtain ⟨-, ea⟩ := safeSubU_some hsactive
      have hn' : ¬ (und.val = 0 ∨ (u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val ≤
          (u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val) := by
        simpa only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Core.Uint256.le_def,
          hziff] using hn
      rw [ei, eb, et, es, ep, ea]
      simp only [writeOffRawInterest, writeOffBase, hn', ↓reduceIte]
  all_goals
   try dsimp only at h
   peel a w hops
   have hjw := withdrawOps_success hneTru hops
   have hwnestrat : w.thisAddress ≠ strat := by
    rw [((AddrKeep.refl (withdrawOpsState u tr amount und)).of_jrnl hjw).this_eq]
    simp only [withdrawOpsState, burnSharesState, updateSplitState]
    split <;> split <;> exact hwu.ne_strat
   peel st w1 hst
   obtain ⟨est, ew1⟩ := getStorageAddr_inv hst; subst w1
   have hstval : st = strat := by
    rw [est]
    have ha := withdrawOps_frame u tr amount und (.addr IdleCDOEpochVariant.strategy.slot)
      (by simp [OwnAlias]) trivial (by simp)
    change wordToAddress _ = strat
    rw [((AddrKeep.refl (withdrawOpsState u tr amount und)).of_jrnl hjw).keys (.addr _) trivial, ha]
    exact hwu.strat_eq
   rw [hstval] at h
   peel a z hburn
   cases a
   try dsimp only at h
   split at h
   · rename_i he
     obtain rfl := setStorage_inv h
     rw [ContractState.readSlot_writeSlot_same]
     simp only [writeOffPostExpected, Core.Uint256.le_def] at he ⊢
     simp only [he, true_or, ↓reduceIte]
   · rename_i he
     peel rem z1 hrem
     obtain ⟨hsrem, ez1⟩ := subU_success.mp hrem; subst z1
     obtain ⟨-, erem⟩ := safeSubU_some hsrem
     try dsimp only at h
     split at h
     · rename_i hi
       obtain rfl := setStorage_inv h
       rw [ContractState.readSlot_writeSlot_same]
       simp only [Core.Uint256.le_def, erem, hoffvalue] at hi
       simp only [writeOffPostExpected, hi, or_true, ↓reduceIte]
     · rename_i hi
       peel next z2 hnext
       obtain ⟨hsnext, ez2⟩ := subU_success.mp hnext; subst z2
       obtain ⟨-, enext⟩ := safeSubU_some hsnext
       obtain rfl := setStorage_inv h
       rw [ContractState.readSlot_writeSlot_same, enext, hoffvalue]
       simp only [Core.Uint256.le_def, erem, hoffvalue] at hi he
       simp only [writeOffPostExpected, he, hi, false_or, ↓reduceIte]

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
    (stopCashFees (stopCloseFundingState s strat pendingFees borrowed gross) strat tok gross pendingFees)

theorem closeTail_lastInterest (s : ContractState) (strat tok : Address)
    (apr pendingFees borrowed gross : Uint256) (hne : s.thisAddress ≠ strat) :
    (stopCloseTailState s strat tok apr pendingFees borrowed gross).readSlot
      IdleCDOEpochVariant.lastEpochInterest.slot = closeNet s strat tok gross pendingFees borrowed := by
  unfold stopCloseTailState closeNet
  apply closeFinish_lastInterest
  unfold stopCloseSettlementState stopCashAccountingState
  dsimp only [ContractState.writeSlot]
  rw [transferFee_this, (keep_updateAccounting sdEpoch keep_sdEpoch _ strat tok).this_eq]
  unfold stopCloseFundingState
  rw [stopPerfChargeState_thisAddress, underlyingTo_this, stopCashPayState, transferFee_this]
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
    (stopLossCashFundingState s strat pending pendingFees gross).thisAddress = s.thisAddress := by
  unfold stopLossCashFundingState
  rw [stopPerfChargeState_thisAddress, stopLossCashPayState, transferFee_this]
  rfl

theorem lossMintFunding_this (s : ContractState) (strat : Address) (pending pendingFees gross : Uint256) :
    (stopLossMintFundingState s strat pending pendingFees gross).thisAddress = s.thisAddress := by
  unfold stopLossMintFundingState stopMintInterestState
  dsimp only
  split <;> rfl

def lossCashNet (s : ContractState) (strat tok : Address) (pending gross pendingFees : Uint256) : Uint256 :=
  stopCashNetValue gross pendingFees
    (stopCashFees (stopLossCashFundingState s strat pending pendingFees gross) strat tok gross pendingFees)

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

/-- On the registered-loss path (`loss ≠ 0`), `_stopEpoch` resolves active
epoch interest via `lossExpectedInterestValue s` (`expectedEpochInterest` on
single-tranche fixed-rate vaults; `pendingWithdrawFees` otherwise), leaving
`lastEpochInterest` determined by `lossCashNet`. -/
theorem stopEpoch_loss_cash_interest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (hReady : StopLossCashPullReady ctx s strat tok loss)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      lossCashNet (stopPullState (stopLossCashPrefixState s strat tok) strat
        (stopLossCashPullAmount s strat tok loss)) strat tok
        (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).1
        (lossExpectedInterestValue s)
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
  have hj := stopEpoch_loss_cash_success href hI hST hC hUT hP hM hL hReady h
  rw [stopJrnl_readSlot hj]
  unfold stopLossCashState stopLossPulledCashState
  dsimp only
  apply lossCashTail_lastInterest
  change (stopLossCashPrefixState s strat tok).thisAddress ≠ strat
  rw [(keep_stopLossCashPrefix hI).this_eq]
  exact hI.base.this_ne_strat

/-- On the registered-loss minted path (`loss ≠ 0`), `_stopEpoch` resolves active
epoch interest via `lossExpectedInterestValue s` (`expectedEpochInterest` on
single-tranche fixed-rate vaults; `pendingWithdrawFees` otherwise), leaving
`lastEpochInterest` determined by `lossMintNet`. -/
theorem stopEpoch_loss_minted_interest {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (hReady : StopLossMintPullReady ctx s strat tok loss)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    t.readSlot IdleCDOEpochVariant.lastEpochInterest.slot =
      lossMintNet (stopPullState (stopLossCashPrefixState s strat tok) strat
        (stopLossMintPullAmount s strat tok loss)) strat tok
        (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).1
        (lossExpectedInterestValue s)
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
  have hj := stopEpoch_loss_minted_success href hI hST hC hUT hP hM hL hReady h
  rw [stopJrnl_readSlot hj]
  unfold stopLossMintState stopLossPulledMintState
  dsimp only
  apply lossMintTail_lastInterest
  · change (stopLossCashPrefixState s strat tok).thisAddress ≠ strat
    rw [(keep_stopLossCashPrefix hI).this_eq]
    exact hI.base.this_ne_strat
  · change (stopLossCashPrefixState s strat tok).thisAddress ≠ aa
    rw [(keep_stopLossCashPrefix hI).this_eq]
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


open ParetoCreditVault.Audit

/-- Explicit arithmetic domain for the Nat specification. These are numeric
bounds, never an assumed agreement with a generated interest expression. -/
structure InterestMathBounds (amount apr duration buffer remaining : Nat) : Prop where
  mulApr : amount * (apr / 100) < Core.Uint256.modulus
  mulDuration : amount * (apr / 100) * duration < Core.Uint256.modulus
  period : duration + buffer < Core.Uint256.modulus
  periodPos : 0 < duration + buffer
  remainingBuffer : remaining + buffer < Core.Uint256.modulus
  scaled : Spec.Units.calcInterestWithApr amount apr duration * (remaining + buffer) < Core.Uint256.modulus

theorem word_div_nat (a b : Uint256) :
    (EVM.Uint256.div a b).val = a.val / b.val := by
  by_cases hz : b.val = 0
  · simp [EVM.Uint256.div, Core.Uint256.div, hz]
  · exact Interest1.div_val a b hz

theorem calcValue_spec (X : ContractState) (amount apr : Uint256)
    (h1 : amount.val * (apr.val / 100) < Core.Uint256.modulus)
    (h2 : amount.val * (apr.val / 100) * (X.readSlot epochDurationSlot).val < Core.Uint256.modulus) :
    (calcInterestWithAprValue X amount apr).val =
      Spec.Units.calcInterestWithApr amount.val apr.val (X.readSlot epochDurationSlot).val := by
  unfold calcInterestWithAprValue
  rw [word_div_nat]
  have hd : (EVM.Uint256.div apr 100).val = apr.val / 100 := by rw [word_div_nat]; rfl
  have hmul : (EVM.Uint256.mul amount (EVM.Uint256.div apr 100)).val = amount.val * (apr.val / 100) := by
    change (amount * EVM.Uint256.div apr 100).val = _
    rw [Core.Uint256.mul_eq_of_lt (by rw [hd]; exact h1), hd]
  rw [show (EVM.Uint256.mul (EVM.Uint256.mul amount (EVM.Uint256.div apr 100))
      (X.readSlot epochDurationSlot)).val = amount.val * (apr.val / 100) * (X.readSlot epochDurationSlot).val from by
    change ((EVM.Uint256.mul amount (EVM.Uint256.div apr 100)) * X.readSlot epochDurationSlot).val = _
    rw [Core.Uint256.mul_eq_of_lt (by rw [hmul]; exact h2), hmul]]
  rfl

def depositSpec (s : ContractState) (strat tok : Address) (amount : Uint256) : Nat :=
  let X := ddReceived s strat tok amount
  Interest1StopSpec.depositEpochInterest amount.val (strategyAprValue X strat).val
    (X.readSlot epochDurationSlot).val (X.readSlot bufferPeriodSlot).val
    ((X.readSlot epochEndDateSlot).val - s.blockTimestamp.val)

def DepositMath (s : ContractState) (strat tok : Address) (amount : Uint256) : Prop :=
  let X := ddReceived s strat tok amount
  amount ≠ 0 →
    s.blockTimestamp.val ≤ (X.readSlot epochEndDateSlot).val ∧
    InterestMathBounds amount.val (strategyAprValue X strat).val
      (X.readSlot epochDurationSlot).val (X.readSlot bufferPeriodSlot).val
      ((X.readSlot epochEndDateSlot).val - s.blockTimestamp.val) ∧
    (s.readSlot expectedEpochInterestSlot).val + depositSpec s strat tok amount < Core.Uint256.modulus

theorem ddInterest_spec (s : ContractState) (strat tok : Address) (amount : Uint256)
    (ht : s.blockTimestamp.val ≤ ((ddReceived s strat tok amount).readSlot epochEndDateSlot).val)
    (hb : InterestMathBounds amount.val (strategyAprValue (ddReceived s strat tok amount) strat).val
      ((ddReceived s strat tok amount).readSlot epochDurationSlot).val
      ((ddReceived s strat tok amount).readSlot bufferPeriodSlot).val
      (((ddReceived s strat tok amount).readSlot epochEndDateSlot).val - s.blockTimestamp.val)) :
    (ddInterest (ddReceived s strat tok amount) strat amount s.blockTimestamp).val = depositSpec s strat tok amount := by
  let X := ddReceived s strat tok amount
  have hr : (ddRemaining X s.blockTimestamp).val = (X.readSlot epochEndDateSlot).val - s.blockTimestamp.val :=
    Core.Uint256.sub_eq_of_le ht
  have hn : (EVM.Uint256.add (ddRemaining X s.blockTimestamp) (X.readSlot bufferPeriodSlot)).val =
      (X.readSlot epochEndDateSlot).val - s.blockTimestamp.val + (X.readSlot bufferPeriodSlot).val := by
    change (ddRemaining X s.blockTimestamp + X.readSlot bufferPeriodSlot).val = _
    rw [Core.Uint256.add_eq_of_lt (by rw [hr]; exact hb.remainingBuffer), hr]
  have hp : (EVM.Uint256.add (X.readSlot epochDurationSlot) (X.readSlot bufferPeriodSlot)).val =
      (X.readSlot epochDurationSlot).val + (X.readSlot bufferPeriodSlot).val := Core.Uint256.add_eq_of_lt hb.period
  have hc := calcValue_spec X amount (strategyAprValue X strat) hb.mulApr hb.mulDuration
  unfold ddInterest
  rw [word_div_nat]
  change (EVM.Uint256.mul (calcInterestWithAprValue X amount (strategyAprValue X strat))
    (EVM.Uint256.add (ddRemaining X s.blockTimestamp) (X.readSlot bufferPeriodSlot))).val /
    (EVM.Uint256.add (X.readSlot epochDurationSlot) (X.readSlot bufferPeriodSlot)).val = _
  rw [show (EVM.Uint256.mul (calcInterestWithAprValue X amount (strategyAprValue X strat))
      (EVM.Uint256.add (ddRemaining X s.blockTimestamp) (X.readSlot bufferPeriodSlot))).val =
      Spec.Units.calcInterestWithApr amount.val (strategyAprValue X strat).val (X.readSlot epochDurationSlot).val *
        ((X.readSlot epochEndDateSlot).val - s.blockTimestamp.val + (X.readSlot bufferPeriodSlot).val) from by
    change (_ * _ : Uint256).val = _
    rw [Core.Uint256.mul_eq_of_lt (by rw [hc, hn]; exact hb.scaled), hc, hn], hp]
  rfl

/-- The helper's split adjustment cancels in two's-complement word arithmetic;
no assumption about a desired write-off delta is used. -/
theorem withdraw_sum_cancel (u : ContractState) (strat : Address) (amount : Uint256) (tr : Address)
    (hd : u.readSlot epochDurationSlot ≠ 0) (ha : strategyUnscaledAprValue u strat ≠ 0) :
    toUint256 (Core.Int256.add (toInt256 (withdrawInterestValue u strat amount tr))
      (withdrawInterestDiff u strat amount tr)) =
    EVM.Uint256.div (EVM.Uint256.mul
      (calcInterestWithAprValue u amount (strategyAprValue u strat)) (u.readSlot epochDurationSlot))
      (EVM.Uint256.add (u.readSlot epochDurationSlot) (u.readSlot bufferPeriodSlot)) := by
  unfold withdrawInterestDiff
  have hcond : (u.readSlot epochDurationSlot == 0 || strategyUnscaledAprValue u strat == 0) = false := by
    rw [beq_eq_false_iff_ne.mpr hd, beq_eq_false_iff_ne.mpr ha]
    rfl
  rw [hcond, if_neg (by decide)]
  change (_ + (_ - _) : Uint256) = _
  rw [Core.Uint256.add_comm, Core.Uint256.sub_add_cancel_left]
  rfl

def writeoffSpec (u : ContractState) (_strat : Address) (und : Uint256) : Nat :=
  writeOffInterest u und

def WriteoffMath (u : ContractState) (_strat : Address) (_und : Uint256) : Prop :=
  (u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val ≤ (u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val

theorem writeOffInterest_spec {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {u : ContractState} {und : Uint256} {_tr : Address}
    (_href : RefinesPareto ctx u.thisAddress strat tok) (_hw : CdoWired strat tok aa bb u)
    (_hb : WriteoffMath u strat und) : writeOffInterest u und = writeoffSpec u strat und := by
  rfl

/-- Write-off amount is the actual saved-price tranche conversion at the
generated post-skim checkpoint, before calculating independent interest. -/
def writeoffPreSpec (s : ContractState) (strat tok : Address) (amount : Uint256) (tr : Address) : Nat :=
  writeOffInterest (epochPrelude s strat tok) (trancheToUnderlyingsValue (epochPrelude s strat tok) amount tr)

/-- Every successful generated write-off has the independent delta determined
by its actual input/checkpoint. No reconciliation certificate is assumed. -/
theorem writeOffDeposit_spec {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t)
    (math : WriteoffMath (skimState s tok) strat (trancheToUnderlyingsValue (skimState s tok) amount tr)) :
    (t.readSlot expectedEpochInterestSlot).val + writeoffPreSpec s strat tok amount tr =
      (s.readSlot expectedEpochInterestSlot).val := by
  obtain ⟨U, u, und, hobs, hc, hru, hwu, hE, hF, -, -, hd⟩ :=
    writeOffDeposit_interest href hw h
  obtain ⟨hund, hf⟩ := trancheToUnderlyings_value hc
  obtain ⟨e1, c1, r1, hU⟩ := hobs.exists'
  obtain ⟨e2, c2, r2, hu⟩ := (frame_jrnl hf).exists'
  have hmath : (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val ≤
      (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val := by
    unfold WriteoffMath at math
    unfold skimState at math
    simp only [readSlot_eq_sw] at math
    rw [underlyingsTo_frame s _ _ (.slot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (by simp [OwnAlias]) trivial (by simp),
      underlyingsTo_frame s _ _ (.slot IdleCDOEpochVariant.expectedEpochInterest.slot)
      (by simp [OwnAlias]) trivial (by simp)] at math
    exact math
  have hd := hd hmath
  have hs : writeOffInterest u und = writeoffPreSpec s strat tok amount tr := by
    rw [hu, hund, hU]
    unfold writeoffPreSpec
    simp only [trancheToUnderlyingsValue_withJ]
    unfold writeOffInterest writeOffRawInterest writeOffBase
    simp only [withJ_readSlot]
  rw [hs] at hd
  exact hd

/-- Every successful generated write-off requires `isEpochRunning ≠ 0`. -/
theorem writeOffDeposit_running {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState}
    (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) :
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
  unfold IdleCDOEpochVariant.writeOffDeposit at h
  peel b s1 hb
  have hj1 := (borrower_value hw.ne_strat hw.strat_eq hb).2
  peel snd s2 hsnd
  obtain ⟨rfl, es⟩ := msgSender_inv hsnd; subst s2
  peel running s3 hr
  obtain ⟨rfl, er⟩ := getStorage_inv hr; subst s3
  peel a s4 ha
  obtain ⟨hcond, -⟩ := checkNotAllowed_success ha
  rw [← stopJrnl_readSlot hj1]
  intro hz
  simp [hz] at hcond

/-- Every successful generated write-off has the independent delta determined
by its actual input/checkpoint under `FeeFloorInv`. -/
theorem writeOffDeposit_spec_of_feeFloor {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hff : FeeFloorInv s)
    (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) :
    (t.readSlot expectedEpochInterestSlot).val + writeoffPreSpec s strat tok amount tr =
      (s.readSlot expectedEpochInterestSlot).val := by
  have hrun := writeOffDeposit_running hw h
  have hle := (hff hrun).2.2
  have hmath : WriteoffMath (skimState s tok) strat (trancheToUnderlyingsValue (skimState s tok) amount tr) := by
    unfold WriteoffMath skimState
    simp only [readSlot_eq_sw]
    rw [underlyingsTo_frame s _ _ (.slot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (by simp [OwnAlias]) trivial (by simp),
      underlyingsTo_frame s _ _ (.slot IdleCDOEpochVariant.expectedEpochInterest.slot)
      (by simp [OwnAlias]) trivial (by simp)]
    exact hle
  exact writeOffDeposit_spec href hw h hmath

theorem requestWithdraw_not_requestW_isEpochRunning {strat tok tr : Address} {s : ContractState} :
    ¬ RequestW s strat tok tr (.slot IdleCDOEpochVariant.isEpochRunning.slot) := by
  simp [RequestW, AccW, SkimW, BurnW, StratReqW,
    IdleCDOEpochVariant.isEpochRunning,
    unclaimedFeesSlot, latestHarvestBlockSlot, lastNAVAASlot, lastNAVBBSlot,
    priceAASlot, priceBBSlot, pausedSlot, allowBBWithdrawRequestSlot,
    skipDefaultCheckSlot, pendingManagementFeesSlot,
    trancheAPRSplitRatioSlot, pendingWithdrawFeesSlot, adjustmentSlot]
  decide

theorem withdrawAllowed_false_of_both_zero {s : ContractState} {tr : Address}
    (haa : s.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot = 0)
    (hbb : s.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0) :
    ¬ withdrawAllowed s tr := by
  unfold withdrawAllowed
  split <;> [exact fun h => h haa; exact fun h => h hbb]

theorem epochPrelude_allowBB_zero {strat tok : Address} {s : ContractState}
    (hbb0 : s.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0) :
    (epochPrelude s strat tok).readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0 := by
  unfold epochPrelude updateAccountingState
  dsimp only
  rw [readSlot_eq_sw,
    ContractState.storageWords_writeSlot, if_neg (by simp; decide),
    ContractState.storageWords_writeSlot, if_neg (by simp; decide)]
  split
  · unfold sdEpoch
    rw [ContractState.storageWords_writeSlot, if_neg (by simp; decide),
      ContractState.storageWords_writeSlot]
    simp
  · unfold uaNavState
    rw [ContractState.storageWords_writeSlot, if_neg (by simp; decide),
      ContractState.storageWords_writeSlot, if_neg (by simp; decide),
      ContractState.storageWords_writeSlot, if_neg (by simp; decide),
      ← readSlot_eq_sw,
      uaFeeState_readSlot _ _ _ _ (by decide) (by decide) (by decide)]
    unfold skimState
    rw [readSlot_eq_sw,
      underlyingsTo_frame s _ _ _ (by simp [OwnAlias]) (by simp [WfKey]) (by simp),
      ← readSlot_eq_sw]
    exact hbb0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem writeOffDeposit_frame_slots {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) :
    t.readSlot IdleCDOEpochVariant.isEpochRunning.slot =
      s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ∧
    t.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot =
      s.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot ∧
    t.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot =
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot ∧
    (s.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0 →
      t.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0) := by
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
  peel a S hskim
  have hjS := skim_success (href_of_keep href hk1) hw1 hskim
  have hskimobs : Jrnl (skimState s tok) S := by
    obtain ⟨e, c, r, he⟩ := hj1.exists'
    rw [he, skimState_withJ] at hjS
    exact hjS.of_withJ
  have hkS : AddrKeep s1 S := (keep_underlyingsTo s1 _ _ (by
    change s1.thisAddress.toNat ≠ (s1.readAddrSlot 207).toNat
    rw [hw1.tok_eq]; exact natne hw1.ne_tok)).of_jrnl hjS
  have hwS := hw1.of_keep hkS
  peel acc U hacc
  obtain ⟨-, -, hjU⟩ := epochUpdateAccounting_success
    (href_of_keep href (hk1.trans hkS)) hwS.ne_strat hwS.ne_tok
    hwS.strat_ne_tok hwS.stratTok_eq hwS.tok_eq hacc
  have hobs : Jrnl (epochPrelude s strat tok) U := by
    obtain ⟨e, c, r, he⟩ := hskimobs.exists'
    rw [he, updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hjU
    exact hjU.of_withJ
  have hkU : AddrKeep S U := (keep_updateAccounting sdEpoch keep_sdEpoch S strat tok).of_jrnl hjU
  have hwU := hwS.of_keep hkU
  peel und u hconv
  have hjconv := frame_jrnl (trancheToUnderlyings_value hconv).2
  have hku := (AddrKeep.refl U).of_jrnl hjconv
  have hwu := hwU.of_keep hku
  have huslots (n : Nat) (hn : ¬ AccW (.slot n)) : u.readSlot n = s.readSlot n := by
    rw [stopJrnl_readSlot hjconv, stopJrnl_readSlot hobs, readSlot_eq_sw]
    exact prelude_frame hw (.slot n) (by simp [OwnAlias]) trivial hn (by simp [SkimW])
  have hu_run := huslots IdleCDOEpochVariant.isEpochRunning.slot (by simp [AccW]; decide)
  have hu_aa := huslots IdleCDOEpochVariant.allowAAWithdrawRequest.slot (by simp [AccW]; decide)
  have hu_pf := huslots IdleCDOEpochVariant.pendingWithdrawFees.slot (by simp [AccW]; decide)
  have hu_bb (hbb0 : s.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0) :
      u.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0 := by
    rw [stopJrnl_readSlot hjconv, stopJrnl_readSlot hobs]
    exact epochPrelude_allowBB_zero hbb0
  have hneTru : u.thisAddress ≠ tr := by
    rw [hku.this_eq, hkU.this_eq, hkS.this_eq]; exact hneTr1
  peel expected s6 hexpected
  obtain ⟨ee, es6⟩ := getStorage_inv hexpected
  subst s6; subst expected
  peel floor s7 hfloor
  obtain ⟨ef, es7⟩ := getStorage_inv hfloor
  subst s7; subst floor
  dsimp only at h
  split at h
  on_goal 1 =>
    rename_i hz
    peelu
  on_goal 2 =>
    rename_i hcond
    peel active z1 hactive
    obtain ⟨-, ez1⟩ := subU_success.mp hactive; subst z1
    peel prod z2 hprod
    obtain ⟨-, ez2⟩ := mulU_success.mp hprod; subst z2
    peel navA z3 hnavA
    obtain ⟨-, ez3⟩ := getStorage_inv hnavA; subst z3
    peel navB z4 hnavB
    obtain ⟨-, ez4⟩ := getStorage_inv hnavB; subst z4
    peel sum z5 hsum
    obtain ⟨-, ez5⟩ := addU_success.mp hsum; subst z5
    peel fees z6 hfees
    obtain ⟨-, ez6⟩ := getStorage_inv hfees; subst z6
    peel total z7 htotal
    obtain ⟨-, ez7⟩ := addU_success.mp htotal; subst z7
    peel opening z8 hopening
    obtain ⟨-, ez8⟩ := getStorage_inv hopening; subst z8
    peel base z9 hbase
    obtain ⟨-, ez9⟩ := subU_success.mp hbase; subst z9
    peel off z10 hi
    obtain ⟨-, ez10⟩ := divU_success.mp hi; subst z10
    peelu
  all_goals
    peel a w hops
    have hjw := withdrawOps_success hneTru hops
    have hwslot (n : Nat)
        (hn : ¬ (StorageKey.slot n = .contractSlot tr.toNat 2 ∨
          StorageKey.slot n = .scoped tr.toNat (.map 0 u.sender) ∨
          StorageKey.slot n = .slot lastNAVAASlot ∨
          StorageKey.slot n = .slot lastNAVBBSlot ∨
          StorageKey.slot n = .slot trancheAPRSplitRatioSlot)) :
        w.readSlot n = u.readSlot n := by
      rw [stopJrnl_readSlot hjw]
      exact withdrawOps_frame u tr amount und (.slot n) (by simp [OwnAlias]) trivial hn
    have hwnestrat : w.thisAddress ≠ strat := by
      rw [((AddrKeep.refl (withdrawOpsState u tr amount und)).of_jrnl hjw).this_eq]
      simp only [withdrawOpsState, burnSharesState, updateSplitState]
      split <;> split <;> exact hwu.ne_strat
    peel st w1 hst
    obtain ⟨est, ew1⟩ := getStorageAddr_inv hst; subst w1
    have hstval : st = strat := by
      rw [est]
      have ha := withdrawOps_frame u tr amount und (.addr IdleCDOEpochVariant.strategy.slot)
        (by simp [OwnAlias]) trivial (by simp)
      change wordToAddress _ = strat
      rw [((AddrKeep.refl (withdrawOpsState u tr amount und)).of_jrnl hjw).keys (.addr _) trivial, ha]
      exact hwu.strat_eq
    rw [hstval] at h
    peel a z hburn
    cases a
    have hjz := stopLossBurn_success hwnestrat hburn
    have hzslot (n : Nat) : z.readSlot n = w.readSlot n := by
      rw [stopJrnl_readSlot hjz]
      unfold stopLossBurnState
      apply hopEffect_readSlot (natne hwnestrat)
      exact ClaimCore.ownWorld_trans (ownWorld_mapState _ _ _ _) (ownWorld_writeSlot _ _ _)
    have htail (v : Uint256) :
        (z.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot v).readSlot
          IdleCDOEpochVariant.isEpochRunning.slot =
          s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ∧
        (z.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot v).readSlot
          IdleCDOEpochVariant.allowAAWithdrawRequest.slot =
          s.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot ∧
        (z.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot v).readSlot
          IdleCDOEpochVariant.pendingWithdrawFees.slot =
          s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot ∧
        (s.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0 →
          (z.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot v).readSlot
            IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ContractState.readSlot_writeSlot_other _ (by decide),
          hzslot, hwslot _ (by simp [lastNAVAASlot, lastNAVBBSlot, trancheAPRSplitRatioSlot,
            IdleCDOEpochVariant.isEpochRunning]; decide), hu_run]
      · rw [ContractState.readSlot_writeSlot_other _ (by decide),
          hzslot, hwslot _ (by simp [lastNAVAASlot, lastNAVBBSlot, trancheAPRSplitRatioSlot,
            IdleCDOEpochVariant.allowAAWithdrawRequest]; decide), hu_aa]
      · rw [ContractState.readSlot_writeSlot_other _ (by decide),
          hzslot, hwslot _ (by simp [lastNAVAASlot, lastNAVBBSlot, trancheAPRSplitRatioSlot,
            IdleCDOEpochVariant.pendingWithdrawFees]; decide), hu_pf]
      · intro hbb0
        rw [ContractState.readSlot_writeSlot_other _ (by decide),
          hzslot, hwslot _ (by simp [lastNAVAASlot, lastNAVBBSlot, trancheAPRSplitRatioSlot,
            IdleCDOEpochVariant.allowBBWithdrawRequest]; decide), hu_bb hbb0]
    split at h
    · obtain rfl := setStorage_inv h
      exact htail _
    · peel rem z1 hrem
      obtain ⟨-, ez1⟩ := subU_success.mp hrem; subst z1
      split at h
      · obtain rfl := setStorage_inv h
        exact htail _
      · peel next z2 hnext
        obtain ⟨-, ez2⟩ := subU_success.mp hnext; subst z2
        obtain rfl := setStorage_inv h
        exact htail _

theorem _root_.ParetoCreditVault.Audit.Verity.Source.feeFloorRequest_proved : Pending.FeeFloorRequest := by
  constructor
  · intro ctx strat tok aa bb amount tr s t v href hw hkey hff h hrun_t
    obtain ⟨-, hwa, -, -, -⟩ := Steps.cdo_requestWithdraw_success href hw hkey h
    have hrun_eq : t.readSlot IdleCDOEpochVariant.isEpochRunning.slot =
        s.readSlot IdleCDOEpochVariant.isEpochRunning.slot := by
      rw [readSlot_eq_sw, readSlot_eq_sw]
      exact Steps.cdo_requestWithdraw_frame href hw hkey h
        (.slot IdleCDOEpochVariant.isEpochRunning.slot)
        (by simp [OwnAlias]) (by simp [WfKey])
        requestWithdraw_not_requestW_isEpochRunning
    have hrun_s : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
      rw [← hrun_eq]; exact hrun_t
    obtain ⟨haa_s, hbb_s, -⟩ := hff hrun_s
    exact False.elim (withdrawAllowed_false_of_both_zero haa_s hbb_s hwa)
  · intro ctx allowed fails strat tok aa bb amount tr s t v href hw hff h hrun_t
    obtain ⟨-, -, hwa, -, -, -⟩ := Keyring.cdo_requestWithdraw_success ctx allowed fails href hw h
    have hrun_eq : t.readSlot IdleCDOEpochVariant.isEpochRunning.slot =
        s.readSlot IdleCDOEpochVariant.isEpochRunning.slot := by
      rw [readSlot_eq_sw, readSlot_eq_sw]
      exact Keyring.cdo_requestWithdraw_frame ctx allowed fails href hw h
        (.slot IdleCDOEpochVariant.isEpochRunning.slot)
        (by simp [OwnAlias]) (by simp [WfKey])
        requestWithdraw_not_requestW_isEpochRunning
    have hrun_s : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
      rw [← hrun_eq]; exact hrun_t
    obtain ⟨haa_s, hbb_s, -⟩ := hff hrun_s
    exact False.elim (withdrawAllowed_false_of_both_zero haa_s hbb_s hwa)

theorem _root_.ParetoCreditVault.Audit.Verity.Source.feeFloorWriteOff_proved : Pending.FeeFloorWriteOff := by
  intro ctx strat tok aa bb amount tr s t href hw hff h hrun_t
  obtain ⟨hrun_eq, haa_eq, hpf_eq, hbb_imp⟩ := writeOffDeposit_frame_slots href hw h
  have hrun_s : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
    rw [← hrun_eq]; exact hrun_t
  obtain ⟨haa_s, hbb_s, -⟩ := hff hrun_s
  obtain ⟨-, u, und, -, -, -, -, -, hF, -, ht_val, -⟩ :=
    writeOffDeposit_interest href hw h
  refine ⟨haa_eq.trans haa_s, hbb_imp hbb_s, ?_⟩
  rw [hpf_eq, ht_val, ← hF]
  unfold writeOffPostExpected
  dsimp only
  split <;> omega

/-- Environment transition: clock and caller may change; storage, address,
and all other observations remain unchanged. -/
def tickState (s : ContractState) (now : Uint256) (caller : Address) : ContractState :=
  { s with blockTimestamp := now, sender := caller }

theorem tickState_feeFloor {s : ContractState} (now : Uint256) (caller : Address)
    (hff : FeeFloorInv s) : FeeFloorInv (tickState s now caller) := hff

def interestFrame : Frm where
  R := fun s t => t.readSlot expectedEpochInterestSlot = s.readSlot expectedEpochInterestSlot
  I := fun _ => True
  refl := fun _ => rfl
  trans := fun h1 h2 => h2.trans h1

/-- Each call supplies its own context and its pre-state sender. `restore`
covers `restoreOperations` (early return while running), and `preserve` admits
any entry point with a proved `Hoare feeFloorFrame` (preserving all five
`FeeFloorInv` slots, including `expectedEpochInterest`). Write-off no longer
takes a `WriteoffMath` premise. G28 still restricts requests to successful
generated runs. -/
inductive InterestStep (strat tok aa bb : Address) : ContractState → ContractState → Int → Prop where
  | tick {s : ContractState} (now : Uint256) (caller : Address)
      (monotone : s.blockTimestamp.val ≤ now.val) :
      InterestStep strat tok aa bb s (tickState s now caller) 0
  | deposit {ctx : Contracts.ExecutableCallContext} {s t : ContractState}
      {amount : Uint256} {tr : Address} {v : Uint256}
      (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
      (hkey : s.readAddrSlot keyringSlot = zeroAddress)
      (math : DepositMath s strat tok amount)
      (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
      InterestStep strat tok aa bb s t (depositSpec s strat tok amount : Int)
  | request {ctx : Contracts.ExecutableCallContext} {s t : ContractState}
      {amount : Uint256} {tr : Address} {v : Uint256}
      (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
      (hkey : s.readAddrSlot keyringSlot = zeroAddress)
      (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
      InterestStep strat tok aa bb s t 0
  | writeoff {ctx : Contracts.ExecutableCallContext} {s t : ContractState}
      {amount : Uint256} {tr : Address}
      (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
      (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) :
      InterestStep strat tok aa bb s t (-(writeoffPreSpec s strat tok amount tr : Int))
  | restore {s t : ContractState}
      (h : IdleCDOEpochVariant.restoreOperations s = .success () t) :
      InterestStep strat tok aa bb s t 0
  | preserve {α : Type} {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {value : α}
      (entry : Contracts.ExecutableCallContext → Contract α)
      (frame : Hoare feeFloorFrame (entry ctx))
      (h : entry ctx s = .success value t) : InterestStep strat tok aa bb s t 0

/-- The write-off constructor uses only genuine generated success and wiring,
with no `WriteoffMath` arithmetic/fee-floor premise. -/
theorem writeoff_step {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) :
    InterestStep strat tok aa bb s t (-(writeoffPreSpec s strat tok amount tr : Int)) :=
  InterestStep.writeoff href hw h

theorem interestStep_sound
    {strat tok aa bb : Address} {s t : ContractState} {delta : Int}
    (hff : FeeFloorInv s)
    (h : InterestStep strat tok aa bb s t delta) :
    FeeFloorInv t ∧
      ((t.readSlot expectedEpochInterestSlot).val : Int) = (s.readSlot expectedEpochInterestSlot).val + delta := by
  cases h with
  | tick now caller _ =>
    exact ⟨tickState_feeFloor now caller hff, rfl⟩
  | @deposit ctx s t amount tr v href hw hkey math h =>
    refine ⟨feeFloorDeposit_proved.1 href hw hkey hff h, ?_⟩
    have he := depositDuringEpoch_expectedEpochInterest href hw hkey h
    rw [received_expectedInterest _ _ _ _ _ _ hw] at he
    by_cases hz : amount = 0
    · subst amount
      simp [depositSpec, Interest1StopSpec.depositEpochInterest, Spec.Units.calcInterestWithApr] at *
      exact he
    · obtain ⟨ht, hb, ha⟩ := math hz
      rw [if_neg (by simpa using hz)] at he
      have hd := ddInterest_spec s strat tok amount ht hb
      have hadd : (EVM.Uint256.add (s.readSlot expectedEpochInterestSlot)
          (ddInterest (ddReceived s strat tok amount) strat amount s.blockTimestamp)).val =
          (s.readSlot expectedEpochInterestSlot).val + depositSpec s strat tok amount := by
        change (_ + _ : Uint256).val = _
        rw [Core.Uint256.add_eq_of_lt (by rw [hd]; exact ha), hd]
      rw [he, hadd]; omega
  | request href hw hkey h =>
    refine ⟨feeFloorRequest_proved.1 href hw hkey hff h, ?_⟩
    rw [cdo_requestWithdraw_expectedEpochInterest href hw hkey h]; omega
  | writeoff href hw h =>
    refine ⟨feeFloorWriteOff_proved href hw hff h, ?_⟩
    have hd := writeOffDeposit_spec_of_feeFloor href hw hff h
    omega
  | restore h =>
    obtain ⟨hfft, he⟩ := feeFloorRestore_proved hff h
    exact ⟨hfft, by rw [he]; omega⟩
  | preserve entry frame h =>
    obtain ⟨hfft, he⟩ := feeFloorPreserve_proved entry frame hff h
    exact ⟨hfft, by rw [he]; omega⟩

inductive InterestTrace (strat tok aa bb : Address) : ContractState → ContractState → Int → Prop where
  | nil (s : ContractState) : InterestTrace strat tok aa bb s s 0
  | cons {s u t : ContractState} {d rest : Int}
      (step : InterestStep strat tok aa bb s u d)
      (tail : InterestTrace strat tok aa bb u t rest) :
      InterestTrace strat tok aa bb s t (d + rest)

theorem interestTrace_sound
    {strat tok aa bb : Address} {s t : ContractState} {delta : Int}
    (hff : FeeFloorInv s)
    (h : InterestTrace strat tok aa bb s t delta) :
    FeeFloorInv t ∧
      ((t.readSlot expectedEpochInterestSlot).val : Int) = (s.readSlot expectedEpochInterestSlot).val + delta := by
  induction h with
  | nil => exact ⟨hff, by omega⟩
  | cons step tail ih =>
    obtain ⟨hffu, hs⟩ := interestStep_sound hff step
    obtain ⟨hfft, ht⟩ := ih hffu
    exact ⟨hfft, by omega⟩

/-- Forward specification: the stopping commitment is spec(start) plus the
sum of independently specified deltas, with no reconstructed start argument
and no `WriteoffMath` premise. -/
theorem start_trace_correctEpochInterest
    {startCtx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s started stopping : ContractState} {delta : Int}
    (hne_s : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hne_t : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot)
    (hts : s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hw : StepsStrategy.StratWired s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot))
    {strat₀ tok₀ aa₀ bb₀ : Address} (hrefS : RefinesPareto startCtx s.thisAddress strat₀ tok₀)
    (hwS : CdoWired strat₀ tok₀ aa₀ bb₀ s)
    (hstart : IdleCDOEpochVariant.startEpoch startCtx s = .success () started)
    (htrace : InterestTrace strat tok aa bb started stopping delta) :
    ∃ u nav u', Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue startCtx u = .success nav u' ∧
      ((stopping.readSlot expectedEpochInterestSlot).val : Int) =
        (Spec.startEpochExpectedInterest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
          nav.val (Interest1.strategyApr s).val (s.readSlot epochDurationSlot).val (Interest1.adjustmentOf s) : Int) + delta ∧
      Interest1.adjustmentOf started = 0 ∧
      FeeFloorInv stopping := by
  obtain ⟨u, nav, u', hu, hv, hs⟩ := Interest1Start.startEpoch_expectedEpochInterest
    s started startCtx hne_s hne_t hts hpb hw hrefS hwS hstart
  have hff0 := feeFloorStart_proved hne_s hne_t hts hpb hw hstart
  obtain ⟨hffStop, ht⟩ := interestTrace_sound hff0 htrace
  exact ⟨u, nav, u', hu, hv, by rw [ht, hs.1], hs.2, hffStop⟩

/-- Charged cash fees: pending fees plus the capped accounting fee. -/
def cashChargedFees (s : ContractState) (strat tok : Address) (gross pending : Uint256) : Nat :=
  (stopCashFees (stopCashFundingState s strat pending gross) strat tok gross pending).val + pending.val

theorem cashNet_spec (s : ContractState) (strat tok : Address) (gross pending : Uint256) :
    (cashNet s strat tok gross pending).val = gross.val - cashChargedFees s strat tok gross pending := by
  let fees := stopCashFees (stopCashFundingState s strat pending gross) strat tok gross pending
  have hf : fees.val ≤ (stopCashAvailable gross pending).val := by
    unfold fees stopCashFees
    dsimp only
    split <;> simp only [Core.Uint256.lt_def] at * <;> omega
  have hav : (stopCashAvailable gross pending).val + pending.val < Core.Uint256.modulus := by
    unfold stopCashAvailable
    split
    · change (gross - pending).val + pending.val < _
      rw [Core.Uint256.sub_eq_of_le (by simpa using Nat.le_of_lt ‹gross > pending›)]
      have hg : gross.val < Core.Uint256.modulus := gross.isLt
      simp only [Core.Uint256.lt_def] at *
      omega
    · simpa only [Core.Uint256.val_zero, Nat.zero_add] using
        (show pending.val < Core.Uint256.modulus from pending.isLt)
  have hbound : fees.val + pending.val < Core.Uint256.modulus := by omega
  have ha : (EVM.Uint256.add fees pending).val = fees.val + pending.val := Core.Uint256.add_eq_of_lt hbound
  unfold cashNet stopCashNetValue
  change (if gross > EVM.Uint256.add fees pending then EVM.Uint256.sub gross (EVM.Uint256.add fees pending) else 0).val = _
  split
  · change (gross - EVM.Uint256.add fees pending).val = _
    rw [Core.Uint256.sub_eq_of_le (by simpa using Nat.le_of_lt ‹gross > EVM.Uint256.add fees pending›), ha]; rfl
  · simp only [Core.Uint256.val_zero]
    have hn : gross.val ≤ fees.val + pending.val := by simpa only [Core.Uint256.lt_def, ha, not_lt] using ‹¬ gross > EVM.Uint256.add fees pending›
    exact (Nat.sub_eq_zero_of_le hn).symm

def mintChargedFees (s : ContractState) (strat tok : Address) (gross pending : Uint256) : Nat :=
  ((updateAccountingState sdEpoch (stopMintFundingState s strat pending gross) strat tok).readSlot
    IdleCDOEpochVariant.unclaimedFees.slot).val

theorem mintNet_spec (s : ContractState) (strat tok : Address) (gross pending : Uint256) :
    (mintNet s strat tok gross pending).val = gross.val - mintChargedFees s strat tok gross pending := by
  unfold mintNet stopMintNetValue mintChargedFees
  split
  · exact Core.Uint256.sub_eq_of_le (by simpa using Nat.le_of_lt ‹gross > _›)
  · simp only [Core.Uint256.val_zero]; simp only [Core.Uint256.lt_def] at *; omega

/-- Pairs the unchanged start predicate with the local independent formula on the ACTUAL STOP interest slot. -/
theorem start_trace_cash_settlement
    {startCtx stopCtx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s started stopping settled : ContractState} {delta : Int} {apr : Uint256}
    (hne_s : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hne_t : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot)
    (hts : s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hw : StepsStrategy.StratWired s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot))
    {strat₀ tok₀ aa₀ bb₀ : Address} (hrefS : RefinesPareto startCtx s.thisAddress strat₀ tok₀)
    (hwS : CdoWired strat₀ tok₀ aa₀ bb₀ s)
    (hstart : IdleCDOEpochVariant.startEpoch startCtx s = .success () started)
    (htrace : InterestTrace strat tok aa bb started stopping delta)
    (href : RefinesPareto stopCtx stopping.thisAddress strat tok) (hI : StopInv strat tok aa stopping)
    (hST : stopping.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok stopping strat IdleCreditVault.idleCDO.slot = stopping.thisAddress)
    (hUT : strat ≠ stratTok stopping strat IdleCreditVault.underlyingToken.slot)
    (hP : stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : stopping.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopNormalCashPullReady stopCtx stopping strat tok)
    (h : IdleCDOEpochVariant._stopEpoch stopCtx apr 0 0 stopping = .success () settled) :
    ∃ u nav u', Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue startCtx u = .success nav u' ∧
      Interest1StopSpec.CorrectEpochSettlement
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val (Interest1.strategyApr s).val
        (s.readSlot epochDurationSlot).val (Interest1.adjustmentOf s)
        (started.readSlot expectedEpochInterestSlot).val
        (settled.readSlot IdleCDOEpochVariant.lastEpochInterest.slot).val
        (Interest1.adjustmentOf started) delta (cashChargedFees (stopPullState (stopNormalCashPrefixState stopping strat tok) strat (EVM.Uint256.add (stopping.readSlot expectedEpochInterestSlot) (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok (stopping.readSlot expectedEpochInterestSlot) (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) ∧
      FeeFloorInv settled := by
  obtain ⟨u, nav, u', hu, hv, hs, hadj, hffStopping⟩ := start_trace_correctEpochInterest
    hne_s hne_t hts hpb hw hrefS hwS hstart htrace
  have he := stopEpoch_cash_interest href hI hST hC hUT hP hM hReady h
  have hff0 := feeFloorStart_proved hne_s hne_t hts hpb hw hstart
  obtain ⟨-, ht⟩ := interestTrace_sound hff0 htrace
  refine ⟨u, nav, u', hu, hv, ⟨?_, ?_⟩, feeFloorStop_proved hI h⟩
  · exact ⟨by omega, hadj⟩
  ·
    rw [he, cashNet_spec]
    change (stopping.readSlot expectedEpochInterestSlot).val - (cashChargedFees (stopPullState (stopNormalCashPrefixState stopping strat tok) strat (EVM.Uint256.add (stopping.readSlot expectedEpochInterestSlot) (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok (stopping.readSlot expectedEpochInterestSlot) (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) =
      ((Spec.startEpochExpectedInterest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
        nav.val (Interest1.strategyApr s).val (s.readSlot epochDurationSlot).val (Interest1.adjustmentOf s) : Int) +
          delta - (cashChargedFees (stopPullState (stopNormalCashPrefixState stopping strat tok) strat (EVM.Uint256.add (stopping.readSlot expectedEpochInterestSlot) (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok (stopping.readSlot expectedEpochInterestSlot) (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot))).toNat
    rw [← hs]
    omega

/-- Pairs the unchanged start predicate with the local independent formula on the ACTUAL STOP interest slot. -/
theorem start_trace_minted_settlement
    {startCtx stopCtx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s started stopping settled : ContractState} {delta : Int} {apr : Uint256}
    (hne_s : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hne_t : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot)
    (hts : s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hw : StepsStrategy.StratWired s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot))
    {strat₀ tok₀ aa₀ bb₀ : Address} (hrefS : RefinesPareto startCtx s.thisAddress strat₀ tok₀)
    (hwS : CdoWired strat₀ tok₀ aa₀ bb₀ s)
    (hstart : IdleCDOEpochVariant.startEpoch startCtx s = .success () started)
    (htrace : InterestTrace strat tok aa bb started stopping delta)
    (href : RefinesPareto stopCtx stopping.thisAddress strat tok) (hI : StopInv strat tok aa stopping)
    (hST : stopping.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok stopping strat IdleCreditVault.idleCDO.slot = stopping.thisAddress)
    (hUT : strat ≠ stratTok stopping strat IdleCreditVault.underlyingToken.slot)
    (hP : stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : stopping.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopNormalMintPullReady stopCtx stopping strat tok)
    (h : IdleCDOEpochVariant._stopEpoch stopCtx apr 0 0 stopping = .success () settled) :
    ∃ u nav u', Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue startCtx u = .success nav u' ∧
      Interest1StopSpec.CorrectEpochSettlement
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val (Interest1.strategyApr s).val
        (s.readSlot epochDurationSlot).val (Interest1.adjustmentOf s)
        (started.readSlot expectedEpochInterestSlot).val
        (settled.readSlot IdleCDOEpochVariant.lastEpochInterest.slot).val
        (Interest1.adjustmentOf started) delta (mintChargedFees (stopPullState (stopNormalCashPrefixState stopping strat tok) strat (EVM.Uint256.add 0 (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok (stopping.readSlot expectedEpochInterestSlot) (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) ∧
      FeeFloorInv settled := by
  obtain ⟨u, nav, u', hu, hv, hs, hadj, hffStopping⟩ := start_trace_correctEpochInterest
    hne_s hne_t hts hpb hw hrefS hwS hstart htrace
  have he := stopEpoch_minted_interest href hI hST hC hUT hP hM hReady h
  have hff0 := feeFloorStart_proved hne_s hne_t hts hpb hw hstart
  obtain ⟨-, ht⟩ := interestTrace_sound hff0 htrace
  refine ⟨u, nav, u', hu, hv, ⟨?_, ?_⟩, feeFloorStop_proved hI h⟩
  · exact ⟨by omega, hadj⟩
  ·
    rw [he, mintNet_spec]
    change (stopping.readSlot expectedEpochInterestSlot).val - (mintChargedFees (stopPullState (stopNormalCashPrefixState stopping strat tok) strat (EVM.Uint256.add 0 (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok (stopping.readSlot expectedEpochInterestSlot) (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) =
      ((Spec.startEpochExpectedInterest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
        nav.val (Interest1.strategyApr s).val (s.readSlot epochDurationSlot).val (Interest1.adjustmentOf s) : Int) +
          delta - (mintChargedFees (stopPullState (stopNormalCashPrefixState stopping strat tok) strat (EVM.Uint256.add 0 (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok (stopping.readSlot expectedEpochInterestSlot) (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot))).toNat
    rw [← hs]
    omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
set_option linter.unusedSimpArgs false in
/-- Journal/returndata replacement does not affect success of the generated
self-call borrower pull. Symbolic execution keeps its storage and ERC-20
branches; this lemma permits a closed kernel readiness check. -/
theorem pull_okB_withJ (s : ContractState) (amount : Uint256) e c r :
    Witness.okB (Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower Witness.ctx amount) (withJ s e c r)) =
    Witness.okB (Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower Witness.ctx amount) s) := by
  simp (maxSteps := 1000000) [Witness.okB, Contract.selfCall, IdleCDOEpochVariant.getFundsFromBorrower,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._borrower,
    IdleCDOEpochVariant._strategyBorrower, IdleCDOEpochVariant._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom, withJ, Verity.bind, Verity.pure,
    Verity.msgSender, Contracts.contractAddress, Verity.contractAddress,
    getStorageAddr, Contract.hopCallView, Contract.hopCall,
    Tokens.ERC20.transferFrom, Tokens.ERC20._spendAllowance,
    Tokens.ERC20._approve, Tokens.ERC20._transfer,
    Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    getMapping2, setMapping2, getMapping, setMapping, require, Contracts.emit,
    Bind.bind, Pure.pure, instMonadContract, Contracts.EventArg.toWord, List.mapM, List.mapM.loop, emitEvent,
    ContractState.readAddrSlot, ContractState.storageAddr,
    ContractState.enterHop, ContractState.exitHop, ContractState.switchSlotWorld,
    ContractState.withStorageWords, ContractState.storageMap, ContractState.storageMap2, ContractState.readMap, ContractState.writeMap, ContractState.readMap2, ContractState.writeMap2]
  all_goals split_ifs <;> simp_all [Witness.okB, Contract.selfCall, IdleCDOEpochVariant.getFundsFromBorrower,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._borrower,
    IdleCDOEpochVariant._strategyBorrower, IdleCDOEpochVariant._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom, withJ, Verity.bind, Verity.pure,
    Verity.msgSender, Contracts.contractAddress, Verity.contractAddress,
    getStorageAddr, Contract.hopCallView, Contract.hopCall,
    Tokens.ERC20.transferFrom, Tokens.ERC20._spendAllowance,
    Tokens.ERC20._approve, Tokens.ERC20._transfer,
    Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    getMapping2, setMapping2, getMapping, setMapping, require, Contracts.emit,
    Bind.bind, Pure.pure, instMonadContract, Contracts.EventArg.toWord, List.mapM, List.mapM.loop, emitEvent,
    ContractState.readAddrSlot, ContractState.storageAddr,
    ContractState.enterHop, ContractState.exitHop, ContractState.switchSlotWorld,
    ContractState.withStorageWords, ContractState.storageMap, ContractState.storageMap2, ContractState.readMap, ContractState.writeMap, ContractState.readMap2, ContractState.writeMap2]
  all_goals split_ifs <;> simp_all [Witness.okB, Contract.selfCall, IdleCDOEpochVariant.getFundsFromBorrower,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._borrower,
    IdleCDOEpochVariant._strategyBorrower, IdleCDOEpochVariant._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom, withJ, Verity.bind, Verity.pure,
    Verity.msgSender, Contracts.contractAddress, Verity.contractAddress,
    getStorageAddr, Contract.hopCallView, Contract.hopCall,
    Tokens.ERC20.transferFrom, Tokens.ERC20._spendAllowance,
    Tokens.ERC20._approve, Tokens.ERC20._transfer,
    Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    getMapping2, setMapping2, getMapping, setMapping, require, Contracts.emit,
    Bind.bind, Pure.pure, instMonadContract, Contracts.EventArg.toWord, List.mapM, List.mapM.loop, emitEvent,
    ContractState.readAddrSlot, ContractState.storageAddr,
    ContractState.enterHop, ContractState.exitHop, ContractState.switchSlotWorld,
    ContractState.withStorageWords, ContractState.storageMap, ContractState.storageMap2, ContractState.readMap, ContractState.writeMap, ContractState.readMap2, ContractState.writeMap2]
  all_goals split_ifs <;> simp_all [Witness.okB, Contract.selfCall, IdleCDOEpochVariant.getFundsFromBorrower,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._borrower,
    IdleCDOEpochVariant._strategyBorrower, IdleCDOEpochVariant._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom, withJ, Verity.bind, Verity.pure,
    Verity.msgSender, Contracts.contractAddress, Verity.contractAddress,
    getStorageAddr, Contract.hopCallView, Contract.hopCall,
    Tokens.ERC20.transferFrom, Tokens.ERC20._spendAllowance,
    Tokens.ERC20._approve, Tokens.ERC20._transfer,
    Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    getMapping2, setMapping2, getMapping, setMapping, require, Contracts.emit,
    Bind.bind, Pure.pure, instMonadContract, Contracts.EventArg.toWord, List.mapM, List.mapM.loop, emitEvent,
    ContractState.readAddrSlot, ContractState.storageAddr,
    ContractState.enterHop, ContractState.exitHop, ContractState.switchSlotWorld,
    ContractState.withStorageWords, ContractState.storageMap, ContractState.storageMap2, ContractState.readMap, ContractState.writeMap, ContractState.readMap2, ContractState.writeMap2]
  all_goals split_ifs <;> simp_all [Witness.okB, Contract.selfCall, IdleCDOEpochVariant.getFundsFromBorrower,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._borrower,
    IdleCDOEpochVariant._strategyBorrower, IdleCDOEpochVariant._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom, withJ, Verity.bind, Verity.pure,
    Verity.msgSender, Contracts.contractAddress, Verity.contractAddress,
    getStorageAddr, Contract.hopCallView, Contract.hopCall,
    Tokens.ERC20.transferFrom, Tokens.ERC20._spendAllowance,
    Tokens.ERC20._approve, Tokens.ERC20._transfer,
    Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    getMapping2, setMapping2, getMapping, setMapping, require, Contracts.emit,
    Bind.bind, Pure.pure, instMonadContract, Contracts.EventArg.toWord, List.mapM, List.mapM.loop, emitEvent,
    ContractState.readAddrSlot, ContractState.storageAddr,
    ContractState.enterHop, ContractState.exitHop, ContractState.switchSlotWorld,
    ContractState.withStorageWords, ContractState.storageMap, ContractState.storageMap2, ContractState.readMap, ContractState.writeMap, ContractState.readMap2, ContractState.writeMap2]

namespace Episode
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- The initial checkpoint is the single-tranche fixed-APR funded deployment
derived from `interest2State`, with `isBBDepositEnabled = 0` and its
running/paused flags and prior end date reset before actual start. -/
def initial : ContractState :=
  let s := (((interest2State.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0).writeSlot
    IdleCDOEpochVariant._paused.slot 0).writeSlot epochEndDateSlot 0).writeSlot
    IdleCDOEpochVariant.isBBDepositEnabled.slot 0
  let s := Links.writeKey s (.scoped Witness.tok.toNat (.map 0 (10 : Address))) 100000000
  Links.writeKey s (.scoped Witness.tok.toNat (.map2 1 (10 : Address) Witness.cdo)) 100000000

def runPost {α : Type} (c : Contract α) (s : ContractState) : ContractState :=
  match c.run s with | .success _ t => t | .revert _ _ => s

def started : ContractState := runPost (IdleCDOEpochVariant.startEpoch Witness.ctx) initial
def middle : ContractState := tickState started 15769000 (10 : Address)
def deposited : ContractState := runPost (IdleCDOEpochVariant.depositDuringEpoch Witness.ctx 1000000 Witness.aa) middle
def stopping : ContractState := tickState deposited 31537000 Witness.user
def settled : ContractState := runPost (IdleCDOEpochVariant.stopEpoch Witness.ctx 0 0) stopping

/-- Kernel checks the complete generated start, its true deposit continuation,
and the complete generated stop at the actual states reached by the replay. -/
theorem start_ok : Witness.okB ((IdleCDOEpochVariant.startEpoch Witness.ctx).run initial) = true := by decide +kernel
theorem deposit_ok : Witness.okB ((IdleCDOEpochVariant.depositDuringEpoch Witness.ctx 1000000 Witness.aa).run middle) = true := by decide +kernel
theorem stop_ok : Witness.okB ((IdleCDOEpochVariant.stopEpoch Witness.ctx 0 0).run stopping) = true := by decide +kernel

theorem runPost_success {α : Type} (c : Contract α) (s : ContractState)
    (h : Witness.okB (c.run s) = true) : ∃ v, c s = .success v (runPost c s) := by
  obtain ⟨v, t, ht⟩ := Witness.ok_of_okB h
  refine ⟨v, ?_⟩
  unfold runPost
  rw [ht]
  exact run_success_iff.mp ht

theorem start_success : IdleCDOEpochVariant.startEpoch Witness.ctx initial = .success () started := by
  obtain ⟨v, h⟩ := runPost_success (IdleCDOEpochVariant.startEpoch Witness.ctx) initial start_ok
  cases v
  exact h

theorem deposit_success : ∃ v, IdleCDOEpochVariant.depositDuringEpoch Witness.ctx 1000000 Witness.aa middle = .success v deposited :=
  runPost_success (IdleCDOEpochVariant.depositDuringEpoch Witness.ctx 1000000 Witness.aa) middle deposit_ok

theorem stop_success : IdleCDOEpochVariant._stopEpoch Witness.ctx 0 0 0 stopping = .success () settled := by
  obtain ⟨v, h⟩ := runPost_success (IdleCDOEpochVariant.stopEpoch Witness.ctx 0 0) stopping stop_ok
  cases v
  simpa only [settled, IdleCDOEpochVariant.stopEpoch] using h

theorem public_stop_success : IdleCDOEpochVariant.stopEpoch Witness.ctx 0 0 stopping = .success () settled :=
  by simpa only [IdleCDOEpochVariant.stopEpoch] using stop_success

theorem middle_wired : CdoWired Witness.strat Witness.tok Witness.aa Witness.bb middle := by
  constructor <;> decide +kernel

theorem stopping_this : stopping.thisAddress = Witness.cdo := by decide +kernel

theorem middle_this : middle.thisAddress = Witness.cdo := by decide +kernel

theorem initial_this : initial.thisAddress = Witness.cdo := by decide +kernel

theorem stop_inv : StopInv Witness.strat Witness.tok Witness.aa stopping := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩

/-- The universal journal-variant readiness hypothesis of the composition is
also proved, rather than assumed for this concrete witness. -/
theorem pull_ready : StopNormalCashPullReady Witness.ctx stopping Witness.strat Witness.tok := by
  intro e c r
  obtain ⟨v, u, h⟩ := Witness.ok_of_okB
    (r := Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower Witness.ctx
      (EVM.Uint256.add (stopping.readSlot expectedEpochInterestSlot)
        (stopping.storageWords (.contractSlot Witness.strat.toNat IdleCreditVault.pendingWithdraws.slot))))
      (withJ (stopNormalCashPrefixState stopping Witness.strat Witness.tok) e c r)) (by
        rw [pull_okB_withJ]
        decide +kernel)
  cases v
  exact ⟨u, h⟩

theorem deposit_math : DepositMath middle Witness.strat Witness.tok 1000000 := by
  intro _
  constructor
  · decide +kernel
  constructor
  · constructor <;> decide +kernel
  · decide +kernel

theorem trace : InterestTrace Witness.strat Witness.tok Witness.aa Witness.bb started stopping 500000 := by
  obtain ⟨v, hv⟩ := deposit_success
  have hrm : RefinesPareto Witness.ctx middle.thisAddress Witness.strat Witness.tok := by
    rw [middle_this]; exact pareto_refines Witness.cdo Witness.strat Witness.tok
  have hd := InterestStep.deposit (ctx := Witness.ctx) hrm middle_wired
    (by decide +kernel) deposit_math hv
  have he : depositSpec middle Witness.strat Witness.tok 1000000 = 500000 := by decide +kernel
  rw [he] at hd
  exact InterestTrace.cons (InterestStep.tick 15769000 (10 : Address) (by decide +kernel))
    (InterestTrace.cons hd (InterestTrace.cons
      (InterestStep.tick 31537000 Witness.user (by decide +kernel)) (InterestTrace.nil stopping)))

/-- This applies the composed theorem itself. Every concrete premise is
discharged, including generated successes, independent-delta arithmetic,
StopInv, refinement, and A-M3b2-1 borrower readiness. -/
theorem cash_composition :
    ∃ u nav u', Interest1Start.StartNavState initial u ∧
      IdleCDOEpochVariant.getContractValue Witness.ctx u = .success nav u' ∧
      Interest1StopSpec.CorrectEpochSettlement
        (initial.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val (Interest1.strategyApr initial).val
        (initial.readSlot epochDurationSlot).val (Interest1.adjustmentOf initial)
        (started.readSlot expectedEpochInterestSlot).val
        (settled.readSlot IdleCDOEpochVariant.lastEpochInterest.slot).val
        (Interest1.adjustmentOf started) 500000
          (cashChargedFees (stopPullState (stopNormalCashPrefixState stopping Witness.strat Witness.tok) Witness.strat
            (EVM.Uint256.add (stopping.readSlot expectedEpochInterestSlot)
              (stopping.storageWords (.contractSlot Witness.strat.toNat IdleCreditVault.pendingWithdraws.slot))))
            Witness.strat Witness.tok (stopping.readSlot expectedEpochInterestSlot)
            (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) ∧
      FeeFloorInv settled := by
  exact start_trace_cash_settlement
    (s := initial) (started := started) (stopping := stopping) (settled := settled)
    (strat := Witness.strat) (tok := Witness.tok) (delta := 500000) (apr := 0)
    (startCtx := Witness.ctx) (stopCtx := Witness.ctx) (aa := Witness.aa) (bb := Witness.bb)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by constructor <;> decide +kernel)
    (strat₀ := Witness.strat) (tok₀ := Witness.tok) (aa₀ := Witness.aa) (bb₀ := Witness.bb)
    (by rw [initial_this]; exact pareto_refines Witness.cdo Witness.strat Witness.tok)
    (by constructor <;> decide +kernel) start_success trace
    (by rw [stopping_this]; exact pareto_refines Witness.cdo Witness.strat Witness.tok) stop_inv
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pull_ready stop_success

/-- Observable nonzero result of the same replay; the stored commitment is
1e6 at start, 1.5e6 after the deposit, and all 1.5e6 is credited at stop. -/
theorem values :
    started.readSlot expectedEpochInterestSlot = 1000000 ∧
    stopping.readSlot expectedEpochInterestSlot = 1500000 ∧
    settled.readSlot IdleCDOEpochVariant.lastEpochInterest.slot = 1500000 ∧
    settled.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor <;> decide +kernel

end Episode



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
    · rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_same]
    constructor
    · rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_same]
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
