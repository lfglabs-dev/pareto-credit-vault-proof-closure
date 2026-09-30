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

end ParetoCreditVault.Audit.Verity.Source.Interest1Stop
