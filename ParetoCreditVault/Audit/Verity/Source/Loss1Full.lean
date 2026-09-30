import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossFinalValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness
import ParetoCreditVault.Audit.Spec.Predicates

/-! M6 registered-loss composition. All bases below are the merged generated
step summary values, at the actual normal preparation prefix. -/
namespace ParetoCreditVault.Audit.Verity.Source.Loss1Full
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.StepsCdo

/-- Eligible active basis at the exact prefix passed to the loss preview. -/
def activeBasis (s : ContractState) (strat tok : Address) : Uint256 :=
  let pref := stopNormalCashPrefixState s strat tok
  lossActiveBasisValue (pref.enterHop pref.thisAddress strat) pref.thisAddress strat tok

/-- Pending basis at that same prefix, rather than an independent helper input. -/
def pendingBasis (s : ContractState) (strat tok : Address) : Uint256 :=
  let pref := stopNormalCashPrefixState s strat tok
  (pref.enterHop pref.thisAddress strat).readSlot IdleCreditVault.pendingWithdraws.slot

/-- Normal registered-loss Q is exactly the real strategy pendingWithdraws
slot at entry; preparation and management-fee accrual do not replace it with
the distinct pendingInstantWithdraws channel. -/
theorem pendingBasis_entry {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) :
    pendingBasis s strat tok = s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
  change (stopNormalCashPrefixState s strat tok).storageWords
    (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) = _
  simpa [stopNormalCashPrefixState, stopAccrualState, managementAccruedState, ContractState.writeSlot]
    using stopPreparationState_stratSlot hI IdleCreditVault.pendingWithdraws.slot

open scoped BigOperators

/-- The real normal receipt channel, summed over the complete address domain.
No participant list or arithmetic mapping-slot assumption is used. -/
def normalReceiptSum (s : ContractState) (epoch : Uint256) : Nat :=
  ∑ u : Fin (2 ^ 160),
    (s.readMapChain IdleCreditVault.withdrawsRequestsByEpoch.slot
      [(Core.Address.ofNat u.val).toNat, epoch.val] 0).val

/-- Normal receipt bucket in the parked strategy world of a CDO prestate. -/
def entryNormalReceiptSum (s : ContractState) (strat : Address) (epoch : Uint256) : Nat :=
  ∑ u : Fin (2 ^ 160),
    (s.storageWords (.scoped strat.toNat
      (.mapChain IdleCreditVault.withdrawsRequestsByEpoch.slot
        [(Core.Address.ofNat u.val).toNat, epoch.val] 0))).val

/-- Parked-world ghost receipts are exactly the real mapping channel after
entering the strategy, not an independent ghost allocation. -/
theorem entryReceiptSum_channel (s : ContractState) (strat : Address) (epoch : Uint256) :
    entryNormalReceiptSum s strat epoch = normalReceiptSum (s.enterHop s.thisAddress strat) epoch := by
  rfl

/-- The distinct instant receipt channel, with the same full-domain convention. -/
def instantReceiptSum (s : ContractState) (epoch : Uint256) : Nat :=
  ∑ u : Fin (2 ^ 160),
    (s.readMapChain IdleCreditVault.instantWithdrawsRequestsByEpoch.slot
      [(Core.Address.ofNat u.val).toNat, epoch.val] 0).val

/-- Collection changes the funding marker, never a symbolic receipt record. -/
theorem collectBasis_receipt (s : ContractState) (amount : Uint256)
    (n : Nat) (keys : List Nat) (offset : Nat) :
    (lossCollectBasisState s amount).storageWords (.mapChain n keys offset) =
      s.storageWords (.mapChain n keys offset) := by
  simp only [lossCollectBasisState]
  split <;> simp [lossRecoveryCommitState, ContractState.writeSlot, ContractState.writeMapUint]

/-- The token hop also leaves the receipt record untouched. -/
theorem collectTransfer_receipt (s : ContractState) (amount : Uint256)
    (n : Nat) (keys : List Nat) (offset : Nat) :
    (lossTransferState s amount).storageWords (.mapChain n keys offset) =
      s.storageWords (.mapChain n keys offset) := by
  unfold lossTransferState
  split
  · apply hopEffect_sw (.mapChain n keys offset) (by simp [OwnAlias]) trivial
    apply erc20TransferFromState_sw <;> simp [toInner]
  · rfl

/-- Earlier epochs retain their recovery multipliers in the funding summary. -/
theorem collectBasis_oldPrice (s : ContractState) (amount epoch : Uint256)
    (hOld : epoch ≠ s.readSlot IdleCreditVault.epochNumber.slot) :
    (lossCollectBasisState s amount).readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch =
      s.readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch := by
  simp only [lossCollectBasisState]
  split <;> simp [lossRecoveryCommitState, ContractState.readMapUint,
    ContractState.storageMapUint, ContractState.writeSlot, ContractState.writeMapUint, hOld]

/-- Token collection leaves the strategy's recovery-price mapping untouched. -/
theorem collectTransfer_price (s : ContractState) (amount epoch : Uint256) :
    (lossTransferState s amount).readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch =
      s.readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch := by
  change (lossTransferState s amount).storageWords
    (.mapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch) = _
  unfold lossTransferState
  split
  · apply hopEffect_sw (.mapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch)
      (by simp [OwnAlias]) trivial
    apply erc20TransferFromState_sw <;> simp [toInner]
  · rfl

/-- Successful collection cannot overwrite a different epoch's loss price. -/
theorem collect_oldPrice {ctx : Contracts.ExecutableCallContext} {amount epoch : Uint256}
    {s t : ContractState} (hne : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot)
    (hOld : epoch ≠ s.readSlot IdleCreditVault.epochNumber.slot)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t) :
    t.readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch =
      s.readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch := by
  have hj := lossCollect_success hne h
  change t.storageWords (.mapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch) = _
  rw [hj.sw]
  change (lossCollectState s amount).readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch = _
  unfold lossCollectState
  rw [collectTransfer_price, collectBasis_oldPrice s amount epoch hOld]

/-- Successful generated collection preserves each stored normal/instant record,
and hence funded receipts cannot be rewritten by this loss funding stage. -/
theorem collect_receipt {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {s t : ContractState} (hne : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t)
    (n : Nat) (keys : List Nat) (offset : Nat) :
    t.readMapChain n keys offset = s.readMapChain n keys offset := by
  have hj := lossCollect_success hne h
  change t.storageWords (.mapChain n keys offset) = s.storageWords (.mapChain n keys offset)
  rw [hj.sw]
  unfold lossCollectState
  rw [collectTransfer_receipt, collectBasis_receipt]

/-- Both full-address-domain ghost sums survive successful generated collection. -/
theorem collect_fullDomain_sums {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {s t : ContractState} (hne : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t) (epoch : Uint256) :
    normalReceiptSum t epoch = normalReceiptSum s epoch ∧
      instantReceiptSum t epoch = instantReceiptSum s epoch := by
  constructor <;> simp only [normalReceiptSum, instantReceiptSum] <;>
    apply Finset.sum_congr rfl <;> intro u _ <;>
    rw [collect_receipt hne h]

/-- The existing collection CPS summary rejects a zero recovery multiplier. -/
theorem recoveryFinish_nonzero {price : Uint256} {s t : ContractState} {k : Unit → Contract Unit}
    (h : lossRecoveryFinishCps price k s = .success () t) : price ≠ 0 := by
  intro hz
  subst price
  simp only [lossRecoveryFinishCps, beq_self_eq_true, if_true] at h
  obtain ⟨x, u, hx, _⟩ := bind_success.mp h
  exact revertCustomError_not_success hx

/-- Nonzero price is a necessary condition of the checked scaled collection summary. -/
theorem recoveryCalc_nonzero {amount basis : Uint256} {s t : ContractState} {k : Unit → Contract Unit}
    (h : lossRecoveryCalcCps amount basis k s = .success () t) :
    EVM.Uint256.div (EVM.Uint256.mul amount IdleCreditVault.RECOVERY_FULL) basis ≠ 0 := by
  unfold lossRecoveryCalcCps lossRecoveryCalcScaledCps at h
  peel prod u2 hm
  obtain ⟨hma, hu2⟩ := mulU_success.mp hm
  subst u2
  peel price u3 hd
  obtain ⟨hda, hu3⟩ := divU_success.mp hd
  subst u3
  have hn := recoveryFinish_nonzero h
  rw [request_div_value hda, request_mul_value hma] at hn
  exact hn

/-- Successful partial generated collection rules out a price rounded to zero.
The proof composes the existing CPS factorization rather than the generated body. -/
theorem collect_partial_nonzero {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {s t : ContractState} (hPartial : amount < s.readSlot IdleCreditVault.pendingWithdraws.slot)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t) :
    EVM.Uint256.div (EVM.Uint256.mul amount IdleCreditVault.RECOVERY_FULL)
      (s.readSlot IdleCreditVault.pendingWithdraws.slot) ≠ 0 := by
  rw [lossCollect_cps_segments] at h
  peel ignored s1 hown
  have hs1 := stopEpoch_onlyCdo_state _ _ _ hown
  subst s1
  peel basis s2 hb
  obtain ⟨hv, hs2⟩ := getStorage_inv hb
  subst s2
  subst basis
  rw [lossCollectBasisCps, if_pos hPartial] at h
  unfold lossCollectPartialCps at h
  exact recoveryCalc_nonzero (lossInitializedGuard_success h)

/-- Zero-price partial funding has no successful generated collection poststate. -/
theorem collect_zeroPrice_rejected {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {s : ContractState} (hPartial : amount < s.readSlot IdleCreditVault.pendingWithdraws.slot)
    (hZero : EVM.Uint256.div (EVM.Uint256.mul amount IdleCreditVault.RECOVERY_FULL)
      (s.readSlot IdleCreditVault.pendingWithdraws.slot) = 0) :
    ¬ ∃ t, IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t := by
  rintro ⟨t, h⟩
  exact collect_partial_nonzero hPartial h hZero

/-- Partial funding also requires the actual recovery-initialization flag. -/
theorem initializedGuard_nonzero {body : Contract Unit} {s t : ContractState}
    (h : lossInitializedGuard body s = .success () t) :
    s.readSlot IdleCreditVault.defaultRecoveryInitialized.slot ≠ 0 := by
  intro hz
  simp only [lossInitializedGuard, pure_bind_c] at h
  peel initialized u hi
  obtain ⟨hv, hu⟩ := getStorage_inv hi
  subst u
  rw [hv, hz] at h
  simp only [beq_self_eq_true, if_true] at h
  obtain ⟨x, v, hx, _⟩ := bind_success.mp h
  exact revertCustomError_not_success hx

/-- Successful generated partial funding cannot use an uninitialized recovery flag. -/
theorem collect_partial_initialized {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {s t : ContractState} (hPartial : amount < s.readSlot IdleCreditVault.pendingWithdraws.slot)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t) :
    s.readSlot IdleCreditVault.defaultRecoveryInitialized.slot ≠ 0 := by
  rw [lossCollect_cps_segments] at h
  peel ignored s1 hown
  have hs1 := stopEpoch_onlyCdo_state _ _ _ hown
  subst s1
  peel basis s2 hb
  obtain ⟨hv, hs2⟩ := getStorage_inv hb
  subst s2
  subst basis
  rw [lossCollectBasisCps, if_pos hPartial] at h
  unfold lossCollectPartialCps at h
  exact initializedGuard_nonzero h

open StopValuesSupport

/-- Actual settlement state immediately before the registered-loss burn. -/
def cashBeforeLoss (s : ContractState) (strat tok : Address) (apr loss : Uint256) : ContractState :=
  let pref := stopNormalCashPrefixState s strat tok
  let preview := stopLossPreviewValue pref strat tok loss
  lossCashBeforeFinalState (stopPullState pref strat (stopLossCashPullAmount s strat tok loss))
    strat tok apr preview.1 (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)

/-- The actual preview remainder is burned before forced accounting. -/
def cashRepricingInput (s : ContractState) (strat tok : Address) (apr loss : Uint256) : ContractState :=
  (stopLossBurnState (cashBeforeLoss s strat tok apr loss) strat
    (stopLossPreviewValue (stopNormalCashPrefixState s strat tok) strat tok loss).2).writeSlot
      IdleCDOEpochVariant.skipDefaultCheck.slot 1

/-- Both tranche NAVs and prices in the successful full cash loss stop come
from accounting after burning its computed active remainder. -/
theorem cash_repricing {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopLossCashPullReady ctx s strat tok loss)
    (hR : (stopLossPreviewValue (stopNormalCashPrefixState s strat tok) strat tok loss).2 ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    let burned := cashRepricingInput s strat tok apr loss
    t.readSlot IdleCDOEpochVariant.lastNAVAA.slot = uaNewNavAA burned strat tok ∧
    t.readSlot IdleCDOEpochVariant.lastNAVBB.slot = uaNewNavBB burned strat tok ∧
    t.readSlot IdleCDOEpochVariant.priceAA.slot =
      (if uaShutdown burned strat tok && uaNav burned strat tok == 0 then 0 else (uaAA burned strat tok).1) ∧
    t.readSlot IdleCDOEpochVariant.priceBB.slot = (uaBB burned strat tok).1 := by
  have hx := stopEpoch_loss_cash_values href hI hST hC hUT hP hM hReady h
  simp only [LossCashEndValues] at hx
  have hr : ((stopLossPreviewValue (stopNormalCashPrefixState s strat tok) strat tok loss).2 != 0) = true :=
    bne_iff_ne.mpr hR
  simp only [hr, if_true] at hx
  exact ⟨hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩

/-- Actual settlement state immediately before the registered-loss burn. -/
def mintBeforeLoss (s : ContractState) (strat tok aa : Address) (apr loss : Uint256) : ContractState :=
  let pref := stopNormalCashPrefixState s strat tok
  let preview := stopLossPreviewValue pref strat tok loss
  lossMintBeforeFinalState (stopPullState pref strat (stopLossMintPullAmount s strat tok loss))
    strat tok aa apr preview.1 (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)

/-- The actual preview remainder is burned before forced accounting. -/
def mintRepricingInput (s : ContractState) (strat tok aa : Address) (apr loss : Uint256) : ContractState :=
  (stopLossBurnState (mintBeforeLoss s strat tok aa apr loss) strat
    (stopLossPreviewValue (stopNormalCashPrefixState s strat tok) strat tok loss).2).writeSlot
      IdleCDOEpochVariant.skipDefaultCheck.slot 1

/-- Both tranche NAVs and prices in the successful full minted loss stop come
from accounting after burning its computed active remainder. -/
theorem mint_repricing {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopLossMintPullReady ctx s strat tok loss)
    (hR : (stopLossPreviewValue (stopNormalCashPrefixState s strat tok) strat tok loss).2 ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    let burned := mintRepricingInput s strat tok aa apr loss
    t.readSlot IdleCDOEpochVariant.lastNAVAA.slot = uaNewNavAA burned strat tok ∧
    t.readSlot IdleCDOEpochVariant.lastNAVBB.slot = uaNewNavBB burned strat tok ∧
    t.readSlot IdleCDOEpochVariant.priceAA.slot =
      (if uaShutdown burned strat tok && uaNav burned strat tok == 0 then 0 else (uaAA burned strat tok).1) ∧
    t.readSlot IdleCDOEpochVariant.priceBB.slot = (uaBB burned strat tok).1 := by
  have hx := stopEpoch_loss_minted_values href hI hST hC hUT hP hM hReady h
  simp only [LossMintEndValues] at hx
  have hr : ((stopLossPreviewValue (stopNormalCashPrefixState s strat tok) strat tok loss).2 != 0) = true :=
    bne_iff_ne.mpr hR
  simp only [hr, if_true] at hx
  exact ⟨hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩

namespace Witness
open StopWitness StopFundedWitness StopRegisteredLossWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option Elab.async false

/-- Nonzero actual A, Q and L; floor rounding leaves one unit pending loss. -/
theorem bases : activeBasis state stratAddr tokAddr = 181 ∧
    pendingBasis state stratAddr tokAddr = 20 ∧
    stopLossPreviewValue (stopNormalCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20 = (19, 19) := by decide +kernel

/-- Independent specification instantiated with the actual summary bases and
actual preview output of a successful generated registered-loss stop. -/
theorem explicitAllocation :
    let preview := stopLossPreviewValue (stopNormalCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20
    Spec.ExplicitLossAllocation 20 (pendingBasis state stratAddr tokAddr).val
      (activeBasis state stratAddr tokAddr).val
      ((pendingBasis state stratAddr tokAddr).val - preview.1.val) preview.2.val := by
  dsimp only
  rw [bases.1, bases.2.1, bases.2.2]
  unfold Spec.ExplicitLossAllocation
  decide +kernel

/-- Every hypothesis of the cash composition is inhabited simultaneously by
this kernel-checked successful loss stop. No reachability assumption is added. -/
theorem composedHypotheses :
    RefinesPareto ctx state.thisAddress stratAddr tokAddr ∧
    StopInv stratAddr tokAddr aaAddr state ∧
    state.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    stratTok state stratAddr IdleCreditVault.idleCDO.slot = state.thisAddress ∧
    stratAddr ≠ stratTok state stratAddr IdleCreditVault.underlyingToken.slot ∧
    state.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    state.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 ∧
    StopLossCashPullReady ctx state stratAddr tokAddr 20 ∧
    IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () StopRegisteredLossWitness.finished ∧
    activeBasis state stratAddr tokAddr ≠ 0 ∧ pendingBasis state stratAddr tokAddr ≠ 0 := by
  refine ⟨pareto_refines cdoAddr stratAddr tokAddr, StopRegisteredLossWitness.stopInv,
    ?_, ?_, ?_, ?_, ?_, StopRegisteredLossWitness.pullReady,
    StopRegisteredLossWitness.run, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [bases.1]; decide +kernel
  · rw [bases.2.1]; decide +kernel


/-- A successful partial collection occurring inside the same nonzero loss stop. -/
def collectionState : ContractState :=
  StopRegisteredLossWitness.pulled.enterHop StopRegisteredLossWitness.pulled.thisAddress stratAddr

def collectionFinished : ContractState :=
  StopWitness.runStagePost (IdleCreditVault.collectWithdrawFunds ctx 19) collectionState

theorem collection_check :
    StopWitness.runStageCheck (IdleCreditVault.collectWithdrawFunds ctx 19) () collectionState = true := by
  decide +kernel

/-- All collection hypotheses are inhabited, with nonzero actual loss bases
and a successful complete registered-loss stop from the same prestate. -/
theorem collection_nonvacuous :
    collectionState.thisAddress ≠ collectionState.readAddrSlot IdleCreditVault.underlyingToken.slot ∧
    IdleCreditVault.collectWithdrawFunds ctx 19 collectionState = .success () collectionFinished ∧
    collectionState.readSlot IdleCreditVault.pendingWithdraws.slot = 20 ∧
    activeBasis state stratAddr tokAddr = 181 ∧ pendingBasis state stratAddr tokAddr = 20 ∧
    IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () StopRegisteredLossWitness.finished := by
  refine ⟨?_, StopWitness.runStage_success collection_check, ?_, bases.1, bases.2.1,
    StopRegisteredLossWitness.run⟩ <;> decide +kernel

theorem collection_differentEpoch : (1 : Uint256) ≠ collectionState.readSlot IdleCreditVault.epochNumber.slot := by
  decide +kernel

theorem collection_partial : (19 : Uint256) < collectionState.readSlot IdleCreditVault.pendingWithdraws.slot := by
  rw [collection_nonvacuous.2.2.1]
  decide +kernel

/-- The zero-price rejection antecedents have a kernel witness at the same
collection prestate, by attempting to fund zero of its nonzero pending basis. -/
theorem collection_zeroPrice_case :
    (0 : Uint256) < collectionState.readSlot IdleCreditVault.pendingWithdraws.slot ∧
    EVM.Uint256.div (EVM.Uint256.mul 0 IdleCreditVault.RECOVERY_FULL)
      (collectionState.readSlot IdleCreditVault.pendingWithdraws.slot) = 0 := by
  rw [collection_nonvacuous.2.2.1]
  decide +kernel

/-- Non-vacuity of the additional active-burn selector in cash_repricing. -/
theorem cashRemainder_nonzero :
    (stopLossPreviewValue (stopNormalCashPrefixState state stratAddr tokAddr) stratAddr tokAddr 20).2 ≠ 0 := by
  rw [bases.2.2]
  decide +kernel

/-- The existing stop witness does not assert ledger coherence: its receipt
words are zero although its pending scalar is nonzero. This observation is
not a claim that the state is reachable from deployment. -/
theorem entryReceipt_zero (u : Address) (epoch : Uint256) :
    state.storageWords (.scoped stratAddr.toNat
      (.mapChain IdleCreditVault.withdrawsRequestsByEpoch.slot [u.toNat, epoch.val] 0)) = 0 := by
  have hs : stratAddr.toNat = 3 := by decide +kernel
  have ht : tokAddr.toNat = 4 := by decide +kernel
  have hc : cdoAddr.toNat = 7 := by decide +kernel
  have ha : aaAddr.toNat = 5 := by decide +kernel
  simp [StopRegisteredLossWitness.state, fundedState, stopState, word,
    Links.writeScopedAddr, Links.writeKey, ContractState.writeContractSlot,
    ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
    Verity.defaultState, IdleCreditVault.withdrawsRequestsByEpoch, hs, ht, hc, ha]

/-- This full-domain sum is proved zero symbolically, without enumeration. -/
theorem entryReceiptSum_zero (epoch : Uint256) : entryNormalReceiptSum state stratAddr epoch = 0 := by
  unfold entryNormalReceiptSum
  apply Finset.sum_eq_zero
  intro u _
  rw [entryReceipt_zero]
  rfl

/-- The merged successful-stop hypotheses alone cannot establish Q equals
the real full-domain receipt bucket. Reachable ledger coherence is a separate
obligation; this witness remains a successful generated nonzero loss stop. -/
theorem entryLedger_mismatch (epoch : Uint256) :
    (pendingBasis state stratAddr tokAddr).val ≠ entryNormalReceiptSum state stratAddr epoch := by
  rw [bases.2.1, entryReceiptSum_zero]
  decide +kernel

end Witness
namespace MintedWitness
open StopWitness StopFundedWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option Elab.async false

def state := StopMintedWitness.state
def entry := runStagePost (stopNormalEntry) state
def preparation := runStagePost (stopNormalPreparation ctx stratAddr) entry
def accrual := runStagePost (interest0Accrual ctx stratAddr 20 100 10) preparation
def pulled := runStagePost (stopNormalPull ctx 0 19) accrual
def funding := runStagePost (stopMintFunding ctx stratAddr 19 10 100) pulled
def accounting := runStagePost (stopMintAccounting ctx) funding
def netted := runStagePost (stopMintNet 100 19) accounting
def finish := runStagePost (stopFinishWithDeposit ctx 7 stratAddr 100 0 19 81 0) netted
def finished := runStagePost (stopLossFinal ctx stratAddr 19) finish

theorem entry_check : runStageCheck (stopNormalEntry) stratAddr state = true := by decide +kernel

theorem preparation_check : runStageCheck (stopNormalPreparation ctx stratAddr) (⟨0, 100, 10, 20, true⟩ : StopPreparationPacket) entry = true := by decide +kernel

theorem accrual_check : runStageCheck (interest0Accrual ctx stratAddr 20 100 10) (19, 19) preparation = true := by decide +kernel

theorem pulled_check : runStageCheck (stopNormalPull ctx 0 19) () accrual = true := by decide +kernel

theorem funding_check : runStageCheck (stopMintFunding ctx stratAddr 19 10 100) () pulled = true := by decide +kernel

theorem accounting_check : runStageCheck (stopMintAccounting ctx) 19 funding = true := by decide +kernel

theorem netted_check : runStageCheck (stopMintNet 100 19) 81 accounting = true := by decide +kernel

theorem finish_check : runStageCheck (stopFinishWithDeposit ctx 7 stratAddr 100 0 19 81 0) () netted = true := by decide +kernel

theorem finished_check : runStageCheck (stopLossFinal ctx stratAddr 19) () finish = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem run : IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () finished := by
  rw [stopEpoch_segments, stopS0_interest0_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_interest0_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 100, 10, 20, true⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_interest0_factor]
  apply bindM_success.mpr
  refine ⟨(19, 19), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_interest0_of_pull accrual_pb0 (runStage_success pulled_check)
  rw [stopS5_loss_minted_factor]
  apply bindM_success.mpr
  refine ⟨(), funding, runStage_success funding_check, ?_⟩
  rw [stopS6_loss_minted_factor]
  apply bindM_success.mpr
  refine ⟨19, accounting, runStage_success accounting_check, ?_⟩
  rw [stopS7_loss_minted_factor]
  apply bindM_success.mpr
  refine ⟨81, netted, runStage_success netted_check, ?_⟩
  apply bindM_success.mpr
  exact ⟨(), finish, runStage_success finish_check, runStage_success finished_check⟩

theorem stopInv : StopInv stratAddr tokAddr aaAddr state where
  base := {
    strat_eq := by decide +kernel
    tok_eq := by decide +kernel
    this_ne_strat := by decide +kernel
    this_ne_tok := by decide +kernel
    tok_ne_strat := by decide +kernel
    wired := ⟨by decide +kernel, by decide +kernel⟩
    pb0 := by decide +kernel }
  aa_eq := by decide +kernel
  this_ne_aa := by decide +kernel
  aa_ne_strat := by decide +kernel

theorem pullReady : StopLossMintPullReady ctx state stratAddr tokAddr 20 := by
  intro e c r
  exact ⟨_, rfl⟩

theorem bases : activeBasis state stratAddr tokAddr = 200 ∧
    pendingBasis state stratAddr tokAddr = 20 ∧
    stopLossPreviewValue (stopNormalCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20 = (19, 19) := by decide +kernel

theorem explicitAllocation :
    let preview := stopLossPreviewValue (stopNormalCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20
    Spec.ExplicitLossAllocation 20 (pendingBasis state stratAddr tokAddr).val
      (activeBasis state stratAddr tokAddr).val
      ((pendingBasis state stratAddr tokAddr).val - preview.1.val) preview.2.val := by
  dsimp only
  rw [bases.1, bases.2.1, bases.2.2]
  unfold Spec.ExplicitLossAllocation
  decide +kernel

/-- All hypotheses of the minted composition hold simultaneously at a full
successful generated loss stop, with nonzero actual L, A and Q. -/
theorem composedHypotheses :
    RefinesPareto ctx state.thisAddress stratAddr tokAddr ∧
    StopInv stratAddr tokAddr aaAddr state ∧
    state.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    stratTok state stratAddr IdleCreditVault.idleCDO.slot = state.thisAddress ∧
    stratAddr ≠ stratTok state stratAddr IdleCreditVault.underlyingToken.slot ∧
    state.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    state.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0 ∧
    StopLossMintPullReady ctx state stratAddr tokAddr 20 ∧
    IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () finished ∧
    activeBasis state stratAddr tokAddr ≠ 0 ∧ pendingBasis state stratAddr tokAddr ≠ 0 := by
  refine ⟨pareto_refines cdoAddr stratAddr tokAddr, stopInv,
    ?_, ?_, ?_, ?_, ?_, pullReady, run, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [bases.1]; decide +kernel
  · rw [bases.2.1]; decide +kernel

theorem remainder_nonzero :
    (stopLossPreviewValue (stopNormalCashPrefixState state stratAddr tokAddr) stratAddr tokAddr 20).2 ≠ 0 := by
  rw [bases.2.2]
  decide +kernel

end MintedWitness
namespace DualWitness
open StopWitness StopFundedWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option Elab.async false

def state := word
  ((fundedState.writeSlot IdleCDOEpochVariant.lastNAVAA.slot 60).writeSlot
    IdleCDOEpochVariant.lastNAVBB.slot 40)
  (.scoped bbAddr.toNat (.slot Tokens.IdleCDOTranche._totalSupply.slot)) 100
def entry := runStagePost (stopNormalEntry) state
def preparation := runStagePost (stopNormalPreparation ctx stratAddr) entry
def accrual := runStagePost (interest0Accrual ctx stratAddr 20 100 10) preparation
def pulled := runStagePost (stopNormalPull ctx 100 19) accrual
def funding := runStagePost (stopCashFunding ctx stratAddr 19 10) pulled
def accounting := runStagePost (stopCashAccounting ctx 100 10) funding
def netted := runStagePost (stopCashNet 100 10 9) accounting
def finish := runStagePost (stopCashFinish ctx 7 stratAddr 100 0 19 81) netted
def finished := runStagePost (stopLossFinal ctx stratAddr 19) finish

theorem entry_check : runStageCheck (stopNormalEntry) stratAddr state = true := by decide +kernel

theorem preparation_check : runStageCheck (stopNormalPreparation ctx stratAddr) (⟨0, 100, 10, 20, false⟩ : StopPreparationPacket) entry = true := by decide +kernel

theorem accrual_check : runStageCheck (interest0Accrual ctx stratAddr 20 100 10) (19, 19) preparation = true := by decide +kernel

theorem pulled_check : runStageCheck (stopNormalPull ctx 100 19) () accrual = true := by decide +kernel

theorem funding_check : runStageCheck (stopCashFunding ctx stratAddr 19 10) () pulled = true := by decide +kernel

theorem accounting_check : runStageCheck (stopCashAccounting ctx 100 10) 9 funding = true := by decide +kernel

theorem netted_check : runStageCheck (stopCashNet 100 10 9) (19, 81) accounting = true := by decide +kernel

theorem finish_check : runStageCheck (stopCashFinish ctx 7 stratAddr 100 0 19 81) () netted = true := by decide +kernel

theorem finished_check : runStageCheck (stopLossFinal ctx stratAddr 19) () finish = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem run : IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () finished := by
  rw [stopEpoch_segments, stopS0_interest0_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_interest0_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 100, 10, 20, false⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_interest0_factor]
  apply bindM_success.mpr
  refine ⟨(19, 19), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_interest0_of_pull accrual_pb0 (runStage_success pulled_check)
  rw [stopS5_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨(), funding, runStage_success funding_check, ?_⟩
  rw [stopS6_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨9, accounting, runStage_success accounting_check, ?_⟩
  rw [stopS7_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨(19, 81), netted, runStage_success netted_check, ?_⟩
  apply bindM_success.mpr
  exact ⟨(), finish, runStage_success finish_check, runStage_success finished_check⟩

theorem stopInv : StopInv stratAddr tokAddr aaAddr state where
  base := {
    strat_eq := by decide +kernel
    tok_eq := by decide +kernel
    this_ne_strat := by decide +kernel
    this_ne_tok := by decide +kernel
    tok_ne_strat := by decide +kernel
    wired := ⟨by decide +kernel, by decide +kernel⟩
    pb0 := by decide +kernel }
  aa_eq := by decide +kernel
  this_ne_aa := by decide +kernel
  aa_ne_strat := by decide +kernel

theorem pullReady : StopLossCashPullReady ctx state stratAddr tokAddr 20 := by
  intro e c r
  exact ⟨_, rfl⟩

theorem bases : activeBasis state stratAddr tokAddr = 181 ∧
    pendingBasis state stratAddr tokAddr = 20 ∧
    stopLossPreviewValue (stopNormalCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20 = (19, 19) := by decide +kernel

/-- Nonzero registered active loss need not make total accounting gain negative:
this successful stop retains BB NAV 40 although its active remainder is 19. -/
theorem retainedBB : state.readSlot IdleCDOEpochVariant.lastNAVBB.slot = 40 ∧
    finished.readSlot IdleCDOEpochVariant.lastNAVBB.slot = 40 ∧
    (cashRepricingInput state stratAddr tokAddr 7 20).readSlot IdleCDOEpochVariant.lastNAVBB.slot = 40 ∧
    uaLastNAV (cashRepricingInput state stratAddr tokAddr 7 20) = 100 ∧
    uaNav (cashRepricingInput state stratAddr tokAddr 7 20) stratAddr tokAddr = 162 := by
  decide +kernel

/-- The literal unconditional "BB absorbs active remainder first" formula
is false for this generated successful stop; its net accounting gain is positive. -/
theorem unconditionalBB_debit_false :
    finished.readSlot IdleCDOEpochVariant.lastNAVBB.slot ≠
      EVM.Uint256.sub (state.readSlot IdleCDOEpochVariant.lastNAVBB.slot)
        (stopLossPreviewValue (stopNormalCashPrefixState state stratAddr tokAddr)
          stratAddr tokAddr 20).2 := by
  rw [retainedBB.1, retainedBB.2.1, bases.2.2]
  decide +kernel

theorem composedHypotheses :
    RefinesPareto ctx state.thisAddress stratAddr tokAddr ∧
    StopInv stratAddr tokAddr aaAddr state ∧
    state.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    stratTok state stratAddr IdleCreditVault.idleCDO.slot = state.thisAddress ∧
    stratAddr ≠ stratTok state stratAddr IdleCreditVault.underlyingToken.slot ∧
    state.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    state.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 ∧
    StopLossCashPullReady ctx state stratAddr tokAddr 20 ∧
    IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () finished ∧
    activeBasis state stratAddr tokAddr ≠ 0 ∧ pendingBasis state stratAddr tokAddr ≠ 0 := by
  refine ⟨pareto_refines cdoAddr stratAddr tokAddr, stopInv,
    ?_, ?_, ?_, ?_, ?_, pullReady, run, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [bases.1]; decide +kernel
  · rw [bases.2.1]; decide +kernel

end DualWitness
end ParetoCreditVault.Audit.Verity.Source.Loss1Full
