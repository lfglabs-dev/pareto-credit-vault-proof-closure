import ParetoCreditVault.Audit.Verity.Source.Steps.AccountingReads
import ParetoCreditVault.Audit.Verity.Source.Steps.AccountingLinks
import ParetoCreditVault.Audit.Verity.Source.Steps.AccountingArithmetic

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Cdo

abbrev unclaimedFeesSlot : Nat := IdleCDOCreditVault.unclaimedFees.slot
abbrev pendingManagementFeesSlot : Nat := IdleCDOCreditVault.pendingManagementFees.slot
abbrev latestHarvestBlockSlot : Nat := IdleCDOCreditVault.latestHarvestBlock.slot
abbrev managementFeeSlot : Nat := IdleCDOCreditVault.managementFee.slot
abbrev lastNAVAASlot : Nat := IdleCDOCreditVault.lastNAVAA.slot
abbrev lastNAVBBSlot : Nat := IdleCDOCreditVault.lastNAVBB.slot
abbrev priceAASlot : Nat := IdleCDOCreditVault.priceAA.slot
abbrev priceBBSlot : Nat := IdleCDOCreditVault.priceBB.slot

/-- Management fee for the observed managed NAV and elapsed duration (zero in epoch 0). -/
def managementFeeValue (s : ContractState) (nav duration : Uint256) : Uint256 :=
  if strategyEpochNumberAt s (s.readAddrSlot IdleCDOCreditVault.strategy.slot) == 0 then 0
  else
    EVM.Uint256.div (EVM.Uint256.mul (EVM.Uint256.mul nav (s.readSlot managementFeeSlot)) duration)
      3153600000000

@[simp] theorem managementFeeValue_withCallsRd (s : ContractState) (c r) (nav duration : Uint256) :
    managementFeeValue (withCallsRd s c r) nav duration = managementFeeValue s nav duration := rfl

/-- The generated fee calculation is the explicit pre-state word formula. -/
theorem calculateManagementFee_value (nav duration : Uint256) {s t : ContractState} {v : Uint256}
    (h : IdleCDOCreditVault._calculateManagementFee nav duration s = .success v t) :
    v = managementFeeValue s nav duration ∧ Frame s t := by
  unfold IdleCDOCreditVault._calculateManagementFee at h
  peel strat s1 hs
  obtain ⟨hsv, hss⟩ := getStorageAddr_inv hs
  subst s1
  subst strat
  peel ep s2 hep
  obtain ⟨hepv, c, r, heps⟩ := strategyEpochNumber_inv hep
  subst s2
  subst ep
  unfold managementFeeValue
  by_cases hz : (strategyEpochNumberAt s (s.readAddrSlot IdleCDOCreditVault.strategy.slot) == 0) = true
  · rw [if_pos hz] at h ⊢
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    exact ⟨rfl, c, r, rfl⟩
  · rw [if_neg hz] at h ⊢
    peelu
    request_run
    exact ⟨rfl, c, r, rfl⟩

/-- Net managed NAV excludes the existing unclaimed fees, with a zero floor. -/
def managedValue (s : ContractState) (strat : Address) : Uint256 :=
  let balance := s.storageWords (.scoped strat.toNat (.map 101 s.thisAddress))
  if balance > s.readSlot unclaimedFeesSlot then
    EVM.Uint256.sub balance (s.readSlot unclaimedFeesSlot) else 0

/-- The faithful generated managed-value query is a pre-state formula. -/
theorem managedContractValue_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {v : Uint256}
    (hne : s.thisAddress ≠ strat) (hst : strat ≠ tok)
    (hw : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat)
    (h : IdleCDOCreditVault._managedContractValue ctx s = .success v t) :
    v = managedValue s strat ∧ Frame s t := by
  unfold IdleCDOCreditVault._managedContractValue at h
  peel addr s1 ha
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv ha
  rw [hw] at h
  peel balance s2 hb
  obtain ⟨rfl, c, r, rfl⟩ := accounting_strategyBalance_value href hne hst hb
  request_run
  all_goals constructor
  all_goals first | exact ⟨_, _, rfl⟩ | simp_all [managedValue, unclaimedFeesSlot]

/-- Newly accrued management fee delta for the elapsed interval since `latestHarvestBlock`. -/
def accruedManagementFeeDelta (s : ContractState) (strat : Address) : Uint256 :=
  managementFeeValue s (managedValue s strat)
    (EVM.Uint256.sub s.blockTimestamp (s.readSlot latestHarvestBlockSlot))

/-- Accrued management fees in `unclaimedFees`, computed entirely from the pre-state. -/
def accruedManagementFees (s : ContractState) (strat : Address) : Uint256 :=
  EVM.Uint256.add (s.readSlot unclaimedFeesSlot) (accruedManagementFeeDelta s strat)

/-- Accrued management fees in `pendingManagementFees`, computed entirely from the pre-state. -/
def accruedPendingManagementFees (s : ContractState) (strat : Address) : Uint256 :=
  EVM.Uint256.add (s.readSlot pendingManagementFeesSlot) (accruedManagementFeeDelta s strat)

/-- The three storage writes performed by management-fee accrual. -/
def managementAccruedState (s : ContractState) (strat : Address) : ContractState :=
  ((s.writeSlot pendingManagementFeesSlot (accruedPendingManagementFees s strat)).writeSlot
    unclaimedFeesSlot (accruedManagementFees s strat)).writeSlot
    latestHarvestBlockSlot s.blockTimestamp

/-- Complete generated accrual effect, with only call journals abstracted. -/
theorem accrueManagementFee_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {v : Unit}
    (hne : s.thisAddress ≠ strat) (hst : strat ≠ tok)
    (hw : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat)
    (h : IdleCDOCreditVault._accrueManagementFee ctx s = .success v t) :
    Frame (managementAccruedState s strat) t := by
  unfold IdleCDOCreditVault._accrueManagementFee at h
  peel nav s1 hn
  obtain ⟨rfl, c, r, rfl⟩ := managedContractValue_value href hne hst hw hn
  peel now s2 hnow
  obtain ⟨rfl, rfl⟩ := blockTimestamp_inv hnow
  peel lhb s3 hlhb
  obtain ⟨rfl, rfl⟩ := getStorage_inv hlhb
  astepE elapsed helapsed
  subst helapsed
  peel fee s4 hfee
  obtain ⟨hfeev, c1, r1, rfl⟩ := calculateManagementFee_value _ _ hfee
  simp only [managementFeeValue_withCallsRd, withCallsRd_blockTimestamp, withCallsRd_readSlot] at hfeev
  subst hfeev
  request_run
  apply request_frame_of_eq
  simp [managementAccruedState, accruedManagementFees, accruedPendingManagementFees,
    accruedManagementFeeDelta, pendingManagementFeesSlot, unclaimedFeesSlot,
    latestHarvestBlockSlot, withCallsRd]
  rfl

/-- Projection for invariant proofs without unfolding the explicit state. -/
theorem accrueManagementFee_unclaimedFees {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {v : Unit}
    (hne : s.thisAddress ≠ strat) (hst : strat ≠ tok)
    (hw : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat)
    (h : IdleCDOCreditVault._accrueManagementFee ctx s = .success v t) :
    t.readSlot unclaimedFeesSlot = accruedManagementFees s strat := by
  obtain ⟨c, r, rfl⟩ := accrueManagementFee_value href hne hst hw h
  simp [managementAccruedState, unclaimedFeesSlot, latestHarvestBlockSlot, pendingManagementFeesSlot,
    IdleCDOCreditVault.unclaimedFees, IdleCDOCreditVault.latestHarvestBlock,
    IdleCDOCreditVault.pendingManagementFees,
    ContractState.readSlot_writeSlot_other, ContractState.readSlot_writeSlot_same]

/-- Accrual stamps the pre-state block timestamp. -/
theorem accrueManagementFee_latestHarvestBlock {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {v : Unit}
    (hne : s.thisAddress ≠ strat) (hst : strat ≠ tok)
    (hw : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat)
    (h : IdleCDOCreditVault._accrueManagementFee ctx s = .success v t) :
    t.readSlot latestHarvestBlockSlot = s.blockTimestamp := by
  obtain ⟨c, r, rfl⟩ := accrueManagementFee_value href hne hst hw h
  simp [managementAccruedState, ContractState.readSlot_writeSlot_same]

/-- Accrual frames every storage key other than fees and the accrual timestamp. -/
theorem accrueManagementFee_frame {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {v : Unit}
    (hne : s.thisAddress ≠ strat) (hst : strat ≠ tok)
    (hw : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat)
    (h : IdleCDOCreditVault._accrueManagementFee ctx s = .success v t)
    (k : StorageKey) (hf : k ≠ .slot unclaimedFeesSlot)
    (hp : k ≠ .slot pendingManagementFeesSlot)
    (ht : k ≠ .slot latestHarvestBlockSlot) : t.storageWords k = s.storageWords k := by
  obtain ⟨c, r, rfl⟩ := accrueManagementFee_value href hne hst hw h
  simp only [withCallsRd_storageWords, managementAccruedState,
    ContractState.storageWords_writeSlot]
  rw [if_neg (by simpa using ht), if_neg (by simpa using hf), if_neg (by simpa using hp)]

end ParetoCreditVault.Audit.Verity.Source.Steps
