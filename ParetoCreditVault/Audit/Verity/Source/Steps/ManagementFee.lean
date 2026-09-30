import ParetoCreditVault.Audit.Verity.Source.Steps.AccountingReads
import ParetoCreditVault.Audit.Verity.Source.Steps.AccountingLinks

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Cdo

abbrev unclaimedFeesSlot : Nat := IdleCDOCreditVault.unclaimedFees.slot
abbrev latestHarvestBlockSlot : Nat := IdleCDOCreditVault.latestHarvestBlock.slot
abbrev managementFeeSlot : Nat := IdleCDOCreditVault.managementFee.slot
abbrev lastNAVAASlot : Nat := IdleCDOCreditVault.lastNAVAA.slot
abbrev lastNAVBBSlot : Nat := IdleCDOCreditVault.lastNAVBB.slot
abbrev priceAASlot : Nat := IdleCDOCreditVault.priceAA.slot
abbrev priceBBSlot : Nat := IdleCDOCreditVault.priceBB.slot

/-- Management fee for the observed managed NAV and elapsed duration. -/
def managementFeeValue (s : ContractState) (nav duration : Uint256) : Uint256 :=
  EVM.Uint256.div (EVM.Uint256.mul (EVM.Uint256.mul nav (s.readSlot managementFeeSlot)) duration)
    3153600000000

/-- The generated fee calculation is the explicit pre-state word formula. -/
theorem calculateManagementFee_value (nav duration : Uint256) {s t : ContractState} {v : Uint256}
    (h : IdleCDOCreditVault._calculateManagementFee nav duration s = .success v t) :
    v = managementFeeValue s nav duration ∧ t = s := by
  simp only [IdleCDOCreditVault._calculateManagementFee] at h
  request_run
  exact ⟨rfl, rfl⟩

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

/-- Accrued management fees, computed entirely from the pre-state. -/
def accruedManagementFees (s : ContractState) (strat : Address) : Uint256 :=
  EVM.Uint256.add (s.readSlot unclaimedFeesSlot)
    (managementFeeValue s (managedValue s strat)
      (EVM.Uint256.sub s.blockTimestamp (s.readSlot latestHarvestBlockSlot)))

/-- The two storage writes performed by management-fee accrual. -/
def managementAccruedState (s : ContractState) (strat : Address) : ContractState :=
  (s.writeSlot unclaimedFeesSlot (accruedManagementFees s strat)).writeSlot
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
  request_run
  obtain ⟨rfl, rfl⟩ := calculateManagementFee_value _ _ (by assumption)
  apply request_frame_of_eq
  simp [managementAccruedState, accruedManagementFees, managementFeeValue,
    unclaimedFeesSlot, latestHarvestBlockSlot, managementFeeSlot, withCallsRd]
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
  simp [managementAccruedState, unclaimedFeesSlot, latestHarvestBlockSlot,
    IdleCDOCreditVault.unclaimedFees, IdleCDOCreditVault.latestHarvestBlock,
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
    (ht : k ≠ .slot latestHarvestBlockSlot) : t.storageWords k = s.storageWords k := by
  obtain ⟨c, r, rfl⟩ := accrueManagementFee_value href hne hst hw h
  simp only [withCallsRd_storageWords, managementAccruedState,
    ContractState.storageWords_writeSlot]
  rw [if_neg (by simpa using ht), if_neg (by simpa using hf)]

end ParetoCreditVault.Audit.Verity.Source.Steps
