import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOCreditVault
import ParetoCreditVault.Audit.Verity.Source.Steps.RequestNormalize

/-! Explicit pre-state tranche observations for the generated accounting helpers. -/
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- ERC-20 `_totalSupply` slot of the tranche token. -/
theorem totalSupply_slot : Tokens.IdleCDOTranche._totalSupply.slot = 2 := rfl

/-- The total supply of tranche `t` as observed from the executing contract. -/
def supplyAt (s : ContractState) (t : Address) : Uint256 :=
  if s.thisAddress = t then s.readSlot 2 else s.storageWords (.contractSlot t.toNat 2)

theorem trancheSupply_inv {t : Address} {s st : ContractState} {x : Uint256}
    (h : IdleCDOCreditVault._trancheSupply t s = ContractResult.success x st) :
    x = supplyAt s t ∧ Frame s st := by
  unfold IdleCDOCreditVault._trancheSupply Contract.hopCallView supplyAt at *
  by_cases ht : s.thisAddress = t
  · simp [ht, Tokens.IdleCDOTranche.totalSupply, Verity.bind, Bind.bind, Pure.pure, Verity.pure,
      getStorage] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [ht]; rfl, s.calls, [], ?_⟩
    subst ht; rfl
  · simp [ht, Tokens.IdleCDOTranche.totalSupply, Verity.bind, Bind.bind, Pure.pure, Verity.pure,
      getStorage] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [ht]; rfl, _, _, rfl⟩

@[simp] theorem supplyAt_withCallsRd (s : ContractState) (c r) (t : Address) :
    supplyAt (withCallsRd s c r) t = supplyAt s t := rfl

theorem supplyAt_frame {a b : ContractState} (h : Frame a b) (t : Address) :
    supplyAt b t = supplyAt a t := by
  obtain ⟨c, r, rfl⟩ := h; rfl

/-- The saved price word `_tranchePrice` returns for a nonempty tranche. -/
def savedWord (s : ContractState) (t : Address) : Uint256 :=
  if t = s.readAddrSlot IdleCDOCreditVault.AATranche.slot then s.readSlot IdleCDOCreditVault.priceAA.slot
  else s.readSlot IdleCDOCreditVault.priceBB.slot

theorem tranchePrice_inv {t : Address} {s st : ContractState} {x : Uint256}
    (h : IdleCDOCreditVault._tranchePrice t s = ContractResult.success x st) :
    Frame s st ∧
      ((supplyAt s t = 0 ∧ x = s.readSlot IdleCDOCreditVault.oneToken.slot) ∨
       (supplyAt s t ≠ 0 ∧ x = savedWord s t)) := by
  unfold IdleCDOCreditVault._tranchePrice at h
  rw [bindM_success] at h
  obtain ⟨sup, s1, h1, h⟩ := h
  obtain ⟨rfl, c, r, rfl⟩ := trancheSupply_inv h1
  split at h
  · rename_i hz
    rw [bindM_success] at h
    obtain ⟨o, s2, h2, h⟩ := h
    obtain ⟨rfl, rfl⟩ := getStorage_inv h2
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    exact ⟨⟨c, r, rfl⟩, Or.inl ⟨by simpa using hz, rfl⟩⟩
  · rename_i hz
    rw [bindM_success] at h
    obtain ⟨_, s2, h2, h⟩ := h
    obtain ⟨-, rfl⟩ := pure_success.mp h2
    rw [bindM_success] at h
    obtain ⟨A, s3, h3, h⟩ := h
    obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h3
    refine ⟨?_, Or.inr ⟨by simpa using hz, ?_⟩⟩
    · split at h
      · rw [bindM_success] at h
        obtain ⟨p, s4, h4, h⟩ := h
        obtain ⟨rfl, rfl⟩ := getStorage_inv h4
        obtain ⟨rfl, rfl⟩ := pure_success.mp h
        exact ⟨c, r, rfl⟩
      · rw [bindM_success] at h
        obtain ⟨p, s4, h4, h⟩ := h
        obtain ⟨rfl, rfl⟩ := getStorage_inv h4
        obtain ⟨rfl, rfl⟩ := pure_success.mp h
        exact ⟨c, r, rfl⟩
    · unfold savedWord
      split at h
      · rename_i hA
        rw [bindM_success] at h
        obtain ⟨p, s4, h4, h⟩ := h
        obtain ⟨rfl, rfl⟩ := getStorage_inv h4
        obtain ⟨rfl, rfl⟩ := pure_success.mp h
        rw [if_pos (by simpa using hA)]; rfl
      · rename_i hA
        rw [bindM_success] at h
        obtain ⟨p, s4, h4, h⟩ := h
        obtain ⟨rfl, rfl⟩ := getStorage_inv h4
        obtain ⟨rfl, rfl⟩ := pure_success.mp h
        rw [if_neg (by simpa using hA)]; rfl


/-- Explicit price selected by the generated tranche-price helper. -/
def tranchePriceValue (s : ContractState) (tranche : Address) : Uint256 :=
  if supplyAt s tranche = 0 then s.readSlot IdleCDOCreditVault.oneToken.slot
  else savedWord s tranche

/-- Successful generated price reads equal the pre-state value function. -/
theorem tranchePrice_value {tranche : Address} {s t : ContractState} {v : Uint256}
    (h : IdleCDOCreditVault._tranchePrice tranche s = .success v t) :
    v = tranchePriceValue s tranche ∧ Frame s t := by
  obtain ⟨hf, hz | hn⟩ := tranchePrice_inv h
  · exact ⟨by simp [tranchePriceValue, hz.1, hz.2], hf⟩
  · exact ⟨by simp [tranchePriceValue, hn.1, hn.2], hf⟩

/-- The saved NAV word `_lastSavedNAV` returns for `t`. -/
def lastSavedNAVValue (s : ContractState) (t : Address) : Uint256 :=
  if t == s.readAddrSlot IdleCDOCreditVault.AATranche.slot then s.readSlot IdleCDOCreditVault.lastNAVAA.slot
  else s.readSlot IdleCDOCreditVault.lastNAVBB.slot

theorem lastSavedNAV_value {tranche : Address} {s t : ContractState} {v : Uint256}
    (h : IdleCDOCreditVault._lastSavedNAV tranche s = .success v t) :
    v = lastSavedNAVValue s tranche ∧ t = s := by
  unfold IdleCDOCreditVault._lastSavedNAV at h
  rw [bindM_success] at h
  obtain ⟨A, s1, h1, h⟩ := h
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h1
  unfold lastSavedNAVValue
  split at h
  · rename_i hA
    rw [bindM_success] at h
    obtain ⟨n, s2, h2, h⟩ := h
    obtain ⟨rfl, rfl⟩ := getStorage_inv h2
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    rw [if_pos hA]; exact ⟨rfl, rfl⟩
  · rename_i hA
    rw [bindM_success] at h
    obtain ⟨n, s2, h2, h⟩ := h
    obtain ⟨rfl, rfl⟩ := getStorage_inv h2
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    rw [if_neg hA]; exact ⟨rfl, rfl⟩

/-- The strategy's `epochNumber` observed across a view hop from `s`. -/
def strategyEpochNumberAt (s : ContractState) (strat : Address) : Uint256 :=
  if s.thisAddress = strat then s.readSlot Strategy.IdleCreditVault.epochNumber.slot
  else s.storageWords (.contractSlot strat.toNat Strategy.IdleCreditVault.epochNumber.slot)

theorem strategyEpochNumber_inv {strat : Address} {s st : ContractState} {x : Uint256}
    (h : IdleCDOCreditVault._strategyEpochNumber strat s = ContractResult.success x st) :
    x = strategyEpochNumberAt s strat ∧ Frame s st := by
  unfold IdleCDOCreditVault._strategyEpochNumber Contract.hopCallView strategyEpochNumberAt at *
  by_cases hs : s.thisAddress = strat
  · simp [hs, Strategy.IdleCreditVault.epochNumber, Verity.bind, Bind.bind, Pure.pure, Verity.pure,
      getStorage] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [hs]; rfl, s.calls, [], ?_⟩
    subst hs; rfl
  · simp [hs, Strategy.IdleCreditVault.epochNumber, Verity.bind, Bind.bind, Pure.pure, Verity.pure,
      getStorage] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [hs]; rfl, _, _, rfl⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
