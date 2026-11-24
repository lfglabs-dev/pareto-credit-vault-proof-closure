import ParetoCreditVault.Audit.Verity.Source.Price1Proof

/-!
`BackingInv`: CDO backing invariant over the generated storage, stated with
the same projections as `Price1` (`unclaimedFeesOf`, `pendingManagementFeesOf`),
`Price1Proof` (`supplyOf`, A-P2 `NoUnregisteredNavDrop`) and the
`Interest1Stop.FeeFloorInv` convention (a `Prop` over `ContractState` reading
CDO slots through their `.slot` numbers and comparing `.val` naturals).

Status: source only, not kernel-checked.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingDefs
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

abbrev unclaimedFeesOf (s : ContractState) : Nat := Price1.unclaimedFeesOf s

abbrev pendingMgmtFeesOf (s : ContractState) : Nat := Price1.pendingManagementFeesOf s

abbrev navAAOf (s : ContractState) : Nat :=
  (s.readSlot IdleCDOCreditVault.lastNAVAA.slot).val

abbrev navBBOf (s : ContractState) : Nat :=
  (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val

/-- Strategy-token balance of the CDO: the first `balanceOf` read of
`getContractValue` (`Steps.contractValue`, strategy `_balances` slot 101). -/
abbrev stratBalOf (s : ContractState) : Nat :=
  (s.storageWords (.scoped (s.readAddrSlot IdleCDOCreditVault.strategyToken.slot).toNat
    (.map 101 s.thisAddress))).val

/-- Underlying balance of the CDO: the second `balanceOf` read of
`getContractValue` (ERC-20 `_balances` slot 0). -/
abbrev tokenBalOf (s : ContractState) : Nat :=
  (s.storageWords (.scoped (s.readAddrSlot IdleCDOCreditVault.token.slot).toNat
    (.map 0 s.thisAddress))).val

/-- An empty tranche carries no saved NAV, for each tranche independently. -/
def SupplyZeroImpliesNavZero (s : ContractState) : Prop :=
  ((Price1Proof.supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val = 0 →
    navAAOf s = 0) ∧
  ((Price1Proof.supplyOf s (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot)).val = 0 →
    navBBOf s = 0)

structure BackingInv (s : ContractState) : Prop where
  fees_le : pendingMgmtFeesOf s ≤ unclaimedFeesOf s
  backing : navAAOf s + navBBOf s + (unclaimedFeesOf s - pendingMgmtFeesOf s) ≤ stratBalOf s
  supplyZero : SupplyZeroImpliesNavZero s
  feeReceiver_ne : s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ s.thisAddress
  owner_ne : s.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ s.thisAddress

theorem BackingInv.navSum_le {s : ContractState} (h : BackingInv s) :
    navAAOf s + navBBOf s ≤ stratBalOf s := by
  have h2 := h.backing
  omega

theorem BackingInv.navAA_zero {s : ContractState} (h : BackingInv s)
    (hz : (Price1Proof.supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val = 0) :
    navAAOf s = 0 := by
  have h0 := h.supplyZero
  unfold SupplyZeroImpliesNavZero at h0
  exact h0.1 hz

theorem BackingInv.navBB_zero {s : ContractState} (h : BackingInv s)
    (hz : (Price1Proof.supplyOf s (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot)).val = 0) :
    navBBOf s = 0 := by
  have h0 := h.supplyZero
  unfold SupplyZeroImpliesNavZero at h0
  exact h0.2 hz

/-- Arithmetic core of A-P2 from `BackingInv`: if the post-accrual NAV `nav`
and post-accrual unclaimed fees `uf1` satisfy the `getContractValue` identity
`nav + uf1 = stratBal + tokenBal`, accrual does not lower `unclaimedFees`, and
the staged management fees are covered by the underlying balance, then the
saved NAVs are covered by `nav` plus the newly accrued fees. -/
theorem navBound_of_backing {s : ContractState} (hb : BackingInv s) (nav uf1 : Nat)
    (hsum : nav + uf1 = stratBalOf s + tokenBalOf s)
    (hmono : unclaimedFeesOf s ≤ uf1)
    (hpend : pendingMgmtFeesOf s ≤ tokenBalOf s) :
    navAAOf s + navBBOf s ≤ nav + (uf1 - unclaimedFeesOf s) := by
  have h1 := hb.fees_le
  have h2 := hb.backing
  omega

/-- A-P2 from `BackingInv` plus the exact premises it does not contain:
`hread` (the `getContractValue` identity on the post-accrual state under the
fixed `Price1.ctx`, together with the `int256` range of the observed NAV) and
`hpend` (staged management fees covered by the CDO underlying balance). -/
theorem noUnregisteredNavDrop_of_backing {s : ContractState} (hb : BackingInv s)
    (hread : ∀ s1 s2 nav,
      IdleCDOCreditVault._accrueManagementFee Price1.ctx s = ContractResult.success () s1 →
      IdleCDOCreditVault.getContractValue Price1.ctx s1 = ContractResult.success nav s2 →
      nav.val + (s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val =
          stratBalOf s + tokenBalOf s ∧
        nav.val < 2 ^ 255)
    (hpend : pendingMgmtFeesOf s ≤ tokenBalOf s) :
    Price1Proof.NoUnregisteredNavDrop s := by
  unfold Price1Proof.NoUnregisteredNavDrop
  intro s1 s2 nav hacc hnav
  obtain ⟨hsum, hlt⟩ := hread s1 s2 nav hacc hnav
  obtain ⟨f, p, x, y, -, rfl, hxle, -⟩ := Price1Proof.accrue_shape Price1.ctx s s1 hacc
  have hs1_uf : ((((f.writeSlot IdleCDOCreditVault.pendingManagementFees.slot p).writeSlot
      IdleCDOCreditVault.unclaimedFees.slot x).writeSlot
      IdleCDOCreditVault.latestHarvestBlock.slot y).readSlot
      IdleCDOCreditVault.unclaimedFees.slot).val = x.val := by
    simp (disch := decide) only [ContractState.readSlot_writeSlot_other,
      ContractState.readSlot_writeSlot_same]
  rw [hs1_uf] at hsum ⊢
  refine ⟨hlt, ?_⟩
  have h1 := hb.fees_le
  have h2 := hb.backing
  simp only [pendingMgmtFeesOf, unclaimedFeesOf, Price1.unclaimedFeesOf,
    Price1.pendingManagementFeesOf, navAAOf, navBBOf, stratBalOf, tokenBalOf] at h1 h2 hsum hpend
  omega

end ParetoCreditVault.Audit.Verity.Source.BackingDefs
