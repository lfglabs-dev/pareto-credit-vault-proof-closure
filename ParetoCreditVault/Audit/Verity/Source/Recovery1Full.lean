import ParetoCreditVault.Audit.Verity.Source.TokenConsistency
import ParetoCreditVault.Audit.Verity.Source.Steps.Claims
import ParetoCreditVault.Audit.Spec.Predicates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ParetoCreditVault.Audit.Verity.Source.Recovery1Full

open ParetoCreditVault.Audit.Common.Exec
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps

/-- The generated successful finalization records one price and applies that
same price to the BB basis. Initialization is included in the snapshot. -/
theorem successful_shared_multiplier {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    t.readSlot 225 = 1 ∧
    t.readSlot 222 = finalRecoveryReserve (recoverySnapshot s) recovered ∧
    t.readSlot 223 = finalRecoveryPrice (recoverySnapshot s) (s.readAddrSlot 205) recovered ∧
    nav = bbRecoveryBasis (recoverySnapshot s) (s.readAddrSlot 205)
      (cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205))
      (activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) *
      t.readSlot 223 / IdleCreditVault.RECOVERY_FULL := by
  have hc := finalizeDefaultRecovery_channels href hne hSU h
  have hp : t.readSlot 223 = finalRecoveryPrice (recoverySnapshot s) (s.readAddrSlot 205) recovered := hc.2.2.1
  refine ⟨hc.2.2.2.1, hc.2.1, hp, ?_⟩
  rw [hp]
  exact hc.1

/-- Current normal/APR0 pending receipts and the complete current instant
claim bucket occur once; partial prefunding contributes separately to R0. -/
theorem current_instant_channels (s : ContractState) (hpending : s.readSlot 212 ≠ 0) :
    pendingClaimBasis s = s.readSlot 211 + s.readMapUint 229 (s.readSlot 216) ∧
    prefundedInstantReserve s =
      if s.readMapUint 229 (s.readSlot 216) > s.readSlot 212 then
        s.readMapUint 229 (s.readSlot 216) - s.readSlot 212 else 0 := by
  simp [pendingClaimBasis, prefundedInstantReserve, hpending]

/-- Without pending instant claims, the historical instant bucket contributes
neither to pending basis nor to prefunding. -/
theorem no_pending_instant_channels (s : ContractState) (hpending : s.readSlot 212 = 0) :
    pendingClaimBasis s = s.readSlot 211 ∧ prefundedInstantReserve s = 0 := by
  simp [pendingClaimBasis, prefundedInstantReserve, hpending]

/-- Successful finalization starts with the finalized flag clear, for every
state, including states requiring recovery initialization. -/
theorem success_not_previously_finalized {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    s.readSlot 225 = 0 := by
  simp only [IdleCreditVault.finalizeDefaultRecovery, bind_assoc_c, pure_bind_c] at h
  peel auth a ha
  obtain ⟨hcaller, rfl⟩ := _onlyIdleCDO_success ha
  peel initialized i hi
  have hinit := _ensureDefaultRecoveryInitialized_success hi
  peel cdo j hcdo
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv hcdo
  peel finalized j hfinalized
  obtain ⟨rfl, rfl⟩ := getStorage_inv hfinalized
  obtain ⟨hg, h⟩ | ⟨hg, h⟩ := contractIte_success h
  · peel bad j hbad
    exact absurd hbad revertCustomError_not_success
  · simp only [IdleCreditVault.defaultRecoveryFinalized,
      ContractState.readSlot, ContractState.storage] at hg ⊢
    rw [hinit.1] at hg
    simpa [recoveryInitializedWords] using hg

/-- The successful generated path reads a true default flag from the actual
CDO storage through a faithful linked view. -/
theorem success_requires_default {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    s.storageWords (.contractSlot (s.readAddrSlot 205).toNat
      Cdo.IdleCDOEpochVariant.defaulted.slot) ≠ 0 := by
  simp only [IdleCreditVault.finalizeDefaultRecovery, bind_assoc_c, pure_bind_c] at h
  peel auth a ha
  obtain ⟨hcaller, rfl⟩ := _onlyIdleCDO_success ha
  peel initialized i hi
  have hinit := _ensureDefaultRecoveryInitialized_success hi
  have wi := recoveryInitialized_wiring hinit
  peel cdo j hcdo
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv hcdo
  peel finalized j hfinalized
  obtain ⟨rfl, rfl⟩ := getStorage_inv hfinalized
  obtain ⟨hg, h⟩ | ⟨hg, h⟩ := contractIte_success h
  · peel bad j hbad
    exact absurd hbad revertCustomError_not_success
  · peel defaulted j2 hd
    simp only [IdleCreditVault._cdoDefaulted, bind_assoc_c, pure_bind_c] at hd
    rw [bindM_success] at hd
    obtain ⟨b, j3, hread, hpure⟩ := hd
    obtain ⟨rfl, rfl⟩ := pure_success.mp hpure
    have hr : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
      simpa only [wi.1, wi.2.2 205, wi.2.2 204] using href
    have hn : j.thisAddress ≠ j.readAddrSlot 205 := by
      simpa only [wi.1, wi.2.2 205] using hne
    have hb := linkedBool_read hr
      (name := "IIdleCDOEpochVariant.defaulted")
      (fld := Cdo.IdleCDOEpochVariant.defaulted)
      (by simp [Links.paretoLinks, Links.cdoLinks]) hn hread
    obtain ⟨hg, h⟩ | ⟨hg, h⟩ := contractIte_success h
    · peel bad j hbad
      exact absurd hbad revertCustomError_not_success
    · have htrue : b = true := by simpa using hg
      rw [htrue] at hb
      have hw : j.storageWords (.contractSlot (j.readAddrSlot 205).toNat
        Cdo.IdleCDOEpochVariant.defaulted.slot) ≠ 0 := by simpa using hb.symm
      simp only [wi.2.2 205] at hw
      rw [hinit.1] at hw
      simpa [recoveryInitializedWords] using hw

/-- After any successful generated finalization, no second call can succeed,
regardless of its caller, recovery amount, source, or executable context. -/
theorem no_second_success {ctx ctx' : Contracts.ExecutableCallContext}
    {s t u : ContractState} {source source' : Address} {recovered recovered' nav nav' : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    IdleCreditVault.finalizeDefaultRecovery ctx' recovered' source' t ≠ ContractResult.success nav' u := by
  intro hsecond
  have hzero := success_not_previously_finalized hsecond
  have hone := (successful_shared_multiplier href hne hSU h).1
  rw [hone] at hzero
  exact (by decide : (1 : Uint256) ≠ 0) hzero

theorem success_total_basis_nonzero {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    (cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205) +
      activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) +
      pendingClaimBasis (recoverySnapshot s) ≠ 0 := by
  simp only [IdleCreditVault.finalizeDefaultRecovery,bind_assoc_c,pure_bind_c] at h
  peel auth a ha
  obtain ⟨hcaller,rfl⟩ := _onlyIdleCDO_success ha
  peel initialized i hi
  have hinit := _ensureDefaultRecoveryInitialized_success hi
  peel cdo j hcdo
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hcdo
  peel finalized j hfinalized
  obtain ⟨rfl,rfl⟩ := getStorage_inv hfinalized
  have hh := contractIte_success h
  clear h
  obtain ⟨hg,h⟩ | ⟨hg,h⟩ := hh
  · peel bad j hbad
    exact absurd hbad revertCustomError_not_success
  · peel defaulted j2 hd
    simp only [IdleCreditVault._cdoDefaulted,bind_assoc_c,pure_bind_c] at hd
    rw [bindM_success] at hd
    obtain ⟨b,j3,hread,hpure⟩ := hd
    obtain ⟨rfl,rfl⟩ := pure_success.mp hpure
    obtain ⟨cs,rs,rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hread
    have hh := contractIte_success h
    clear h
    obtain ⟨hb,h⟩ | ⟨hb,h⟩ := hh
    · peel bad j3 hbad
      exact absurd hbad revertCustomError_not_success
    · have hh := contractIte_success h
      clear h
      obtain ⟨hsource,h⟩ | ⟨hsource,h⟩ := hh
      · peel bad j3 hbad
        exact absurd hbad revertCustomError_not_success
      · peel activeBalance0 j3 hbal0
        have wi := recoveryInitialized_wiring hinit
        have hr : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
          simpa only [wi.1,wi.2.2 205,wi.2.2 204] using href
        have hneJ : j.thisAddress ≠ j.readAddrSlot 205 := by
          simpa only [wi.1,wi.2.2 205] using hne
        have heB0 := _cdoGetContractValue_refined_success (s := withCallsRd j cs rs) hr hneJ rfl rfl hbal0
        obtain ⟨rfl,cB0,rB0,rfl⟩ := heB0
        peel activeInterest j3 hinterest
        have heI := _defaultActiveInterestBasis_refined_success (s := withCallsRd (withCallsRd j cs rs) cB0 rB0) hr hneJ hinterest
        obtain ⟨rfl,cI,rI,rfl⟩ := heI
        peel activeBasis j3 hactive
        claims_prim hactive
        peel bbBasis j3 hbb
        have heBB := _defaultBBBasis_refined_success
          (s := withCallsRd (withCallsRd (withCallsRd j cs rs) cB0 rB0) cI rI) hr hneJ hbb
        obtain ⟨rfl,cB,rB,rfl⟩ := heBB
        peel pending j3 hpending
        obtain ⟨rfl,rfl⟩ := defaultPendingClaimBasis_success hpending
        peel total j3 htotal
        claims_prim htotal
        have hh := contractIte_success h
        clear h
        obtain ⟨hzero,h⟩ | ⟨hzero,h⟩ := hh
        · peel bad j3 hbad
          exact absurd hbad revertCustomError_not_success
        · have wi := recoveryInitialized_wiring hinit
          have hTotal : ((cdoContractValueAt j (j.readAddrSlot 205) + activeInterestBasis j (j.readAddrSlot 205)) +
              pendingClaimBasis j) ≠ 0 := by
            simpa [cdoContractValueAt_journal,pendingClaimBasis_journal,activeInterestBasis_journal,
              claimJournal_readMap,withCallsRd_readSlot,IdleCreditVault.idleCDO] using hzero
          have he := funext hinit.1
          have hCv := cdoContractValueAt_congr (s2 := recoverySnapshot a) he wi.1 (j.readAddrSlot 205)
          rw [hCv, wi.2.2 205] at hTotal
          simpa [activeInterestBasis,pendingClaimBasis,cdoWord,recoverySnapshot,
            wi.2.2 205,ContractState.readSlot,ContractState.storage,ContractState.readMap,
            ContractState.storageMap,ContractState.readMapUint,ContractState.storageMapUint,he] using hTotal

theorem success_nonzero_recovery_source {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    recovered ≠ 0 → source ≠ zeroAddress := by
  simp only [IdleCreditVault.finalizeDefaultRecovery,bind_assoc_c,pure_bind_c] at h
  peel auth a ha
  obtain ⟨hcaller,rfl⟩ := _onlyIdleCDO_success ha
  peel initialized i hi
  have hinit := _ensureDefaultRecoveryInitialized_success hi
  peel cdo j hcdo
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hcdo
  peel finalized j hfinalized
  obtain ⟨rfl,rfl⟩ := getStorage_inv hfinalized
  have hh := contractIte_success h
  clear h
  obtain ⟨hg,h⟩ | ⟨hg,h⟩ := hh
  · peel bad j hbad
    exact absurd hbad revertCustomError_not_success
  · peel defaulted j2 hd
    simp only [IdleCreditVault._cdoDefaulted,bind_assoc_c,pure_bind_c] at hd
    rw [bindM_success] at hd
    obtain ⟨b,j3,hread,hpure⟩ := hd
    obtain ⟨rfl,rfl⟩ := pure_success.mp hpure
    obtain ⟨cs,rs,rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hread
    have hh := contractIte_success h
    clear h
    obtain ⟨hb,h⟩ | ⟨hb,h⟩ := hh
    · peel bad j3 hbad
      exact absurd hbad revertCustomError_not_success
    · have hh := contractIte_success h
      clear h
      obtain ⟨hsource,h⟩ | ⟨hsource,h⟩ := hh
      · peel bad j3 hbad
        exact absurd hbad revertCustomError_not_success
      · intro hn
        simpa [hn] using hsource

theorem success_price_product_bound {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    (finalRecoveryReserve (recoverySnapshot s) recovered).val *
      IdleCreditVault.RECOVERY_FULL.val ≤ Core.MAX_UINT256 := by
  simp only [IdleCreditVault.finalizeDefaultRecovery,bind_assoc_c,pure_bind_c] at h
  peel auth a ha
  obtain ⟨hcaller,rfl⟩ := _onlyIdleCDO_success ha
  peel initialized i hi
  have hinit := _ensureDefaultRecoveryInitialized_success hi
  peel cdo j hcdo
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hcdo
  peel finalized j hfinalized
  obtain ⟨rfl,rfl⟩ := getStorage_inv hfinalized
  have hh := contractIte_success h
  clear h
  obtain ⟨hg,h⟩ | ⟨hg,h⟩ := hh
  · peel bad j hbad
    exact absurd hbad revertCustomError_not_success
  · peel defaulted j2 hd
    simp only [IdleCreditVault._cdoDefaulted,bind_assoc_c,pure_bind_c] at hd
    rw [bindM_success] at hd
    obtain ⟨b,j3,hread,hpure⟩ := hd
    obtain ⟨rfl,rfl⟩ := pure_success.mp hpure
    obtain ⟨cs,rs,rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hread
    have hh := contractIte_success h
    clear h
    obtain ⟨hb,h⟩ | ⟨hb,h⟩ := hh
    · peel bad j3 hbad
      exact absurd hbad revertCustomError_not_success
    · have hh := contractIte_success h
      clear h
      obtain ⟨hsource,h⟩ | ⟨hsource,h⟩ := hh
      · peel bad j3 hbad
        exact absurd hbad revertCustomError_not_success
      · peel activeBalance0 j3 hbal0
        have wi := recoveryInitialized_wiring hinit
        have hr : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
          simpa only [wi.1,wi.2.2 205,wi.2.2 204] using href
        have hneJ : j.thisAddress ≠ j.readAddrSlot 205 := by
          simpa only [wi.1,wi.2.2 205] using hne
        have heB0 := _cdoGetContractValue_refined_success (s := withCallsRd j cs rs) hr hneJ rfl rfl hbal0
        obtain ⟨rfl,cB0,rB0,rfl⟩ := heB0
        peel activeInterest j3 hinterest
        have heI := _defaultActiveInterestBasis_refined_success (s := withCallsRd (withCallsRd j cs rs) cB0 rB0) hr hneJ hinterest
        obtain ⟨rfl,cI,rI,rfl⟩ := heI
        peel activeBasis j3 hactive
        claims_prim hactive
        peel bbBasis j3 hbb
        have heBB := _defaultBBBasis_refined_success
          (s := withCallsRd (withCallsRd (withCallsRd j cs rs) cB0 rB0) cI rI) hr hneJ hbb
        obtain ⟨rfl,cB,rB,rfl⟩ := heBB
        peel pending j3 hpending
        obtain ⟨rfl,rfl⟩ := defaultPendingClaimBasis_success hpending
        peel total j3 htotal
        claims_prim htotal
        have hh := contractIte_success h
        clear h
        obtain ⟨hzero,h⟩ | ⟨hzero,h⟩ := hh
        · peel bad j3 hbad
          exact absurd hbad revertCustomError_not_success
        · peel prefunded j3 hprefunded
          obtain ⟨rfl,rfl⟩ := _defaultPrefundedInstantReserve_success hprefunded
          peel held j3 hheld
          obtain ⟨rfl,rfl⟩ := getStorage_inv hheld
          peel partialReserve j3 hpartial
          claims_prim hpartial
          peel reserve j3 hreserve
          claims_prim hreserve
          peel product j3 hproduct
          obtain ⟨hmul, rfl⟩ := mulU_success.mp hproduct
          have hb := (safeMulU_some hmul).2
          simp only [prefundedInstantReserve_journal, withCallsRd_readSlot] at hb
          have he := funext hinit.1
          simpa [finalRecoveryReserve,prefundedInstantReserve,recoverySnapshot,
            ContractState.readSlot,ContractState.storage,ContractState.readMapUint,
            ContractState.storageMapUint,IdleCreditVault.defaultRecoveryReserve,he,EVM.Uint256.add,Core.Uint256.add,Nat.add_comm] using hb

theorem successful_natural_multiplier {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    let T := (cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205) +
      activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) +
      pendingClaimBasis (recoverySnapshot s)
    T.val > 0 ∧ (t.readSlot 223).val =
      (finalRecoveryReserve (recoverySnapshot s) recovered).val *
      1000000000000000000 / T.val := by
  dsimp only
  have hn := success_total_basis_nonzero href hne hSU h
  have hv : ((cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205) +
      activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) +
      pendingClaimBasis (recoverySnapshot s)).val ≠ 0 := by
    intro hz
    apply hn
    apply Core.Uint256.ext
    simpa using hz
  have hb := success_price_product_bound href hne hSU h
  have hc := (successful_shared_multiplier href hne hSU h).2.2.1
  refine ⟨Nat.pos_of_ne_zero hv, ?_⟩
  rw [hc]
  unfold finalRecoveryPrice
  rw [div_val _ _ hv]
  have hlt : (finalRecoveryReserve (recoverySnapshot s) recovered).val *
      IdleCreditVault.RECOVERY_FULL.val < Core.Uint256.modulus := by
    rw [← Core.Uint256.max_uint256_succ_eq_modulus]
    omega
  rw [Core.Uint256.mul_eq_of_lt hlt]
  rfl

theorem successful_spec_instantiations {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    let T := (cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205) +
      activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) +
      pendingClaimBasis (recoverySnapshot s)
    let R := finalRecoveryReserve (recoverySnapshot s) recovered
    ParetoCreditVault.Audit.Spec.OneTimeDefaultFinalization
      (s.storageWords (.contractSlot (s.readAddrSlot 205).toNat
        Cdo.IdleCDOEpochVariant.defaulted.slot) != 0)
      (s.readSlot 225 != 0) (t.readSlot 225 != 0)
      R.val T.val (t.readSlot 223).val ∧
    ParetoCreditVault.Audit.Spec.RecoveryMultiplier R.val T.val = some (t.readSlot 223).val := by
  dsimp only
  have hm := successful_natural_multiplier href hne hSU h
  have hd := success_requires_default href hne h
  have hs := success_not_previously_finalized h
  have ht := (successful_shared_multiplier href hne hSU h).1
  have hn : ((cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205) +
      activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) +
      pendingClaimBasis (recoverySnapshot s)).val ≠ 0 := Nat.ne_of_gt hm.1
  constructor
  · refine ⟨by simpa using hd, by simp [hs], by rw [ht]; decide, hm.1, hm.2⟩
  · simp only [ParetoCreditVault.Audit.Spec.RecoveryMultiplier, hn, if_false]
    exact congrArg some hm.2.symm

theorem successful_recovery_regimes {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    let T := (cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205) +
      activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) +
      pendingClaimBasis (recoverySnapshot s)
    let R := finalRecoveryReserve (recoverySnapshot s) recovered
    (R.val = 0 → (t.readSlot 223).val = 0) ∧
    (R.val * 1000000000000000000 < T.val → (t.readSlot 223).val = 0) ∧
    (R.val < T.val → (t.readSlot 223).val < 1000000000000000000) ∧
    (R.val = T.val → (t.readSlot 223).val = 1000000000000000000) ∧
    (T.val ≤ R.val → 1000000000000000000 ≤ (t.readSlot 223).val) := by
  dsimp only
  have hm := successful_natural_multiplier href hne hSU h
  rw [hm.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hz; simp [hz]
  · intro hs; exact Nat.div_eq_of_lt hs
  · intro hs
    apply (Nat.div_lt_iff_lt_mul hm.1).2
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hs (by decide : 0 < 1000000000000000000)
  · intro hp
    rw [hp]
    exact Nat.mul_div_cancel_left _ hm.1
  · intro ha
    apply (Nat.le_div_iff_mul_le hm.1).2
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right 1000000000000000000 ha

theorem successful_active_common_multiplier {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    t.readMap 101 (s.readAddrSlot 205) =
      (cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205) +
        activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) *
      t.readSlot 223 / IdleCreditVault.RECOVERY_FULL := by
  have hp := (successful_shared_multiplier href hne hSU h).2.2.1
  rw [hp]
  exact (finalizeDefaultRecovery_shares href hne hSU h).1

theorem successful_preserves_claim_receipts {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    ∀ user : Address,
      t.readMap 209 user = s.readMap 209 user ∧
      t.readMap 227 user = s.readMap 227 user ∧
      (∀ epoch : Uint256, t.readMapChain 228 [user.toNat, epoch.val] 0 =
        s.readMapChain 228 [user.toNat, epoch.val] 0) ∧
      (∀ epoch : Uint256, t.readMapChain 226 [user.toNat, epoch.val] 0 =
        s.readMapChain 226 [user.toNat, epoch.val] 0) ∧
      ∀ offset : Nat, t.readMapChain 219 [user.toNat] offset =
        s.readMapChain 219 [user.toNat] offset := by
  intro user
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact finalizeDefaultRecovery_frame href hne hSU h _ (Or.inr rfl)
      (by simp [RecoveryFinalKey])
  · exact finalizeDefaultRecovery_frame href hne hSU h _ (Or.inr rfl)
      (by simp [RecoveryFinalKey])
  · intro epoch
    exact finalizeDefaultRecovery_frame href hne hSU h _ (Or.inr rfl)
      (by simp [RecoveryFinalKey])
  · intro epoch
    exact finalizeDefaultRecovery_frame href hne hSU h _ (Or.inr rfl)
      (by simp [RecoveryFinalKey])
  · intro offset
    exact finalizeDefaultRecovery_frame href hne hSU h _ (Or.inr rfl)
      (by simp [RecoveryFinalKey])

/-- Waiving the CDO fee leaves the full positive net interest in the basis. -/
theorem active_interest_fee_waived (s : ContractState) (C : Address)
    (hfee : cdoWord s C 227 = 0) :
    activeInterestBasis s C =
      if cdoWord s C 289 ≤ cdoWord s C 294 then 0
      else cdoWord s C 289 - cdoWord s C 294 := by
  simp [activeInterestBasis,hfee,Core.Uint256.mul_zero,Core.Uint256.sub_zero,
    EVM.Uint256.mul,Core.Uint256.div,Core.Uint256.ofNat]

/-- BB principal and interest use the source's saved NAV and APR split. -/
theorem bb_basis_with_split (s : ContractState) (C : Address) (balance interest : Uint256)
    (hbb : cdoWord s C 223 ≠ 0) (hactive : balance + interest ≠ 0)
    (haa : cdoWord s C 222 ≠ 0) :
    bbRecoveryBasis s C balance interest =
      balance * cdoWord s C 223 / (cdoWord s C 222 + cdoWord s C 223) +
      interest * (100000 - cdoWord s C 218) / 100000 := by
  simp [bbRecoveryBasis,hbb,hactive,haa]

theorem successful_total_basis_sum {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    ((cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205) +
      activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) +
      pendingClaimBasis (recoverySnapshot s)).val =
      (cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205)).val +
      (activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)).val +
      (pendingClaimBasis (recoverySnapshot s)).val := by
  simp only [IdleCreditVault.finalizeDefaultRecovery,bind_assoc_c,pure_bind_c] at h
  peel auth a ha
  obtain ⟨hcaller,rfl⟩ := _onlyIdleCDO_success ha
  peel initialized i hi
  have hinit := _ensureDefaultRecoveryInitialized_success hi
  peel cdo j hcdo
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hcdo
  peel finalized j hfinalized
  obtain ⟨rfl,rfl⟩ := getStorage_inv hfinalized
  have hh := contractIte_success h
  clear h
  obtain ⟨hg,h⟩ | ⟨hg,h⟩ := hh
  · peel bad j hbad
    exact absurd hbad revertCustomError_not_success
  · peel defaulted j2 hd
    simp only [IdleCreditVault._cdoDefaulted,bind_assoc_c,pure_bind_c] at hd
    rw [bindM_success] at hd
    obtain ⟨b,j3,hread,hpure⟩ := hd
    obtain ⟨rfl,rfl⟩ := pure_success.mp hpure
    obtain ⟨cs,rs,rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hread
    have hh := contractIte_success h
    clear h
    obtain ⟨hb,h⟩ | ⟨hb,h⟩ := hh
    · peel bad j3 hbad
      exact absurd hbad revertCustomError_not_success
    · have hh := contractIte_success h
      clear h
      obtain ⟨hsource,h⟩ | ⟨hsource,h⟩ := hh
      · peel bad j3 hbad
        exact absurd hbad revertCustomError_not_success
      · peel activeBalance0 j3 hbal0
        have wi := recoveryInitialized_wiring hinit
        have hr : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
          simpa only [wi.1,wi.2.2 205,wi.2.2 204] using href
        have hneJ : j.thisAddress ≠ j.readAddrSlot 205 := by
          simpa only [wi.1,wi.2.2 205] using hne
        have heB0 := _cdoGetContractValue_refined_success (s := withCallsRd j cs rs) hr hneJ rfl rfl hbal0
        obtain ⟨rfl,cB0,rB0,rfl⟩ := heB0
        peel activeInterest j3 hinterest
        have heI := _defaultActiveInterestBasis_refined_success (s := withCallsRd (withCallsRd j cs rs) cB0 rB0) hr hneJ hinterest
        obtain ⟨rfl,cI,rI,rfl⟩ := heI
        peel activeBasis j3 hactive
        obtain ⟨haddActive,rfl⟩ := addU_success.mp hactive
        have haNat := (safeAddU_some haddActive).1
        obtain rfl := checkedAdd_value haddActive
        peel bbBasis j3 hbb
        have heBB := _defaultBBBasis_refined_success
          (s := withCallsRd (withCallsRd (withCallsRd j cs rs) cB0 rB0) cI rI) hr hneJ hbb
        obtain ⟨rfl,cB,rB,rfl⟩ := heBB
        peel pending j3 hpending
        obtain ⟨rfl,rfl⟩ := defaultPendingClaimBasis_success hpending
        peel total j3 htotal
        obtain ⟨haddTotal,rfl⟩ := addU_success.mp htotal
        have htNat := (safeAddU_some haddTotal).1
        obtain rfl := checkedAdd_value haddTotal
        have hh := contractIte_success h
        clear h
        obtain ⟨hzero,h⟩ | ⟨hzero,h⟩ := hh
        · peel bad j3 hbad
          exact absurd hbad revertCustomError_not_success
        · rw [haNat] at htNat
          have wi := recoveryInitialized_wiring hinit
          have he := funext hinit.1
          simp only [cdoContractValueAt_journal,pendingClaimBasis_journal,activeInterestBasis_journal,
            claimJournal_readMap,withCallsRd_readSlot,IdleCreditVault.idleCDO] at htNat
          have hCv := cdoContractValueAt_congr (s2 := recoverySnapshot a) he wi.1 (j.readAddrSlot 205)
          rw [hCv, wi.2.2 205] at htNat
          simpa [activeInterestBasis,pendingClaimBasis,cdoWord,recoverySnapshot,wi.2.2 205,
            ContractState.readMap,ContractState.storageMap,ContractState.readSlot,
            ContractState.storage,ContractState.readMapUint,ContractState.storageMapUint,he] using htNat

theorem successful_reserve_sum {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    (finalRecoveryReserve (recoverySnapshot s) recovered).val =
      recovered.val + (prefundedInstantReserve (recoverySnapshot s)).val +
      ((recoverySnapshot s).readSlot 222).val := by
  simp only [IdleCreditVault.finalizeDefaultRecovery,bind_assoc_c,pure_bind_c] at h
  peel auth a ha
  obtain ⟨hcaller,rfl⟩ := _onlyIdleCDO_success ha
  peel initialized i hi
  have hinit := _ensureDefaultRecoveryInitialized_success hi
  peel cdo j hcdo
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hcdo
  peel finalized j hfinalized
  obtain ⟨rfl,rfl⟩ := getStorage_inv hfinalized
  have hh := contractIte_success h
  clear h
  obtain ⟨hg,h⟩ | ⟨hg,h⟩ := hh
  · peel bad j hbad
    exact absurd hbad revertCustomError_not_success
  · peel defaulted j2 hd
    simp only [IdleCreditVault._cdoDefaulted,bind_assoc_c,pure_bind_c] at hd
    rw [bindM_success] at hd
    obtain ⟨b,j3,hread,hpure⟩ := hd
    obtain ⟨rfl,rfl⟩ := pure_success.mp hpure
    obtain ⟨cs,rs,rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hread
    have hh := contractIte_success h
    clear h
    obtain ⟨hb,h⟩ | ⟨hb,h⟩ := hh
    · peel bad j3 hbad
      exact absurd hbad revertCustomError_not_success
    · have hh := contractIte_success h
      clear h
      obtain ⟨hsource,h⟩ | ⟨hsource,h⟩ := hh
      · peel bad j3 hbad
        exact absurd hbad revertCustomError_not_success
      · peel activeBalance0 j3 hbal0
        have wi := recoveryInitialized_wiring hinit
        have hr : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
          simpa only [wi.1,wi.2.2 205,wi.2.2 204] using href
        have hneJ : j.thisAddress ≠ j.readAddrSlot 205 := by
          simpa only [wi.1,wi.2.2 205] using hne
        have heB0 := _cdoGetContractValue_refined_success (s := withCallsRd j cs rs) hr hneJ rfl rfl hbal0
        obtain ⟨rfl,cB0,rB0,rfl⟩ := heB0
        peel activeInterest j3 hinterest
        have heI := _defaultActiveInterestBasis_refined_success (s := withCallsRd (withCallsRd j cs rs) cB0 rB0) hr hneJ hinterest
        obtain ⟨rfl,cI,rI,rfl⟩ := heI
        peel activeBasis j3 hactive
        claims_prim hactive
        peel bbBasis j3 hbb
        have heBB := _defaultBBBasis_refined_success
          (s := withCallsRd (withCallsRd (withCallsRd j cs rs) cB0 rB0) cI rI) hr hneJ hbb
        obtain ⟨rfl,cB,rB,rfl⟩ := heBB
        peel pending j3 hpending
        obtain ⟨rfl,rfl⟩ := defaultPendingClaimBasis_success hpending
        peel total j3 htotal
        claims_prim htotal
        have hh := contractIte_success h
        clear h
        obtain ⟨hzero,h⟩ | ⟨hzero,h⟩ := hh
        · peel bad j3 hbad
          exact absurd hbad revertCustomError_not_success
        · peel prefunded j3 hprefunded
          obtain ⟨rfl,rfl⟩ := _defaultPrefundedInstantReserve_success hprefunded
          peel held j3 hheld
          obtain ⟨rfl,rfl⟩ := getStorage_inv hheld
          peel partialReserve j3 hpartial
          obtain ⟨hpAdd,rfl⟩ := addU_success.mp hpartial
          have hpNat := (safeAddU_some hpAdd).1
          obtain rfl := checkedAdd_value hpAdd
          peel reserve j3 hreserve
          obtain ⟨hrAdd,rfl⟩ := addU_success.mp hreserve
          have hrNat := (safeAddU_some hrAdd).1
          obtain rfl := checkedAdd_value hrAdd
          rw [hpNat] at hrNat
          have he := funext hinit.1
          simp only [prefundedInstantReserve_journal,withCallsRd_readSlot] at hrNat
          simpa [finalRecoveryReserve,prefundedInstantReserve,recoverySnapshot,
            ContractState.readSlot,ContractState.storage,ContractState.readMapUint,
            ContractState.storageMapUint,IdleCreditVault.defaultRecoveryReserve,he,
            EVM.Uint256.add,Core.Uint256.add,Nat.add_comm] using hrNat

/-- Old funded normal receipts (209/226) and earlier instant receipts
(228/229) survive the generated finalization. Its recorded price reads only
the current aggregate buckets, never these old per-user/epoch entitlements. -/
theorem old_funded_receipt_excluded {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = .success nav t)
    (user : Address) (oldEpoch : Uint256) (hold : oldEpoch ≠ s.readSlot 216) :
    t.readSlot 223 = finalRecoveryReserve (recoverySnapshot s) recovered *
      IdleCreditVault.RECOVERY_FULL /
      ((cdoContractValueAt (recoverySnapshot s) (s.readAddrSlot 205) +
        activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) +
        (if s.readSlot 212 ≠ 0 then (recoverySnapshot s).readSlot 211 +
          s.readMapUint 229 (s.readSlot 216) else (recoverySnapshot s).readSlot 211)) ∧
    t.readSlot 222 = recovered +
      (if s.readSlot 212 = 0 then 0 else
        if s.readMapUint 229 (s.readSlot 216) > s.readSlot 212 then
          s.readMapUint 229 (s.readSlot 216) - s.readSlot 212 else 0) +
      (recoverySnapshot s).readSlot 222 ∧
    t.readMap 209 user = s.readMap 209 user ∧
    t.readMapChain 226 [user.toNat, oldEpoch.val] 0 = s.readMapChain 226 [user.toNat, oldEpoch.val] 0 ∧
    t.readMapChain 228 [user.toNat, oldEpoch.val] 0 = s.readMapChain 228 [user.toNat, oldEpoch.val] 0 ∧
    t.readMapUint 229 oldEpoch = s.readMapUint 229 oldEpoch := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hp := (successful_shared_multiplier href hne hSU h).2.2.1
    simpa [finalRecoveryPrice,pendingClaimBasis,recoverySnapshot,recoveryInitializedWords,
      ContractState.readSlot,ContractState.storage,ContractState.readMapUint,ContractState.storageMapUint] using hp
  · have hr := (successful_shared_multiplier href hne hSU h).2.1
    simpa [finalRecoveryReserve,prefundedInstantReserve,recoverySnapshot,recoveryInitializedWords,
      ContractState.readSlot,ContractState.storage,ContractState.readMapUint,ContractState.storageMapUint] using hr
  all_goals apply finalizeDefaultRecovery_frame href hne hSU h
  all_goals first | exact Or.inr rfl | simp [RecoveryFinalKey]

/-- The source's fee waiver is an effect of the generated public CDO step,
not an assumption that the pre-finalization interest fee was already zero. -/
theorem public_finalization_fee_waiver {ctx : Contracts.ExecutableCallContext}
    {strat tok : Address} {s t : ContractState} {amount : Uint256} {source : Address} {u : Unit}
    (hI : StepsCdo.CdoInv strat tok s)
    (h : Cdo.IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success u t) :
    t.readSlot Cdo.IdleCDOEpochVariant.fee.slot = 0 ∧
    t.readSlot Cdo.IdleCDOEpochVariant.managementFee.slot = 0 ∧
    t.readSlot Cdo.IdleCDOEpochVariant.unclaimedFees.slot = 0 :=
  ⟨(finalizeDefault_fees hI h).1,(finalizeDefault_fees hI h).2,finalizeDefault_unclaimedFees hI h⟩

/-- The public CDO entry consumes the strategy's BB NAV scaled by its common
recovery multiplier, then records the actual AA/BB NAVs and prices from the
merged accounting summary. The forced accounting branch is retained. -/
theorem public_finalization_prices {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s t : ContractState}
    {amount : Uint256} {source : Address} {u : Unit}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hI : StepsCdo.CdoInv strat tok s) (hw : CdoWired strat tok aa bb s)
    (h : Cdo.IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success u t) :
    ∃ a d z : ContractState, ∃ bbNAV : Uint256,
      Jrnl s a ∧ Jrnl (skimState a tok) d ∧
      bbNAV = finalBBNAV (recoverySnapshot (d.enterHop d.thisAddress strat))
        ((d.enterHop d.thisAddress strat).readAddrSlot 205) amount ∧
      let m := d.exitHop z d.thisAddress strat
      let seed := defaultAccountingSeed m strat bbNAV
      let q := seed.writeSlot 1211023 1
      seed.readSlot Cdo.IdleCDOEpochVariant.lastNAVAA.slot =
        m.storageWords (.scoped strat.toNat (.map 101 m.thisAddress)) - bbNAV ∧
      seed.readSlot 227 = 0 ∧ seed.readSlot 241 = 0 ∧ seed.readSlot 225 = 0 ∧
      t.readSlot Cdo.IdleCDOEpochVariant.lastNAVAA.slot = uaNewNavAA q strat tok ∧
      t.readSlot Cdo.IdleCDOEpochVariant.lastNAVBB.slot = uaNewNavBB q strat tok ∧
      t.readSlot Cdo.IdleCDOEpochVariant.priceAA.slot =
        (if uaShutdown q strat tok && uaNav q strat tok == 0 then 0 else (uaAA q strat tok).1) ∧
      t.readSlot Cdo.IdleCDOEpochVariant.priceBB.slot = (uaBB q strat tok).1 := by
  obtain ⟨a,d,z,bbNAV,ha,hd,hr,hacc⟩ := finalizeDefault_accounting href hI hw h
  refine ⟨a,d,z,bbNAV,ha,hd,(recoveryFinalPost_accounting hr).1,?_,?_,?_,?_,hacc⟩
  all_goals simp [defaultAccountingSeed,Cdo.IdleCDOEpochVariant.lastNAVAA,
    ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
    ContractState.withStorageWords]

/-- The pin has distinct uint-keyed and mapping-struct channels. A nonzero
mapChain-229 word is not the instant bucket read by the generated helper. -/
theorem instant_channel_separation :
    let s := (Verity.defaultState.writeSlot 212 1).writeMapChain 229 [0] 0 2
    s.readMapChain 229 [0] 0 = 2 ∧ s.readMapUint 229 0 = 0 ∧
      IdleCreditVault.defaultPendingClaimBasis s = .success 0 s := by
  refine ⟨rfl,rfl,?_⟩
  rfl

set_option hygiene false in
macro "review_funded_shares" : tactic => `(tactic| first
  | (have ht0 := ClaimCore.safeTransferFrom_spec (h := by assumption)
     have hunder := wb.2.2 204
     simp only [readAddrSlot_writeSlot,withCallsRd_readAddrSlot] at hunder
     have hthis := wb.1
     change _ = j.thisAddress at hthis
     have ht := ht0 (by simpa only [IdleCreditVault.underlyingToken,hunder,hthis,wi.1,wi.2.2 204] using hSU)
     have hb := ht.1
     simpa [IdleCreditVault.underlyingToken,ClaimCore.ubal,ha,hs,hw,wi.2.2 204,hinit.1,finalRecoveryWords,recoveryInitializedWords,
       ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeSlot,
       ContractState.withStorageWords,withCallsRd] using hb)
)

set_option hygiene false in
macro "review_funded_plain" : tactic => `(tactic| first
  | (have ht0 := ClaimCore.safeTransferFrom_spec (h := by assumption)
     have hSUj : j.thisAddress.toNat ≠ (j.readAddrSlot 204).toNat := by
       simpa only [wi.1,wi.2.2 204] using hSU
     have ht := ht0 (by simpa only [IdleCreditVault.underlyingToken,readAddrSlot_writeSlot,
       withCallsRd_readAddrSlot,recoveryWriteSlot_this,withCallsRd_thisAddress] using hSUj)
     have hb := ht.1
     simpa [IdleCreditVault.underlyingToken,ClaimCore.ubal,wi.2.2 204,hinit.1,finalRecoveryWords,recoveryInitializedWords,
       ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeSlot,
       ContractState.withStorageWords,withCallsRd] using hb)
)

set_option maxHeartbeats 4000000 in
theorem success_recovery_source_balance {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    recovered ≤ ClaimCore.ubal s (s.readAddrSlot 204) source := by
  simp only [IdleCreditVault.finalizeDefaultRecovery,bind_assoc_c,pure_bind_c] at h
  peel auth a ha
  obtain ⟨hcaller,rfl⟩ := _onlyIdleCDO_success ha
  peel initialized i hi
  have hinit := _ensureDefaultRecoveryInitialized_success hi
  peel cdo j hcdo
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hcdo
  peel finalized j hfinalized
  obtain ⟨rfl,rfl⟩ := getStorage_inv hfinalized
  have hh := contractIte_success h
  clear h
  obtain ⟨hg,h⟩ | ⟨hg,h⟩ := hh
  · peel bad j hbad
    exact absurd hbad revertCustomError_not_success
  · peel defaulted j2 hd
    simp only [IdleCreditVault._cdoDefaulted,bind_assoc_c,pure_bind_c] at hd
    rw [bindM_success] at hd
    obtain ⟨b,j3,hread,hpure⟩ := hd
    obtain ⟨rfl,rfl⟩ := pure_success.mp hpure
    obtain ⟨cs,rs,rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hread
    have hh := contractIte_success h
    clear h
    obtain ⟨hb,h⟩ | ⟨hb,h⟩ := hh
    · peel bad j3 hbad
      exact absurd hbad revertCustomError_not_success
    · have hh := contractIte_success h
      clear h
      obtain ⟨hsource,h⟩ | ⟨hsource,h⟩ := hh
      · peel bad j3 hbad
        exact absurd hbad revertCustomError_not_success
      · peel activeBalance0 j3 hbal0
        have wi := recoveryInitialized_wiring hinit
        have hr : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
          simpa only [wi.1,wi.2.2 205,wi.2.2 204] using href
        have hneJ : j.thisAddress ≠ j.readAddrSlot 205 := by
          simpa only [wi.1,wi.2.2 205] using hne
        have heB0 := _cdoGetContractValue_refined_success (s := withCallsRd j cs rs) hr hneJ rfl rfl hbal0
        obtain ⟨rfl,cB0,rB0,rfl⟩ := heB0
        peel activeInterest j3 hinterest
        have heI := _defaultActiveInterestBasis_refined_success (s := withCallsRd (withCallsRd j cs rs) cB0 rB0) hr hneJ hinterest
        obtain ⟨rfl,cI,rI,rfl⟩ := heI
        peel activeBasis j3 hactive
        claims_prim hactive
        peel bbBasis j3 hbb
        have heBB := _defaultBBBasis_refined_success
          (s := withCallsRd (withCallsRd (withCallsRd j cs rs) cB0 rB0) cI rI) hr hneJ hbb
        obtain ⟨rfl,cB,rB,rfl⟩ := heBB
        peel pending j3 hpending
        obtain ⟨rfl,rfl⟩ := defaultPendingClaimBasis_success hpending
        peel total j3 htotal
        claims_prim htotal
        have hh := contractIte_success h
        clear h
        obtain ⟨hzero,h⟩ | ⟨hzero,h⟩ := hh
        · peel bad j3 hbad
          exact absurd hbad revertCustomError_not_success
        · peel prefunded j3 hprefunded
          obtain ⟨rfl,rfl⟩ := _defaultPrefundedInstantReserve_success hprefunded
          recovery_run
          all_goals simp only [cdoContractValueAt_journal,activeInterestBasis_journal,bbRecoveryBasis_journal,
            pendingClaimBasis_journal,prefundedInstantReserve_journal,claimJournal_readMap,
            withCallsRd_readSlot,withCallsRd_thisAddress,withCallsRd_sender,
            IdleCreditVault._balances,IdleCreditVault.idleCDO,IdleCreditVault.defaultRecoveryReserve,
            IdleCreditVault.defaultRecoveryPrice,IdleCreditVault.defaultRecoveryFinalized,
            IdleCreditVault.defaultRecoveryEpoch,IdleCreditVault.epochNumber,
            IdleCreditVault.defaultInstantWithdrawsFinalized,IdleCreditVault.pendingInstantWithdraws] at *
          all_goals simp only [← finalRecoveryReserve_eq,← finalRecoveryPrice_eq,← finalActiveNAV_eq,← finalBBNAV_eq] at *
          all_goals try (have hrec : ¬ (recovered != 0) = true := (by assumption)
                         have hz : recovered = 0 := by
                           by_contra hne0
                           exact hrec (bne_iff_ne.mpr hne0)
                         subst recovered
                         change (0 : Nat) ≤ _
                         exact Nat.zero_le _)
          case inl.inr.inr.inl => review_funded_plain
          all_goals first
            | (have hb := strategyBurn_success (h := by assumption)
               have wb := strategyBurn_wiring (h := by assumption)
               obtain ⟨_,_,ha,hs,hw⟩ := hb
               review_funded_shares)
            | (have hb := strategyMint_success (h := by assumption)
               have wb := strategyMint_wiring (h := by assumption)
               obtain ⟨_,ha,hs,hw⟩ := hb
               review_funded_shares)
            | review_funded_plain


open scoped BigOperators

abbrev TokenConsistency := ParetoCreditVault.Audit.Verity.Source.TokenConsistency

abbrev TokenConsistent (s : ContractState) (U : Address) : Prop :=
  TokenConsistency s U Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot

/-- Two distinct underlying holders are included in the full A-TOK-1 sum. -/
theorem tokenConsistent_pair {s : ContractState} {U a b : Address}
    (hTok : TokenConsistent s U) (hne : a ≠ b) :
    (ClaimCore.ubal s U a).val + (ClaimCore.ubal s U b).val ≤
      (s.storageWords (.contractSlot U.toNat Tokens.ERC20._totalSupply.slot)).val := by
  let i : Fin (2 ^ 160) := ⟨a.toNat,a.isLt⟩
  let j : Fin (2 ^ 160) := ⟨b.toNat,b.isLt⟩
  have hij : i ≠ j := by
    intro he
    apply hne
    exact Core.Address.toNat_injective _ _ (congrArg Fin.val he)
  have ha : Core.Address.ofNat i.val = a := Core.Address.ext (Nat.mod_eq_of_lt a.isLt)
  have hb : Core.Address.ofNat j.val = b := Core.Address.ext (Nat.mod_eq_of_lt b.isLt)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (s := ({i,j} : Finset (Fin (2 ^ 160)))) (t := Finset.univ)
    (f := fun u : Fin (2 ^ 160) =>
      (s.storageWords (.scoped U.toNat (.map 0 (Core.Address.ofNat u.val)))).val)
    (by intro u _; exact Finset.mem_univ u) (by intros; exact Nat.zero_le _)
  apply le_trans _ hTok.balances_le_supply
  simpa [Finset.sum_pair,hij,ha,hb,ClaimCore.ubal,Tokens.ERC20._balances] using hsum

/-- Successful recovery never decreases underlying cash under A-TOK-1.
Source availability is derived from generated success, not assumed. -/
theorem successful_cash_backing {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hTok : TokenConsistent s (s.readAddrSlot 204))
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = .success nav t) :
    (ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress).val ≤
      (ClaimCore.ubal t (s.readAddrSlot 204) s.thisAddress).val := by
  have hp := finalizeDefaultRecovery_balances href hne hSU h s.thisAddress
  by_cases he : s.thisAddress = source
  · have hself : ClaimCore.ubal t (s.readAddrSlot 204) s.thisAddress =
        ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress := by
      simpa [ClaimCore.xferMap,he,EVM.Uint256.add,EVM.Uint256.sub,
        Core.Uint256.sub_add_cancel_left] using hp
    rw [hself]
  · have hb := success_recovery_source_balance href hne hSU h
    change recovered.val ≤ (ClaimCore.ubal s (s.readAddrSlot 204) source).val at hb
    have hs : (ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress).val +
        (ClaimCore.ubal s (s.readAddrSlot 204) source).val ≤
        (s.storageWords (.contractSlot (s.readAddrSlot 204).toNat Tokens.ERC20._totalSupply.slot)).val := by
      exact tokenConsistent_pair hTok he
    have hlt : (ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress).val + recovered.val <
        Core.Uint256.modulus := lt_of_le_of_lt (le_trans (Nat.add_le_add_left hb _) hs)
          (s.storageWords _).isLt
    have hpost : ClaimCore.ubal t (s.readAddrSlot 204) s.thisAddress =
        ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress + recovered := by
      have hx : EVM.Uint256.add (ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress) recovered =
          ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress + recovered := by
        have ho : ∀ x : Uint256, Core.Uint256.ofNat x.val = x := fun x =>
          Core.Uint256.ext (Nat.mod_eq_of_lt x.isLt)
        apply Core.Uint256.ext
        simp [ho,EVM.Uint256.add,Core.Uint256.add,Nat.add_comm]
      simpa only [ClaimCore.xferMap,if_pos rfl,if_neg he,ite_true,hx] using hp
    rw [hpost,Core.Uint256.add_eq_of_lt hlt]
    exact Nat.le_add_right _ _

/-- Every old-funded cash budget covered before the generated step is still
covered afterwards; normal/instant receipts are separately framed above. -/
theorem successful_funded_backing_preserved {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hTok : TokenConsistent s (s.readAddrSlot 204))
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = .success nav t)
    (fundedBudget : Nat)
    (hbacked : fundedBudget ≤ (ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress).val) :
    fundedBudget ≤ (ClaimCore.ubal t (s.readAddrSlot 204) s.thisAddress).val :=
  le_trans hbacked (successful_cash_backing href hne hSU hTok h)

namespace TokenConsistencyStress
open ParetoCreditVault.Audit.Verity.Source.ClaimCore

def strategy : Address := 3
def cdo : Address := 7
def token : Address := 4
def recoverySource : Address := 5

def before : ContractState :=
  let s := { Verity.defaultState with thisAddress := strategy, sender := cdo }
  let s := s.writeAddrSlot 205 cdo
  let s := s.writeAddrSlot 204 token
  let s := s.writeSlot 231 1
  let s := s.writeMap 101 cdo 1
  let s := s.writeSlot 216 2
  let s := s.writeMap 209 (9 : Address) 1
  let s := s.writeMap 215 (9 : Address) 1
  let s := s.writeMapChain 226 [9, 1] 0 1
  let s := Links.writeScopedAddr s cdo 213 strategy
  let s := Links.writeScopedAddr s cdo 207 token
  let s := s.writeContractSlot cdo.toNat Cdo.IdleCDOEpochVariant.defaulted.slot 1
  let s := Links.writeKey s (.scoped token.toNat (.map 0 strategy)) Tokens.ERC20.MAX_UINT256
  let s := Links.writeKey s (.scoped token.toNat (.map 0 recoverySource)) 1
  Links.writeKey s (.scoped token.toNat (.map2 1 recoverySource strategy)) Tokens.ERC20.MAX_UINT256

def result : ContractResult Uint256 :=
  IdleCreditVault.finalizeDefaultRecovery (Links.paretoCtx cdo strategy token) 1 recoverySource before

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Kernel computation of the full generated path: a successful finalization
can wrap incoming token cash to zero in an inconsistent token state. This does
not claim the token state is reachable from an ERC20 deployment. -/
theorem generated_cash_wrap_in_inconsistent_state :
    (match result with
    | .success nav t => nav == 0 &&
        ubal t token strategy == 0 && t.readMap 209 (9 : Address) == 1
    | .revert _ _ => false) = true := by
  decide +kernel

theorem before_cash_and_receipt :
    before.readMap 209 (9 : Address) = 1 ∧
    ubal before token strategy = Tokens.ERC20.MAX_UINT256 ∧
    before.readAddrSlot 205 = cdo ∧ before.readAddrSlot 204 = token ∧
    before.thisAddress = strategy ∧ before.sender = cdo := by
  decide +kernel

end TokenConsistencyStress

/-- A symbolic finite-sum certificate for two coherent underlying holders.
The domain remains all addresses, not a selected subset. -/
theorem tokenConsistency_of_two_balances {s : ContractState} {token : Address}
    (i j : Fin (2 ^ 160)) (a b : Nat)
    (hb : ∀ u : Fin (2 ^ 160),
      (s.storageWords (.scoped token.toNat
        (.map Tokens.ERC20._balances.slot (Core.Address.ofNat u.val)))).val =
        (if u = i then a else 0) + (if u = j then b else 0))
    (hs : a + b ≤ (s.storageWords (.contractSlot token.toNat Tokens.ERC20._totalSupply.slot)).val) :
    TokenConsistent s token := by
  constructor
  · simp_rw [hb]
    rw [Finset.sum_add_distrib]
    simpa only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] using hs
  · exact (s.storageWords _).isLt

namespace FundedWitness
open ParetoCreditVault.Audit.Verity.Source.ClaimCore
open TokenConsistencyStress

/-- A positive old normal entitlement, two coherent token holders, and a
one-word incoming recovery. Only the inconsistent cash/supply are repaired. -/
def before : ContractState :=
  { Verity.defaultState with
    thisAddress := strategy
    sender := cdo
    storageWords := fun k =>
      if k = .addr 205 then 7
      else if k = .addr 204 then 4
      else if k = .slot 231 then 1
      else if k = .map 101 cdo then 1
      else if k = .slot 216 then 2
      else if k = .map 209 (9 : Address) then 1
      else if k = .map 215 (9 : Address) then 1
      else if k = .mapChain 226 [9,1] 0 then 1
      else if k = .contractSlot 7 Cdo.IdleCDOEpochVariant.defaulted.slot then 1
      else if k = .scoped 7 (.addr 213) then 3
      else if k = .scoped 7 (.addr 207) then 4
      else if k = .scoped 4 (.map 0 strategy) then 1
      else if k = .scoped 4 (.map 0 recoverySource) then 1
      else if k = .scoped 4 (.map2 1 recoverySource strategy) then Tokens.ERC20.MAX_UINT256
      else if k = .contractSlot 4 2 then 2
      else 0 }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem generated_success : ∃ t : ContractState,
    IdleCreditVault.finalizeDefaultRecovery (Links.paretoCtx cdo strategy token)
      1 recoverySource before = .success 0 t := by
  apply resultValue_success
  decide +kernel

/-- The entire token balance sum has exactly two unit holders. -/
theorem token_consistent : TokenConsistent before token := by
  apply tokenConsistency_of_two_balances (3 : Fin (2 ^ 160)) (5 : Fin (2 ^ 160)) 1 1
  · have hinj : Function.Injective (fun u : Fin (2 ^ 160) => Core.Address.ofNat u.val) := by
      intro a b he
      apply Fin.ext
      have hv := congrArg Core.Address.toNat he
      simpa only [Core.Address.toNat_ofNat,show Core.Address.modulus = 2 ^ 160 from rfl,
        Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using hv
    have hword (u : Fin (2 ^ 160)) :
        (before.storageWords (.scoped token.toNat
          (.map Tokens.ERC20._balances.slot (Core.Address.ofNat u.val)))).val =
        (if u = (3 : Fin (2 ^ 160)) then 1 else 0) +
        (if u = (5 : Fin (2 ^ 160)) then 1 else 0) := by
      have hs : Core.Address.ofNat (3 : Fin (2 ^ 160)).val = strategy := by decide +kernel
      have hr : Core.Address.ofNat (5 : Fin (2 ^ 160)).val = recoverySource := by decide +kernel
      have h3 : Core.Address.ofNat u.val = strategy ↔ u = (3 : Fin (2 ^ 160)) := by
        rw [← hs]; exact hinj.eq_iff
      have h5 : Core.Address.ofNat u.val = recoverySource ↔ u = (5 : Fin (2 ^ 160)) := by
        rw [← hr]; exact hinj.eq_iff
      have ht : token.toNat = 4 := by decide +kernel
      simp only [before,ht,Tokens.ERC20._balances,
        StorageKey.scoped.injEq,StorageKey.map.injEq,
        reduceCtorEq,↓reduceIte,and_true,true_and]
      simp only [h3,h5]
      split_ifs <;> simp_all
    exact hword
  · decide +kernel

set_option maxRecDepth 8192 in
/-- All generated-strategy composition hypotheses hold together, including
A-TOK-1, a positive backed entitlement and a genuinely old receipt epoch. -/
theorem composition_nonvacuous : ∃ t : ContractState,
    RefinesPareto (Links.paretoCtx cdo strategy token)
      (before.readAddrSlot 205) before.thisAddress (before.readAddrSlot 204) ∧
    before.thisAddress ≠ before.readAddrSlot 205 ∧
    before.thisAddress.toNat ≠ (before.readAddrSlot 204).toNat ∧
    TokenConsistent before (before.readAddrSlot 204) ∧
    IdleCreditVault.finalizeDefaultRecovery (Links.paretoCtx cdo strategy token)
      1 recoverySource before = .success 0 t ∧
    (1 : Uint256) ≠ before.readSlot 216 ∧
    before.readMap 209 (9 : Address) = 1 ∧
    before.readMapChain 226 [9,1] 0 = 1 ∧
    1 ≤ (ubal before (before.readAddrSlot 204) before.thisAddress).val := by
  obtain ⟨t,ht⟩ := generated_success
  have href : RefinesPareto (Links.paretoCtx cdo strategy token)
      (before.readAddrSlot 205) before.thisAddress (before.readAddrSlot 204) :=
    pareto_refines cdo strategy token
  refine ⟨t,href,?_,?_,token_consistent,ht,?_,?_,?_,?_⟩
  all_goals decide +kernel

end FundedWitness

/-- Kernel non-vacuity for both public CDO compositions, using the merged
one-word public-finalization witness with its actual invariant and wiring. -/
theorem public_composition_nonvacuous : ∃ t : ContractState,
    RefinesPareto publicWitnessCtx publicWitnessState.thisAddress
      (Core.Address.ofNat 2) (Core.Address.ofNat 3) ∧
    StepsCdo.CdoInv (Core.Address.ofNat 2) (Core.Address.ofNat 3) publicWitnessState ∧
    CdoWired (Core.Address.ofNat 2) (Core.Address.ofNat 3)
      (Core.Address.ofNat 5) (Core.Address.ofNat 6) publicWitnessState ∧
    Cdo.IdleCDOEpochVariant.finalizeDefault publicWitnessCtx 1
      (Core.Address.ofNat 1) publicWitnessState = .success () t :=
  finalizeDefault_nonvacuous

end ParetoCreditVault.Audit.Verity.Source.Recovery1Full
