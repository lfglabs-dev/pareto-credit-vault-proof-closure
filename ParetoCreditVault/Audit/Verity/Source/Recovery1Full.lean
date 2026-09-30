import ParetoCreditVault.Audit.Verity.Source.Steps.Claims
import ParetoCreditVault.Audit.Spec.Predicates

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
      ((recoverySnapshot s).readMap 101 (s.readAddrSlot 205))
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
    ((recoverySnapshot s).readMap 101 (s.readAddrSlot 205) +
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
      · peel activeBalance j3 hbal
        obtain ⟨rfl,rfl⟩ := getMapping_inv hbal
        peel activeInterest j3 hinterest
        have wi := recoveryInitialized_wiring hinit
        have hr : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
          simpa only [wi.1,wi.2.2 205,wi.2.2 204] using href
        have hneJ : j.thisAddress ≠ j.readAddrSlot 205 := by
          simpa only [wi.1,wi.2.2 205] using hne
        have heI := _defaultActiveInterestBasis_refined_success (s := withCallsRd j cs rs) hr hneJ hinterest
        obtain ⟨rfl,cI,rI,rfl⟩ := heI
        peel activeBasis j3 hactive
        claims_prim hactive
        peel bbBasis j3 hbb
        have heBB := _defaultBBBasis_refined_success
          (s := withCallsRd (withCallsRd j cs rs) cI rI) hr hneJ hbb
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
          simp only [pendingClaimBasis_journal,activeInterestBasis_journal,
            claimJournal_readMap,withCallsRd_readSlot] at hzero
          have he := funext hinit.1
          simp only [IdleCreditVault._balances,IdleCreditVault.idleCDO,wi.2.2 205] at hzero
          simpa [activeInterestBasis,pendingClaimBasis,cdoWord,recoverySnapshot,
            ContractState.readMap,ContractState.storageMap,ContractState.readSlot,
            ContractState.storage,ContractState.readMapUint,ContractState.storageMapUint,he] using hzero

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
      · peel activeBalance j3 hbal
        obtain ⟨rfl,rfl⟩ := getMapping_inv hbal
        peel activeInterest j3 hinterest
        have wi := recoveryInitialized_wiring hinit
        have hr : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
          simpa only [wi.1,wi.2.2 205,wi.2.2 204] using href
        have hneJ : j.thisAddress ≠ j.readAddrSlot 205 := by
          simpa only [wi.1,wi.2.2 205] using hne
        have heI := _defaultActiveInterestBasis_refined_success (s := withCallsRd j cs rs) hr hneJ hinterest
        obtain ⟨rfl,cI,rI,rfl⟩ := heI
        peel activeBasis j3 hactive
        claims_prim hactive
        peel bbBasis j3 hbb
        have heBB := _defaultBBBasis_refined_success
          (s := withCallsRd (withCallsRd j cs rs) cI rI) hr hneJ hbb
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
    let T := ((recoverySnapshot s).readMap 101 (s.readAddrSlot 205) +
      activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) +
      pendingClaimBasis (recoverySnapshot s)
    T.val > 0 ∧ (t.readSlot 223).val =
      (finalRecoveryReserve (recoverySnapshot s) recovered).val *
      1000000000000000000 / T.val := by
  dsimp only
  have hn := success_total_basis_nonzero href hne hSU h
  have hv : (((recoverySnapshot s).readMap 101 (s.readAddrSlot 205) +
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
    let T := ((recoverySnapshot s).readMap 101 (s.readAddrSlot 205) +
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
  have hn : (((recoverySnapshot s).readMap 101 (s.readAddrSlot 205) +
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
    let T := ((recoverySnapshot s).readMap 101 (s.readAddrSlot 205) +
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
      ((recoverySnapshot s).readMap 101 (s.readAddrSlot 205) +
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
      t.readMap 228 user = s.readMap 228 user ∧
      ∀ offset : Nat, t.readMapChain 219 [user.toNat] offset =
        s.readMapChain 219 [user.toNat] offset := by
  intro user
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact finalizeDefaultRecovery_frame href hne hSU h _ (Or.inr rfl)
      (by simp [RecoveryFinalKey])
  · exact finalizeDefaultRecovery_frame href hne hSU h _ (Or.inr rfl)
      (by simp [RecoveryFinalKey])
  · exact finalizeDefaultRecovery_frame href hne hSU h _ (Or.inr rfl)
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
    (((recoverySnapshot s).readMap 101 (s.readAddrSlot 205) +
      activeInterestBasis (recoverySnapshot s) (s.readAddrSlot 205)) +
      pendingClaimBasis (recoverySnapshot s)).val =
      ((recoverySnapshot s).readMap 101 (s.readAddrSlot 205)).val +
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
      · peel activeBalance j3 hbal
        obtain ⟨rfl,rfl⟩ := getMapping_inv hbal
        peel activeInterest j3 hinterest
        have wi := recoveryInitialized_wiring hinit
        have hr : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
          simpa only [wi.1,wi.2.2 205,wi.2.2 204] using href
        have hneJ : j.thisAddress ≠ j.readAddrSlot 205 := by
          simpa only [wi.1,wi.2.2 205] using hne
        have heI := _defaultActiveInterestBasis_refined_success (s := withCallsRd j cs rs) hr hneJ hinterest
        obtain ⟨rfl,cI,rI,rfl⟩ := heI
        peel activeBasis j3 hactive
        obtain ⟨haddActive,rfl⟩ := addU_success.mp hactive
        have haNat := (safeAddU_some haddActive).1
        obtain rfl := checkedAdd_value haddActive
        peel bbBasis j3 hbb
        have heBB := _defaultBBBasis_refined_success
          (s := withCallsRd (withCallsRd j cs rs) cI rI) hr hneJ hbb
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
          simp only [pendingClaimBasis_journal,activeInterestBasis_journal,
            claimJournal_readMap,withCallsRd_readSlot,IdleCreditVault._balances,
            IdleCreditVault.idleCDO,wi.2.2 205] at htNat
          simpa [activeInterestBasis,pendingClaimBasis,cdoWord,recoverySnapshot,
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
      · peel activeBalance j3 hbal
        obtain ⟨rfl,rfl⟩ := getMapping_inv hbal
        peel activeInterest j3 hinterest
        have wi := recoveryInitialized_wiring hinit
        have hr : RefinesPareto ctx (j.readAddrSlot 205) j.thisAddress (j.readAddrSlot 204) := by
          simpa only [wi.1,wi.2.2 205,wi.2.2 204] using href
        have hneJ : j.thisAddress ≠ j.readAddrSlot 205 := by
          simpa only [wi.1,wi.2.2 205] using hne
        have heI := _defaultActiveInterestBasis_refined_success (s := withCallsRd j cs rs) hr hneJ hinterest
        obtain ⟨rfl,cI,rI,rfl⟩ := heI
        peel activeBasis j3 hactive
        claims_prim hactive
        peel bbBasis j3 hbb
        have heBB := _defaultBBBasis_refined_success
          (s := withCallsRd (withCallsRd j cs rs) cI rI) hr hneJ hbb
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

/-- The recovery basis reads aggregate pending buckets, not old-funded user
receipt words. Updating a funded normal receipt cannot add it to T or R0. -/
theorem old_funded_receipt_excluded (s : ContractState) (C user : Address)
    (amount recovered : Uint256) :
    pendingClaimBasis (s.writeMap 227 user amount) = pendingClaimBasis s ∧
    finalRecoveryPrice (s.writeMap 227 user amount) C recovered = finalRecoveryPrice s C recovered ∧
    finalRecoveryReserve (s.writeMap 227 user amount) recovered = finalRecoveryReserve s recovered := by
  simp [pendingClaimBasis,finalRecoveryPrice,finalRecoveryReserve,prefundedInstantReserve,
    activeInterestBasis,cdoWord,ContractState.writeMap,ContractState.readSlot,
    ContractState.storage,ContractState.readMap,ContractState.storageMap,
    ContractState.readMapUint,ContractState.storageMapUint]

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
      let q := (defaultAccountingSeed m strat bbNAV).writeSlot 1211023 1
      t.readSlot Cdo.IdleCDOEpochVariant.lastNAVAA.slot = uaNewNavAA q strat tok ∧
      t.readSlot Cdo.IdleCDOEpochVariant.lastNAVBB.slot = uaNewNavBB q strat tok ∧
      t.readSlot Cdo.IdleCDOEpochVariant.priceAA.slot =
        (if uaShutdown q strat tok && uaNav q strat tok == 0 then 0 else (uaAA q strat tok).1) ∧
      t.readSlot Cdo.IdleCDOEpochVariant.priceBB.slot = (uaBB q strat tok).1 := by
  obtain ⟨a,d,z,bbNAV,ha,hd,hr,hacc⟩ := finalizeDefault_accounting href hI hw h
  exact ⟨a,d,z,bbNAV,ha,hd,(recoveryFinalPost_accounting hr).1,hacc⟩

/-- The pin has distinct uint-keyed and mapping-struct channels. A nonzero
mapChain-229 word is not the instant bucket read by the generated helper. -/
theorem instant_channel_separation :
    let s := (Verity.defaultState.writeSlot 212 1).writeMapChain 229 [0] 0 2
    s.readMapChain 229 [0] 0 = 2 ∧ s.readMapUint 229 0 = 0 ∧
      IdleCreditVault.defaultPendingClaimBasis s = .success 0 s := by
  refine ⟨rfl,rfl,?_⟩
  rfl

namespace BackingOverflowWitness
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
  let s := s.writeMap 227 (9 : Address) 1
  let s := s.writeContractSlot cdo.toNat Cdo.IdleCDOEpochVariant.defaulted.slot 1
  let s := Links.writeKey s (.scoped token.toNat (.map 0 strategy)) Tokens.ERC20.MAX_UINT256
  let s := Links.writeKey s (.scoped token.toNat (.map 0 recoverySource)) 1
  Links.writeKey s (.scoped token.toNat (.map2 1 recoverySource strategy)) Tokens.ERC20.MAX_UINT256

def result : ContractResult Uint256 :=
  IdleCreditVault.finalizeDefaultRecovery (Links.paretoCtx cdo strategy token) 1 recoverySource before

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Kernel computation of the full generated path: a successful finalization
can wrap incoming token cash to zero in an arbitrary token state. This does
not claim the token state is reachable from an ERC20 deployment. -/
theorem generated_backing_overflow :
    (match result with
    | .success nav t => nav == 0 &&
        ubal t token strategy == 0 && t.readMap 227 (9 : Address) == 1
    | .revert _ _ => false) = true := by
  decide +kernel

theorem before_cash_and_receipt :
    before.readMap 227 (9 : Address) = 1 ∧
    ubal before token strategy = Tokens.ERC20.MAX_UINT256 ∧
    before.readAddrSlot 205 = cdo ∧ before.readAddrSlot 204 = token ∧
    before.thisAddress = strategy ∧ before.sender = cdo := by
  decide +kernel

end BackingOverflowWitness

end ParetoCreditVault.Audit.Verity.Source.Recovery1Full
