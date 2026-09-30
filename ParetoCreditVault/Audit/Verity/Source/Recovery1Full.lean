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

end ParetoCreditVault.Audit.Verity.Source.Recovery1Full
