import ParetoCreditVault.Audit.Verity.Source.Recovery1Full

/-!
INV-1 track I-c, iteration 3, part (2a): strategy-level recovery cash.
The generated recovery pull respects the source allowance on the strategy
(replay of the merged `Recovery1Full.success_recovery_source_balance`,
reading the allowance conjunct of `ClaimCore.safeTransferFrom_spec`).
-/

namespace ParetoCreditVault.Audit.Verity.Source.Recovery1Full

open ParetoCreditVault.Audit.Common.Exec
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps

set_option hygiene false in
macro "review_allow_shares" : tactic => `(tactic| first
  | (have ht0 := ClaimCore.safeTransferFrom_spec (h := by assumption)
     have hunder := wb.2.2 204
     simp only [readAddrSlot_writeSlot,withCallsRd_readAddrSlot] at hunder
     have hthis := wb.1
     change _ = j.thisAddress at hthis
     have ht := ht0 (by simpa only [IdleCreditVault.underlyingToken,hunder,hthis,wi.1,wi.2.2 204] using hSU)
     have hb := ht.2.2.2.1
     simpa [IdleCreditVault.underlyingToken,ClaimCore.ubal,ClaimCore.uallow,ha,hs,hw,wi.1,wi.2.2 204,hinit.1,finalRecoveryWords,recoveryInitializedWords,
       ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeSlot,
       ContractState.withStorageWords,withCallsRd] using hb)
)

set_option hygiene false in
macro "review_allow_plain" : tactic => `(tactic| first
  | (have ht0 := ClaimCore.safeTransferFrom_spec (h := by assumption)
     have hSUj : j.thisAddress.toNat ≠ (j.readAddrSlot 204).toNat := by
       simpa only [wi.1,wi.2.2 204] using hSU
     have ht := ht0 (by simpa only [IdleCreditVault.underlyingToken,readAddrSlot_writeSlot,
       withCallsRd_readAddrSlot,recoveryWriteSlot_this,withCallsRd_thisAddress] using hSUj)
     have hb := ht.2.2.2.1
     simpa [IdleCreditVault.underlyingToken,ClaimCore.ubal,ClaimCore.uallow,wi.1,wi.2.2 204,hinit.1,finalRecoveryWords,recoveryInitializedWords,
       ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeSlot,
       ContractState.withStorageWords,withCallsRd] using hb)
)

set_option maxHeartbeats 4000000 in
theorem success_recovery_source_allowance {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    ClaimCore.uallow s (s.readAddrSlot 204) source s.thisAddress ≠ Tokens.ERC20.MAX_UINT256 →
      recovered ≤ ClaimCore.uallow s (s.readAddrSlot 204) source s.thisAddress := by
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
                         intro _
                         change (0 : Nat) ≤ _
                         exact Nat.zero_le _)
          case inl.inr.inr.inl =>
            have ht0 := ClaimCore.safeTransferFrom_spec (h := by assumption)
            have hSUj : j.thisAddress.toNat ≠ (j.readAddrSlot 204).toNat := by
              simpa only [wi.1,wi.2.2 204] using hSU
            have ht := ht0 (by simpa only [IdleCreditVault.underlyingToken,readAddrSlot_writeSlot,
              withCallsRd_readAddrSlot,recoveryWriteSlot_this,withCallsRd_thisAddress] using hSUj)
            have hb := ht.2.2.2.1
            simp [IdleCreditVault.underlyingToken,ClaimCore.ubal,ClaimCore.uallow,wi.1,wi.2.2 204,hinit.1,finalRecoveryWords,recoveryInitializedWords,
              ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeSlot,
              ContractState.withStorageWords,withCallsRd] at hb ⊢
            exact hb
          all_goals first
            | (have hb := strategyBurn_success (h := by assumption)
               have wb := strategyBurn_wiring (h := by assumption)
               obtain ⟨_,_,ha,hs,hw⟩ := hb
               review_allow_shares)
            | (have hb := strategyMint_success (h := by assumption)
               have wb := strategyMint_wiring (h := by assumption)
               obtain ⟨_,ha,hs,hw⟩ := hb
               review_allow_shares)
            | review_allow_plain


/-- Strategy-world ReserveBound across generated `finalizeDefaultRecovery`.
Premises: pre-state reserve plus the collected-prefunded cash is backed
(exactly `CollectedInstantReserveBacking` in strategy-world form, plus the
`212 = 0` arm which is the plain reserve bound), A-TOK-1 for the underlying,
and zero strategy self-allowance (`StrategySelfAllowanceZero`). The new
reserve `recovered + prefunded + 222` is then covered by the new cash. -/
theorem successful_reserve_bound {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hTok : TokenConsistent s (s.readAddrSlot 204))
    (hself : ClaimCore.uallow s (s.readAddrSlot 204) s.thisAddress s.thisAddress = 0)
    (hres : (s.readSlot 222).val ≤ (ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress).val)
    (hcol : s.readSlot 212 ≠ 0 →
      (s.readSlot 222).val + ((s.readMapUint 229 (s.readSlot 216)).val - (s.readSlot 212).val) ≤
        (ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress).val)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = .success nav t) :
    (t.readSlot 222).val ≤ (ClaimCore.ubal t (s.readAddrSlot 204) s.thisAddress).val := by
  have hc := finalizeDefaultRecovery_channels href hne hSU h
  have h222 : t.readSlot 222 = finalRecoveryReserve (recoverySnapshot s) recovered := hc.2.1
  have hsum := successful_reserve_sum href hne hSU h
  have hsnap (n : Nat) (hn : n ≠ 231 ∧ n ≠ 214 ∧ n ≠ 211 ∧ n ≠ 218) :
      (recoverySnapshot s).readSlot n = s.readSlot n := by
    simp [recoverySnapshot,recoveryInitializedWords,ContractState.readSlot,ContractState.storage,hn]
    all_goals (split_ifs <;> simp_all)
  have hsnapU (k : Uint256) : (recoverySnapshot s).readMapUint 229 k = s.readMapUint 229 k := by
    simp [recoverySnapshot,recoveryInitializedWords,ContractState.readMapUint,
      ContractState.storageMapUint]
    all_goals (split_ifs <;> simp_all)
  have hpre : (prefundedInstantReserve (recoverySnapshot s)).val + (s.readSlot 222).val ≤
      (ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress).val := by
    unfold prefundedInstantReserve
    rw [hsnap 212 (by omega), hsnap 216 (by omega), hsnapU]
    by_cases hz : s.readSlot 212 = 0
    · simp only [hz, if_true]; simpa using hres
    · simp only [hz, if_false]
      split_ifs with hg
      · have hlt : (s.readSlot 212).val < (s.readMapUint 229 (s.readSlot 216)).val := hg
        have hsv := Core.Uint256.sub_eq_of_le (le_of_lt hlt)
        have := hcol hz
        omega
      · simpa using hres
  rw [h222, hsum, hsnap 222 (by omega)]
  by_cases hr : recovered = 0
  · subst hr
    have hb := successful_cash_backing href hne hSU hTok h
    simp only [Core.Uint256.val_zero, Nat.zero_add]
    exact le_trans hpre hb
  · have hsrc : s.thisAddress ≠ source := by
      intro he
      have ha := success_recovery_source_allowance href hne hSU h
      rw [← he, hself] at ha
      have h0 := ha (by decide)
      exact hr (Core.Uint256.ext (Nat.le_zero.mp h0))
    have hp := finalizeDefaultRecovery_balances href hne hSU h s.thisAddress
    have hb := success_recovery_source_balance href hne hSU h
    change recovered.val ≤ (ClaimCore.ubal s (s.readAddrSlot 204) source).val at hb
    have hs2 := tokenConsistent_pair hTok hsrc
    have hlt : (ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress).val + recovered.val <
        Core.Uint256.modulus := lt_of_le_of_lt (le_trans (Nat.add_le_add_left hb _) hs2)
          (s.storageWords _).isLt
    have hpost : ClaimCore.ubal t (s.readAddrSlot 204) s.thisAddress =
        ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress + recovered := by
      have hx : EVM.Uint256.add (ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress) recovered =
          ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress + recovered := by
        have ho : ∀ x : Uint256, Core.Uint256.ofNat x.val = x := fun x =>
          Core.Uint256.ext (Nat.mod_eq_of_lt x.isLt)
        apply Core.Uint256.ext
        simp [ho,EVM.Uint256.add,Core.Uint256.add,Nat.add_comm]
      simpa only [ClaimCore.xferMap,if_pos rfl,if_neg hsrc,ite_true,hx] using hp
    rw [hpost, Core.Uint256.add_eq_of_lt hlt]
    omega


/-- Task 3 (strategy finalization entry): the generated recovery never
creates a strategy self-allowance. The only written allowance row is
`(source, strategy)`; when `source = strategy` it is `0 - recovered` only for
`recovered ≠ 0`, which the zero allowance already forbids. -/
theorem successful_self_allowance_zero {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hself : ClaimCore.uallow s (s.readAddrSlot 204) s.thisAddress s.thisAddress = 0)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = .success nav t) :
    ClaimCore.uallow t (s.readAddrSlot 204) s.thisAddress s.thisAddress = 0 := by
  rw [recoveryFinalPost_allowances (finalizeDefaultRecovery_success href hne hSU h)]
  split_ifs with hc
  · obtain ⟨hr, hs, -, -⟩ := hc
    have ha := success_recovery_source_allowance href hne hSU h
    rw [← hs, hself] at ha
    exact absurd (Core.Uint256.ext (Nat.le_zero.mp (ha (by decide)))) hr
  · exact hself


/-- Proposed guarded clause (task 1, strategy world): after any successful
generated finalization the finalized word is 1, so
`225 = 0 → CollectedInstantReserveBacking` is vacuous afterwards, and the
reserve (which now contains the prefunded cash) is backed by
`successful_reserve_bound`. -/
theorem successful_finalized_word {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = .success nav t) :
    t.readSlot 225 = 1 :=
  (successful_shared_multiplier href hne hSU h).1

namespace FundedWitness
open TokenConsistencyStress

set_option maxRecDepth 8192 in
/-- Joint kernel non-vacuity of `successful_reserve_bound` and
`successful_self_allowance_zero`: every hypothesis is discharged on the
merged funded witness, with a nonzero recovery from a third-party source. -/
theorem reserve_bound_nonvacuous : ∃ t : ContractState,
    RefinesPareto (Links.paretoCtx cdo strategy token)
      (before.readAddrSlot 205) before.thisAddress (before.readAddrSlot 204) ∧
    before.thisAddress ≠ before.readAddrSlot 205 ∧
    before.thisAddress.toNat ≠ (before.readAddrSlot 204).toNat ∧
    TokenConsistent before (before.readAddrSlot 204) ∧
    ClaimCore.uallow before (before.readAddrSlot 204) before.thisAddress before.thisAddress = 0 ∧
    (before.readSlot 222).val ≤ (ClaimCore.ubal before (before.readAddrSlot 204) before.thisAddress).val ∧
    (before.readSlot 212 ≠ 0 →
      (before.readSlot 222).val + ((before.readMapUint 229 (before.readSlot 216)).val -
        (before.readSlot 212).val) ≤
        (ClaimCore.ubal before (before.readAddrSlot 204) before.thisAddress).val) ∧
    (1 : Uint256) ≠ 0 ∧
    IdleCreditVault.finalizeDefaultRecovery (Links.paretoCtx cdo strategy token)
      1 recoverySource before = .success 0 t ∧
    (t.readSlot 222).val ≤ (ClaimCore.ubal t (before.readAddrSlot 204) before.thisAddress).val ∧
    ClaimCore.uallow t (before.readAddrSlot 204) before.thisAddress before.thisAddress = 0 ∧
    t.readSlot 225 = 1 := by
  obtain ⟨t,ht⟩ := generated_success
  have href : RefinesPareto (Links.paretoCtx cdo strategy token)
      (before.readAddrSlot 205) before.thisAddress (before.readAddrSlot 204) :=
    pareto_refines cdo strategy token
  have hne : before.thisAddress ≠ before.readAddrSlot 205 := by decide +kernel
  have hSU : before.thisAddress.toNat ≠ (before.readAddrSlot 204).toNat := by decide +kernel
  have hself : ClaimCore.uallow before (before.readAddrSlot 204) before.thisAddress before.thisAddress = 0 := by
    decide +kernel
  have hres : (before.readSlot 222).val ≤
      (ClaimCore.ubal before (before.readAddrSlot 204) before.thisAddress).val := by decide +kernel
  have hcol : before.readSlot 212 ≠ 0 →
      (before.readSlot 222).val + ((before.readMapUint 229 (before.readSlot 216)).val -
        (before.readSlot 212).val) ≤
        (ClaimCore.ubal before (before.readAddrSlot 204) before.thisAddress).val := by
    intro hz; exact absurd (by decide +kernel : before.readSlot 212 = 0) hz
  exact ⟨t,href,hne,hSU,token_consistent,hself,hres,hcol,by decide,ht,
    successful_reserve_bound href hne hSU token_consistent hself hres hcol ht,
    successful_self_allowance_zero href hne hSU hself ht,
    successful_finalized_word href hne hSU ht⟩

end FundedWitness

end ParetoCreditVault.Audit.Verity.Source.Recovery1Full
