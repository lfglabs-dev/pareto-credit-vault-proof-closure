import ParetoCreditVault.Audit.Verity.Source.InvInterface
import ParetoCreditVault.Audit.Verity.Source.Recovery1Full

/-! RECOVERY-1 track. Boundary projections are distinguished from generated
transition proofs. The frozen PendingLedger is guarded by nondefault and
does not assert the APR0-interest-inclusive ledger at a default boundary. -/
namespace ParetoCreditVault.Audit.Verity.Source.G3Recovery
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant InvInterface Strategy Steps
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

def strategyView (s : ContractState) : ContractState :=
  s.enterHop s.thisAddress (strategyOf s)

/-- Full address domain; each term is the generated epoch-claim calculator,
including any applicable APR0 principal and historical rate interest. -/
def normalClaimSum (s : ContractState) : Nat :=
  ∑ u : Fin (2 ^ 160),
    (epochClaimBasis (strategyView s) (Core.Address.ofNat u.val)
      ((strategyView s).readSlot 216)).val

/-- A-RECOVERY-DEFAULT-LEDGER: a default-boundary ledger, not derivable by
applying the nondefault guard of frozen InvFacts.pending_ledger. Establishment
through the complete default-catching stop is a separate remaining obligation. -/
def DefaultReceiptLedger (s : ContractState) : Prop :=
  (s.storageWords (.contractSlot (strategyOf s).toNat 211)).val = normalClaimSum s

/-- This is a boundary consequence, not a preservation theorem. -/
theorem open_nondefault_ledger {s : ContractState} (hi : InvFacts s)
    (hopen : s.readSlot Cdo.IdleCDOEpochVariant.epochEndDate.slot ≠ 0)
    (hdefault : s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot = 0) :
    (s.storageWords (.contractSlot (strategyOf s).toNat 211)).val =
      normalEpochBucket s (s.storageWords (.contractSlot (strategyOf s).toNat 216)) +
        openAPR0Sum s :=
  hi.pending_ledger hopen hdefault

/-- Reduction of `DefaultReceiptLedger` (`A-RECOVERY-DEFAULT-LEDGER`) to the
unguarded `PendingLedger` identity and zero current-epoch APR0 rate. When
`prepareStopEpochWithApr0` adds zero APR0 interest before a default-catching
stop (and `Apr0RateFresh` held before stop), the per-user no-wrap condition
follows automatically from the `Uint256` bound on `pendingWithdraws` (slot 211). -/
theorem defaultReceiptLedger_of_pending_and_zero_rate {s : ContractState}
    (hpending : (s.storageWords (.contractSlot (strategyOf s).toNat 211)).val =
      normalEpochBucket s (s.storageWords (.contractSlot (strategyOf s).toNat 216)) +
        openAPR0Sum s)
    (hrate : (strategyView s).readMapUint 220 ((strategyView s).readSlot 216) = 0) :
    DefaultReceiptLedger s := by
  unfold DefaultReceiptLedger normalClaimSum
  rw [hpending]
  dsimp only [normalEpochBucket, openAPR0Sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  let addr := Core.Address.ofNat u.val
  let e := (strategyView s).readSlot 216
  have h1 : (normalReceipt s addr e).val ≤ normalEpochBucket s e :=
    Finset.single_le_sum
      (fun (i : Fin (2 ^ 160)) _ => Nat.zero_le (normalReceipt s (Core.Address.ofNat i.val) e).val)
      (Finset.mem_univ u)
  have h2 : openAPR0Principal s addr ≤ openAPR0Sum s :=
    Finset.single_le_sum
      (fun (i : Fin (2 ^ 160)) _ => Nat.zero_le (openAPR0Principal s (Core.Address.ofNat i.val)))
      (Finset.mem_univ u)
  have h211 : (s.storageWords (.contractSlot (strategyOf s).toNat 211)).val < Core.Uint256.modulus :=
    (s.storageWords (.contractSlot (strategyOf s).toNat 211)).isLt
  have hreq : epochReq (strategyView s) addr e = normalReceipt s addr e :=
    ContractState.enterHop_storageWords_plainNonSlot _ _ _ _ rfl
  have hapr : (if apr0InEpoch (strategyView s) addr e then apr0Principal (strategyView s) addr else 0).val =
      openAPR0Principal s addr := by
    have h219_0 : (strategyView s).storageWords (.mapChain 219 [addr.toNat] 0) =
        s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [addr.toNat] 0)) :=
      ContractState.enterHop_storageWords_plainNonSlot _ _ _ _ rfl
    have h219_1 : (strategyView s).storageWords (.mapChain 219 [addr.toNat] 1) =
        s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [addr.toNat] 1)) :=
      ContractState.enterHop_storageWords_plainNonSlot _ _ _ _ rfl
    unfold apr0InEpoch apr0Principal apr0Epoch apr0Word openAPR0Principal
    change (if (strategyView s).storageWords (.mapChain 219 [addr.toNat] 0) ≠ 0 ∧
        (strategyView s).storageWords (.mapChain 219 [addr.toNat] 1) = e then
        (strategyView s).storageWords (.mapChain 219 [addr.toNat] 0) else 0).val =
      if s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [addr.toNat] 1)) = e
      then (s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [addr.toNat] 0))).val else 0
    rw [h219_0, h219_1]
    by_cases h0 : s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [addr.toNat] 0)) = 0 <;>
      by_cases he : s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [addr.toNat] 1)) = e <;>
      simp [h0, he]
  have hint : epochApr0Interest (strategyView s) addr e = 0 := by
    change (strategyView s).readMapUint 220 e = 0 at hrate
    unfold epochApr0Interest
    simp [hrate]
  have hlt : (normalReceipt s addr e).val +
      (if apr0InEpoch (strategyView s) addr e then apr0Principal (strategyView s) addr else 0).val <
      Core.Uint256.modulus := by
    rw [hapr]
    change (normalReceipt s addr e).val + openAPR0Principal s addr < Core.Uint256.modulus
    have hp : (s.storageWords (.contractSlot (strategyOf s).toNat 211)).val =
        normalEpochBucket s e + openAPR0Sum s := hpending
    omega
  change (normalReceipt s addr e).val + openAPR0Principal s addr =
    (epochClaimBasis (strategyView s) addr e).val
  unfold epochClaimBasis
  rw [hint, hreq, Core.Uint256.add_zero, Core.Uint256.add_eq_of_lt hlt, hapr]

/-- Instant receipt equality is valid in both phases on the frozen interface. -/
theorem instant_ledger {s : ContractState} (hi : InvFacts s) (e : Uint256) :
    (s.storageWords (.scoped (strategyOf s).toNat (.mapUint 229 e))).val =
      ∑ u : Fin (2 ^ 160), (instantReceipt s (Core.Address.ofNat u.val) e).val :=
  hi.instant_bucket e



theorem strategy_wiring {s : ContractState} (hi : InvFacts s) :
    (strategyView s).readAddrSlot 205 = s.thisAddress ∧
    (strategyView s).readAddrSlot 204 = tokenOf s ∧
    (strategyView s).thisAddress ≠ (strategyView s).readAddrSlot 205 ∧
    (strategyView s).thisAddress.toNat ≠ ((strategyView s).readAddrSlot 204).toNat := by
  have hc : (strategyView s).readAddrSlot 205 = s.thisAddress := hi.deployment.cdo.strat_cdo
  have ht : (strategyView s).readAddrSlot 204 = tokenOf s := hi.deployment.cdo.strat_tok
  refine ⟨hc,ht,?_,?_⟩
  · rw [hc]; exact hi.deployment.cdo.ne_strat.symm
  · rw [ht]; exact natne hi.deployment.cdo.strat_ne_tok

theorem snapshot_eq {s : ContractState} (hi : InvFacts s) :
    recoverySnapshot (strategyView s) = strategyView s := by
  have hn : (strategyView s).readSlot 231 ≠ 0 := hi.recovery_initialized
  unfold recoverySnapshot
  have hw : recoveryInitializedWords (strategyView s) = (strategyView s).storageWords := by
    funext k; simp [recoveryInitializedWords,hn]
  rw [hw]

/-- Natural addition is justified by the generated reader's checked add. -/
theorem pending_reader_nat {s t : ContractState} {v : Uint256}
    (h : IdleCreditVault.defaultPendingClaimBasis s = .success v t) :
    v.val = (s.readSlot 211).val +
      (if s.readSlot 212 ≠ 0 then (s.readMapUint 229 (s.readSlot 216)).val else 0) := by
  simp only [IdleCreditVault.defaultPendingClaimBasis,bind_assoc_c,pure_bind_c] at h
  claims_run
  all_goals simp_all [IdleCreditVault.pendingWithdraws,IdleCreditVault.pendingInstantWithdraws,
    IdleCreditVault.instantWithdrawClaimsByEpoch,IdleCreditVault.epochNumber]
  all_goals first
  | rfl
  | exact (safeAddU_some (by assumption)).1

theorem successful_pending_nat {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = ContractResult.success nav t) :
    (pendingClaimBasis (recoverySnapshot s)).val =
      ((recoverySnapshot s).readSlot 211).val +
      (if (recoverySnapshot s).readSlot 212 ≠ 0 then
        ((recoverySnapshot s).readMapUint 229 ((recoverySnapshot s).readSlot 216)).val else 0) := by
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
        have hpNat := pending_reader_nat hpending
        obtain ⟨rfl,rfl⟩ := defaultPendingClaimBasis_success hpending
        have wi := recoveryInitialized_wiring hinit
        have he := funext hinit.1
        simp only [pendingClaimBasis_journal,withCallsRd_readSlot,withCallsRd,ContractState.readMapUint,ContractState.storageMapUint] at hpNat
        simpa [pendingClaimBasis,recoverySnapshot,ContractState.readSlot,
          ContractState.storage,ContractState.readMapUint,ContractState.storageMapUint,he] using hpNat

/-- RECOVERY-1-RECEIPTS under A-INV-FACTS, A-REFINES-PARETO and
A-RECOVERY-DEFAULT-LEDGER. The normal ledger is explicit; no boundary
projection is represented as establishment through default. -/
theorem finalization_receipt_basis {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hi : InvFacts s) (hl : DefaultReceiptLedger s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    (pendingClaimBasis (strategyView s)).val = normalClaimSum s +
      (if (strategyView s).readSlot 212 ≠ 0 then
        instantEpochBucket s ((strategyView s).readSlot 216) else 0) := by
  obtain ⟨hc,ht,hne,hSU⟩ := strategy_wiring hi
  have hr : RefinesPareto ctx ((strategyView s).readAddrSlot 205)
      (strategyView s).thisAddress ((strategyView s).readAddrSlot 204) := by
    rw [hc,ht]; exact href
  have hp := successful_pending_nat hr hne hSU h
  rw [snapshot_eq hi] at hp
  rw [hp]
  rw [show ((strategyView s).readSlot 211).val = normalClaimSum s from hl]
  split_ifs
  · exact congrArg (normalClaimSum s + ·) (hi.instant_bucket _)
  · rfl



theorem strategyView_cdoContractValueAt_eq_apr0Tvl {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hi : InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    cdoContractValueAt (strategyView s) s.thisAddress =
      apr0Tvl (strategyView s) s.thisAddress (strategyOf s) (tokenOf s) := by
  obtain ⟨hc, ht, hne, hSU⟩ := strategy_wiring hi
  have hr : RefinesPareto ctx ((strategyView s).readAddrSlot 205)
      (strategyView s).thisAddress ((strategyView s).readAddrSlot 204) := by
    rw [hc, ht]; exact href
  have hct : (strategyView s).readAddrSlot 205 ≠ (strategyView s).readAddrSlot 204 := by
    rw [hc, ht]; exact hi.deployment.cdo.ne_tok
  have hST : ((strategyView s).enterHop (strategyView s).thisAddress
      ((strategyView s).readAddrSlot 205)).readAddrSlot Cdo.IdleCDOEpochVariant.strategyToken.slot =
      (strategyView s).thisAddress := by
    rw [hc]
    change ((s.enterHop s.thisAddress (strategyOf s)).enterHop (strategyOf s) s.thisAddress).readAddrSlot
      Cdo.IdleCDOEpochVariant.strategyToken.slot = strategyOf s
    rw [stopHop_back_readAddrSlot]
    exact hi.deployment.cdo.stratTok_eq
  have hTok : ((strategyView s).enterHop (strategyView s).thisAddress
      ((strategyView s).readAddrSlot 205)).readAddrSlot Cdo.IdleCDOEpochVariant.token.slot =
      (strategyView s).readAddrSlot 204 := by
    rw [hc, ht]
    change ((s.enterHop s.thisAddress (strategyOf s)).enterHop (strategyOf s) s.thisAddress).readAddrSlot
      Cdo.IdleCDOEpochVariant.token.slot = tokenOf s
    rw [stopHop_back_readAddrSlot]
  have heq := cdoContractValueAt_eq_apr0Tvl_of_finalize hr hne hSU hct hST hTok h
  rw [snapshot_eq hi, hc, ht] at heq
  exact heq

/-- The unchanged independent predicates use the actual recorded post-price
and actual pre/post flags, not preview outputs or free reserve/basis variables. -/
theorem finalization_spec {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hi : InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    let v := strategyView s
    let T := (apr0Tvl v s.thisAddress (strategyOf s) (tokenOf s) + activeInterestBasis v s.thisAddress) +
      pendingClaimBasis v
    let R := finalRecoveryReserve v recovered
    ParetoCreditVault.Audit.Spec.OneTimeDefaultFinalization
      (s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot != 0)
      (v.readSlot 225 != 0) (t.readSlot 225 != 0) R.val T.val (t.readSlot 223).val ∧
    ParetoCreditVault.Audit.Spec.RecoveryMultiplier R.val T.val = some (t.readSlot 223).val := by
  obtain ⟨hc,ht,hne,hSU⟩ := strategy_wiring hi
  have hr : RefinesPareto ctx ((strategyView s).readAddrSlot 205)
      (strategyView s).thisAddress ((strategyView s).readAddrSlot 204) := by
    rw [hc,ht]; exact href
  have hp := Recovery1Full.successful_spec_instantiations hr hne hSU h
  rw [snapshot_eq hi,hc,strategyView_cdoContractValueAt_eq_apr0Tvl hi href h] at hp
  have hd : (strategyView s).storageWords (.contractSlot s.thisAddress.toNat Cdo.IdleCDOEpochVariant.defaulted.slot) =
      s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot := by
    simp [strategyView,ContractState.enterHop,ContractState.switchSlotWorld,
      ContractState.withStorageWords,ContractState.readSlot,ContractState.storage,
      natne hi.deployment.cdo.ne_strat,Ne.symm (natne hi.deployment.cdo.ne_strat)]
  dsimp only at hp ⊢
  rw [hd] at hp
  exact hp

/-- The natural total basis is the actual active basis plus full-domain
normal/APR0 and applicable instant receipts. Checked additions come from success. -/
theorem finalization_total_basis {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hi : InvFacts s) (hl : DefaultReceiptLedger s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    let v := strategyView s
    ((apr0Tvl v s.thisAddress (strategyOf s) (tokenOf s) + activeInterestBasis v s.thisAddress) +
      pendingClaimBasis v).val =
      (apr0Tvl v s.thisAddress (strategyOf s) (tokenOf s)).val + (activeInterestBasis v s.thisAddress).val +
      (normalClaimSum s + if v.readSlot 212 ≠ 0 then instantEpochBucket s (v.readSlot 216) else 0) := by
  obtain ⟨hc,ht,hne,hSU⟩ := strategy_wiring hi
  have hr : RefinesPareto ctx ((strategyView s).readAddrSlot 205)
      (strategyView s).thisAddress ((strategyView s).readAddrSlot 204) := by
    rw [hc,ht]; exact href
  have hp := Recovery1Full.successful_total_basis_sum hr hne hSU h
  rw [snapshot_eq hi,hc,strategyView_cdoContractValueAt_eq_apr0Tvl hi href h] at hp
  rw [finalization_receipt_basis hi hl href h] at hp
  exact hp

/-- A second successful generated finalization is impossible, regardless of
which sender/context/recovery amount is supplied to the second call. -/
theorem finalization_once {s t t' : ContractState}
    {ctx ctx' : Contracts.ExecutableCallContext} {source source' : Address}
    {recovered recovered' nav nav' : Uint256}
    (hi : InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    IdleCreditVault.finalizeDefaultRecovery ctx' recovered' source' t ≠ .success nav' t' := by
  obtain ⟨hc,ht,hne,hSU⟩ := strategy_wiring hi
  have hr : RefinesPareto ctx ((strategyView s).readAddrSlot 205)
      (strategyView s).thisAddress ((strategyView s).readAddrSlot 204) := by
    rw [hc,ht]; exact href
  exact Recovery1Full.no_second_success hr hne hSU h



/-- Generated finalization carries each eligible receipt calculator, including
APR0 principal/stamp/rate, unchanged. This is a step proof, not a post-InvFacts assumption. -/
theorem finalization_preserves_bases {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hi : InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    ∀ user : Address, ∀ e : Uint256,
      epochClaimBasis t user e = epochClaimBasis (strategyView s) user e ∧
      t.readMapChain 228 [user.toNat,e.val] 0 = (strategyView s).readMapChain 228 [user.toNat,e.val] 0 := by
  obtain ⟨hc,ht,hne,hSU⟩ := strategy_wiring hi
  have hr : RefinesPareto ctx ((strategyView s).readAddrSlot 205)
      (strategyView s).thisAddress ((strategyView s).readAddrSlot 204) := by
    rw [hc,ht]; exact href
  intro user e
  have hp := Recovery1Full.successful_preserves_claim_receipts hr hne hSU h user
  have hrate : t.readMapUint 220 e = (strategyView s).readMapUint 220 e :=
    finalizeDefaultRecovery_frame hr hne hSU h _ (Or.inr rfl) (by simp [RecoveryFinalKey])
  refine ⟨?_,hp.2.2.1 e⟩
  have h226 : t.storageWords (.mapChain 226 [user.toNat,e.val] 0) =
      (strategyView s).storageWords (.mapChain 226 [user.toNat,e.val] 0) := hp.2.2.2.1 e
  have h219_0 : t.storageWords (.mapChain 219 [user.toNat] 0) =
      (strategyView s).storageWords (.mapChain 219 [user.toNat] 0) := hp.2.2.2.2 0
  have h219_1 : t.storageWords (.mapChain 219 [user.toNat] 1) =
      (strategyView s).storageWords (.mapChain 219 [user.toNat] 1) := hp.2.2.2.2 1
  unfold epochClaimBasis epochApr0Interest epochReq apr0InEpoch apr0Principal apr0Epoch apr0Word
  rw [h226,h219_0,h219_1,hrate]

/-- Both full-domain receipt sums are transported by the actual generated
step. No post-state InvFacts premise is required. -/
theorem finalization_preserves_sums {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hi : InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    (∑ u : Fin (2 ^ 160), (epochClaimBasis t (Core.Address.ofNat u.val)
      ((strategyView s).readSlot 216)).val) = normalClaimSum s ∧
    ∀ e : Uint256, (∑ u : Fin (2 ^ 160), (t.readMapChain 228 [u.val,e.val] 0).val) =
      instantEpochBucket s e := by
  have hp := finalization_preserves_bases hi href h
  constructor
  · unfold normalClaimSum
    apply Finset.sum_congr rfl
    intro u _; rw [(hp _ _).1]
  · intro e
    unfold instantEpochBucket instantReceipt
    apply Finset.sum_congr rfl
    intro u _
    have hv : (Core.Address.ofNat u.val).toNat = u.val := by
      simp only [Core.Address.toNat_ofNat,show Core.Address.modulus = 2 ^ 160 from rfl,
        Nat.mod_eq_of_lt u.isLt]
    rw [hv]
    have h1 : t.readMapChain 228 [(Core.Address.ofNat u.val).toNat, e.val] 0 =
        s.storageWords (.scoped (strategyOf s).toNat (.mapChain 228 [(Core.Address.ofNat u.val).toNat, e.val] 0)) :=
      (hp (Core.Address.ofNat u.val) e).2
    rw [hv] at h1
    exact congrArg Core.Uint256.val h1



/-- Reserve accrual does not change any user's normal/APR0/instant basis. The
source only writes reserve 222; this theorem does not assert cash was collected. -/
theorem reserve_preserves_bases {s t : ContractState} {amount : Uint256} {v : Unit}
    (_hi : InvFacts s)
    (h : IdleCreditVault.reserveDefaultRecovery amount (strategyView s) = .success v t) :
    (strategyView s).readSlot 225 = 0 ∧
    ∀ user : Address, ∀ e : Uint256,
      epochClaimBasis t user e = epochClaimBasis (strategyView s) user e ∧
      t.readMapChain 228 [user.toNat,e.val] 0 = (strategyView s).readMapChain 228 [user.toNat,e.val] 0 := by
  have hp := reserveDefaultRecovery_success h
  refine ⟨hp.2.1,?_⟩
  intro user e
  have hf (k : StorageKey) (hk : k ≠ .slot 222) : t.storageWords k = (strategyView s).storageWords k :=
    reserveDefaultRecovery_frame h k hk
  constructor
  · unfold epochClaimBasis epochApr0Interest epochReq apr0InEpoch apr0Principal apr0Epoch apr0Word
    simp only [ContractState.readMapUint,ContractState.storageMapUint]
    rw [hf _ (by simp),hf _ (by simp),hf _ (by simp),hf _ (by simp)]
  · exact hf _ (by simp)



/-- Aggregate-to-user equalities at the actual strategy post-state. The normal
boundary ledger is transported; the instant equality comes from field 14. -/
theorem finalization_ledger_after {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hi : InvFacts s) (hl : DefaultReceiptLedger s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    (t.readSlot 211).val = (∑ u : Fin (2 ^ 160),
      (epochClaimBasis t (Core.Address.ofNat u.val) (t.readSlot 224)).val) ∧
    ∀ e : Uint256, (t.readMapUint 229 e).val =
      ∑ u : Fin (2 ^ 160), (t.readMapChain 228 [u.val,e.val] 0).val := by
  obtain ⟨hc,ht,hne,hSU⟩ := strategy_wiring hi
  have hr : RefinesPareto ctx ((strategyView s).readAddrSlot 205)
      (strategyView s).thisAddress ((strategyView s).readAddrSlot 204) := by
    rw [hc,ht]
    exact href
  have hp := recoveryFinalPost_accounting (finalizeDefaultRecovery_success hr hne hSU h)
  have hnormal : t.readSlot 211 = (strategyView s).readSlot 211 := by
    change t.storageWords (.slot 211) = _
    rw [hp.2 _ (Or.inl rfl),snapshot_eq hi]
    simp [finalRecoveryWords,ContractState.readSlot,ContractState.storage]
  have he : t.readSlot 224 = (strategyView s).readSlot 216 :=
    (finalizeDefaultRecovery_channels hr hne hSU h).2.2.2.2.1
  have hs := finalization_preserves_sums hi href h
  constructor
  · rw [he,hs.1,hnormal]
    exact hl
  · intro e
    have hm : t.readMapUint 229 e = (strategyView s).readMapUint 229 e :=
      finalizeDefaultRecovery_frame hr hne hSU h _ (Or.inr rfl) (by simp [RecoveryFinalKey])
    rw [hm,hs.2 e]
    exact hi.instant_bucket e

end ParetoCreditVault.Audit.Verity.Source.G3Recovery
