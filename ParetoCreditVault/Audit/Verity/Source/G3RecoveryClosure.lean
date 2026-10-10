import ParetoCreditVault.Audit.Verity.Source.G3RecoveryBacking
import ParetoCreditVault.Audit.Verity.Source.G3RecoveryClaims
import ParetoCreditVault.Audit.Verity.Source.G3RecoveryPublic
import ParetoCreditVault.Audit.Verity.Source.G3RecoveryCdoPrefix

namespace ParetoCreditVault.Audit.Verity.Source.G3RecoveryClosure
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant InvInterface G3Recovery Strategy Steps ClaimCore
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

def receiptTotalBasis (s : ContractState) : Nat :=
  let v := strategyView s
  (v.readMap 101 s.thisAddress).val + (activeInterestBasis v s.thisAddress).val +
    (normalClaimSum s + if v.readSlot 212 ≠ 0 then instantEpochBucket s (v.readSlot 216) else 0)

/-- RECOVERY-1-RECEIPTS-BACKED (under A-INV-FACTS, A-REFINES-PARETO,
A-RECOVERY-DEFAULT-LEDGER, A-RECOVERY-EXTERNAL-SOURCE).

Actual stored reserve and price satisfy the unchanged independent predicates
on the full-domain receipt-identified basis. Reserve backing is a post-state
fact proved from pre InvFacts, not assumed as post InvFacts. -/
theorem recovery_receipts_backed {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hi : InvFacts s) (hl : DefaultReceiptLedger s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hsource : strategyOf s ≠ source)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    ParetoCreditVault.Audit.Spec.OneTimeDefaultFinalization
      (s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot != 0)
      ((strategyView s).readSlot 225 != 0) (t.readSlot 225 != 0)
      (t.readSlot 222).val (receiptTotalBasis s) (t.readSlot 223).val ∧
    ParetoCreditVault.Audit.Spec.RecoveryMultiplier (t.readSlot 222).val (receiptTotalBasis s) =
      some (t.readSlot 223).val ∧
    (t.readSlot 222).val ≤ (ubal t (tokenOf s) (strategyOf s)).val ∧
    (∑ u : Fin (2 ^ 160), (epochClaimBasis t (Core.Address.ofNat u.val)
      ((strategyView s).readSlot 216)).val) = normalClaimSum s ∧
    ∀ e : Uint256, (∑ u : Fin (2 ^ 160), (t.readMapChain 228 [u.val,e.val] 0).val) =
      instantEpochBucket s e := by
  have hp := finalization_spec hi href h
  have ht := finalization_total_basis hi hl href h
  obtain ⟨hc,hu,hne,hSU⟩ := strategy_wiring hi
  have hr : RefinesPareto ctx ((strategyView s).readAddrSlot 205)
      (strategyView s).thisAddress ((strategyView s).readAddrSlot 204) := by
    rw [hc,hu]; exact href
  have hrecord := (Recovery1Full.successful_shared_multiplier hr hne hSU h).2.1
  rw [snapshot_eq hi] at hrecord
  dsimp only at hp ht
  change _ = receiptTotalBasis s at ht
  rw [ht,← hrecord] at hp
  exact ⟨hp.1,hp.2,G3RecoveryBacking.finalization_backed hi href hsource h,
    (finalization_preserves_sums hi href h).1,(finalization_preserves_sums hi href h).2⟩

/-- `recovery_receipts_backed` with `DefaultReceiptLedger` discharged from the
unguarded `PendingLedger` equation and zero current-epoch APR0 rate. -/
theorem recovery_receipts_backed_of_pending_and_zero_rate {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hi : InvFacts s)
    (hpending : (s.storageWords (.contractSlot (strategyOf s).toNat 211)).val =
      normalEpochBucket s (s.storageWords (.contractSlot (strategyOf s).toNat 216)) +
        openAPR0Sum s)
    (hrate : (strategyView s).readMapUint 220 ((strategyView s).readSlot 216) = 0)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hsource : strategyOf s ≠ source)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    ParetoCreditVault.Audit.Spec.OneTimeDefaultFinalization
      (s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot != 0)
      ((strategyView s).readSlot 225 != 0) (t.readSlot 225 != 0)
      (t.readSlot 222).val (receiptTotalBasis s) (t.readSlot 223).val ∧
    ParetoCreditVault.Audit.Spec.RecoveryMultiplier (t.readSlot 222).val (receiptTotalBasis s) =
      some (t.readSlot 223).val ∧
    (t.readSlot 222).val ≤ (ubal t (tokenOf s) (strategyOf s)).val ∧
    (∑ u : Fin (2 ^ 160), (epochClaimBasis t (Core.Address.ofNat u.val)
      ((strategyView s).readSlot 216)).val) = normalClaimSum s ∧
    ∀ e : Uint256, (∑ u : Fin (2 ^ 160), (t.readMapChain 228 [u.val,e.val] 0).val) =
      instantEpochBucket s e :=
  recovery_receipts_backed hi (defaultReceiptLedger_of_pending_and_zero_rate hpending hrate) href hsource h



/-- Exact aggregate precision residue at the actual recorded price. It is
separate from each user's payout residue, so neither rounding stage is hidden. -/
theorem finalization_rounding_residue {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hi : InvFacts s) (hl : DefaultReceiptLedger s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hsource : strategyOf s ≠ source)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    (t.readSlot 223).val * receiptTotalBasis s +
      ((t.readSlot 222).val * 1000000000000000000 % receiptTotalBasis s) =
      (t.readSlot 222).val * 1000000000000000000 ∧
    ((t.readSlot 222).val * 1000000000000000000 % receiptTotalBasis s) < receiptTotalBasis s := by
  have hp := (recovery_receipts_backed hi hl href hsource h).1
  have hprice := hp.2.2.2.2
  have hpos := hp.2.2.2.1
  constructor
  · rw [hprice,Nat.mul_comm (_ / _) _]
    exact Nat.div_add_mod _ _
  · exact Nat.mod_lt _ hpos



/-- Each individual normal/APR0 receipt is a term of the full address sum. -/
theorem normal_single_le_sum (s : ContractState) (user : Address) :
    (epochClaimBasis (strategyView s) user ((strategyView s).readSlot 216)).val ≤ normalClaimSum s := by
  let i : Fin (2 ^ 160) := ⟨user.toNat,user.isLt⟩
  have hi : Core.Address.ofNat i.val = user := by
    apply Core.Address.ext
    exact Nat.mod_eq_of_lt user.isLt
  have hs := Finset.single_le_sum
    (fun (u : Fin (2 ^ 160)) (_ : u ∈ Finset.univ) =>
      Nat.zero_le (epochClaimBasis (strategyView s) (Core.Address.ofNat u.val)
        ((strategyView s).readSlot 216)).val) (Finset.mem_univ i)
  rw [hi] at hs
  exact hs

/-- Every user's actual post-finalization normal quote is receipt times the
one recorded multiplier. The ledger and generated checked total-price product
derive the per-user no-wrap bound; it is not a new hypothesis. -/
theorem finalized_normal_entitlement {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hi : InvFacts s) (hl : DefaultReceiptLedger s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hsource : strategyOf s ≠ source)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    ∀ user : Address,
      defaultedBasis t user = epochClaimBasis (strategyView s) user ((strategyView s).readSlot 216) ∧
      (defaultedAmount t user).val =
        (epochClaimBasis (strategyView s) user ((strategyView s).readSlot 216)).val *
          (t.readSlot 223).val / 1000000000000000000 ∧
      (defaultedAmount t user).val * 1000000000000000000 +
        ((epochClaimBasis (strategyView s) user ((strategyView s).readSlot 216)).val *
          (t.readSlot 223).val % 1000000000000000000) =
        (epochClaimBasis (strategyView s) user ((strategyView s).readSlot 216)).val * (t.readSlot 223).val := by
  obtain ⟨hc,hu,hne,hSU⟩ := strategy_wiring hi
  have hr : RefinesPareto ctx ((strategyView s).readAddrSlot 205)
      (strategyView s).thisAddress ((strategyView s).readAddrSlot 204) := by
    rw [hc,hu]; exact href
  have he : t.readSlot 224 = (strategyView s).readSlot 216 :=
    (finalizeDefaultRecovery_channels hr hne hSU h).2.2.2.2.1
  have hspec := (recovery_receipts_backed hi hl href hsource h).1
  have hprice : (t.readSlot 223).val = (t.readSlot 222).val * 1000000000000000000 / receiptTotalBasis s :=
    hspec.2.2.2.2
  have hrecord := (Recovery1Full.successful_shared_multiplier hr hne hSU h).2.1
  have hbound := Recovery1Full.success_price_product_bound hr hne hSU h
  rw [snapshot_eq hi] at hrecord hbound
  rw [← hrecord] at hbound
  intro user
  have hb : defaultedBasis t user = epochClaimBasis (strategyView s) user ((strategyView s).readSlot 216) := by
    unfold defaultedBasis
    rw [he]
    exact (finalization_preserves_bases hi href h user _).1
  have hle : (defaultedBasis t user).val ≤ receiptTotalBasis s := by
    rw [hb]
    have hs := normal_single_le_sum s user
    dsimp [receiptTotalBasis]
    omega
  have hprod : (defaultedBasis t user).val * (t.readSlot 223).val < Core.Uint256.modulus := by
    have hmul := Nat.mul_le_mul_right (t.readSlot 223).val hle
    have hd := Nat.div_mul_le_self ((t.readSlot 222).val * 1000000000000000000) (receiptTotalBasis s)
    rw [← hprice] at hd
    have hb' : (t.readSlot 222).val * 1000000000000000000 ≤ Core.MAX_UINT256 := hbound
    rw [← Core.Uint256.max_uint256_succ_eq_modulus]
    nlinarith
  have hv : (defaultedAmount t user).val =
      (defaultedBasis t user).val * (t.readSlot 223).val / 1000000000000000000 := by
    unfold defaultedAmount
    split_ifs with hz
    · simp [hz]
    · rw [ParetoCreditVault.Audit.Common.Exec.div_val _ _ (by decide),Core.Uint256.mul_eq_of_lt hprod]; rfl
  refine ⟨hb,by simpa only [hb] using hv,?_⟩
  rw [hv,hb,Nat.mul_comm (_ / _) _]
  exact Nat.div_add_mod _ _



theorem instant_single_le_sum (s : ContractState) (user : Address) (e : Uint256) :
    (instantReceipt s user e).val ≤ instantEpochBucket s e := by
  let i : Fin (2 ^ 160) := ⟨user.toNat,user.isLt⟩
  have hi : Core.Address.ofNat i.val = user := by
    apply Core.Address.ext
    exact Nat.mod_eq_of_lt user.isLt
  have hs := Finset.single_le_sum
    (fun (u : Fin (2 ^ 160)) (_ : u ∈ Finset.univ) =>
      Nat.zero_le (instantReceipt s (Core.Address.ofNat u.val) e).val) (Finset.mem_univ i)
  rw [hi] at hs
  exact hs

/-- Applicable current instant receipts use exactly the same recorded
multiplier as the normal/APR0 receipts. The pending selector is the source
selector; fully funded instant epochs remain outside this recovery basis. -/
theorem finalized_instant_entitlement {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hi : InvFacts s) (hl : DefaultReceiptLedger s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hsource : strategyOf s ≠ source) (hpending : (strategyView s).readSlot 212 ≠ 0)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    ∀ user : Address,
      defaultInstantBasis t user = instantReceipt s user ((strategyView s).readSlot 216) ∧
      (defaultInstantPayout t user).val =
        (instantReceipt s user ((strategyView s).readSlot 216)).val * (t.readSlot 223).val / 1000000000000000000 ∧
      (defaultInstantPayout t user).val * 1000000000000000000 +
        ((instantReceipt s user ((strategyView s).readSlot 216)).val * (t.readSlot 223).val % 1000000000000000000) =
        (instantReceipt s user ((strategyView s).readSlot 216)).val * (t.readSlot 223).val := by
  obtain ⟨hc,hu,hne,hSU⟩ := strategy_wiring hi
  have hr : RefinesPareto ctx ((strategyView s).readAddrSlot 205)
      (strategyView s).thisAddress ((strategyView s).readAddrSlot 204) := by
    rw [hc,hu]; exact href
  have he : t.readSlot 224 = (strategyView s).readSlot 216 :=
    (finalizeDefaultRecovery_channels hr hne hSU h).2.2.2.2.1
  have hspec := (recovery_receipts_backed hi hl href hsource h).1
  have hprice : (t.readSlot 223).val = (t.readSlot 222).val * 1000000000000000000 / receiptTotalBasis s :=
    hspec.2.2.2.2
  have hrecord := (Recovery1Full.successful_shared_multiplier hr hne hSU h).2.1
  have hbound := Recovery1Full.success_price_product_bound hr hne hSU h
  rw [snapshot_eq hi] at hrecord hbound
  rw [← hrecord] at hbound
  intro user
  have hb : defaultInstantBasis t user = instantReceipt s user ((strategyView s).readSlot 216) := by
    change t.readMapChain 228 [user.toNat,(t.readSlot 224).val] 0 = _
    rw [he]
    exact (finalization_preserves_bases hi href h user _).2
  have hle : (defaultInstantBasis t user).val ≤ receiptTotalBasis s := by
    rw [hb]
    have hs := instant_single_le_sum s user ((strategyView s).readSlot 216)
    dsimp [receiptTotalBasis]
    rw [if_pos hpending]
    omega
  have hprod : (defaultInstantBasis t user).val * (t.readSlot 223).val < Core.Uint256.modulus := by
    have hmul := Nat.mul_le_mul_right (t.readSlot 223).val hle
    have hd := Nat.div_mul_le_self ((t.readSlot 222).val * 1000000000000000000) (receiptTotalBasis s)
    rw [← hprice] at hd
    have hb' : (t.readSlot 222).val * 1000000000000000000 ≤ Core.MAX_UINT256 := hbound
    rw [← Core.Uint256.max_uint256_succ_eq_modulus]
    nlinarith
  have hv : (defaultInstantPayout t user).val =
      (defaultInstantBasis t user).val * (t.readSlot 223).val / 1000000000000000000 := by
    unfold defaultInstantPayout
    split_ifs with hz
    · simp [hz]
    · rw [ParetoCreditVault.Audit.Common.Exec.div_val _ _ (by decide),Core.Uint256.mul_eq_of_lt hprod]; rfl
  refine ⟨hb,by simpa only [hb] using hv,?_⟩
  rw [hv,hb,Nat.mul_comm (_ / _) _]
  exact Nat.div_add_mod _ _


/-- Tail transport for every recovery slot, not just reserve slot 222. -/
theorem finalize_tail_recovery_slot {d z t : ContractState} {strat tok : Address} {bb : Uint256}
    (hne : d.thisAddress ≠ strat)
    (hj : Jrnl (defaultAprState (defaultEpochTail (forcedAccountingState
      (defaultAccountingSeed (d.exitHop z d.thisAddress strat) strat bb) strat tok)) strat) t)
    (n : Nat) (hn : n ≠ IdleCreditVault.unscaledApr.slot ∧ n ≠ IdleCreditVault.lastApr.slot) :
    t.storageWords (.contractSlot strat.toNat n) = z.readSlot n := by
  rw [hj.sw]
  have ht : (defaultEpochTail (forcedAccountingState
      (defaultAccountingSeed (d.exitHop z d.thisAddress strat) strat bb) strat tok)).thisAddress =
      d.thisAddress := by
    simp [defaultEpochTail,ContractState.writeSlot,
      forcedAccountingState_this,defaultAccountingSeed,ContractState.exitHop]
  rw [defaultAprState_keep _ (by rw [ht]; exact hne)
    (by simp only [OwnAlias,ht]; exact (natne hne).symm) (by simp [HopKey])
    (by simpa [toInner] using hn)]
  rw [defaultEpochTail_contractSlot,forcedAccountingState_contractSlot,defaultAccountingSeed_contractSlot]
  exact ClaimCore.exitHop_contractSlot_callee d z d.thisAddress strat (natne hne) n

/-- RECOVERY-1 at the public CDO entrypoint. No strategy execution or post-state
invariant is assumed: both the actual hop and its backing are derived from the
public success. The receipt basis is the caller's pre-state full-domain basis. -/
theorem cdo_finalizeDefault_receipts_backed {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered : Uint256}
    (hi : InvFacts s) (hl : DefaultReceiptLedger s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hsource : strategyOf s ≠ source)
    (h : Cdo.IdleCDOEpochVariant.finalizeDefault ctx recovered source s = .success () t) :
    ParetoCreditVault.Audit.Spec.OneTimeDefaultFinalization
      (s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot != 0)
      ((strategyView s).readSlot 225 != 0)
      (t.storageWords (.contractSlot (strategyOf s).toNat 225) != 0)
      (t.storageWords (.contractSlot (strategyOf s).toNat 222)).val (receiptTotalBasis s)
      (t.storageWords (.contractSlot (strategyOf s).toNat 223)).val ∧
    ParetoCreditVault.Audit.Spec.RecoveryMultiplier
      (t.storageWords (.contractSlot (strategyOf s).toNat 222)).val (receiptTotalBasis s) =
      some (t.storageWords (.contractSlot (strategyOf s).toNat 223)).val ∧
    (t.storageWords (.contractSlot (strategyOf s).toNat 222)).val ≤
      (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
  obtain ⟨a,d,z,bb,hA,hS,hskim,hdthis,hAC,hAU,hz,hT⟩ :=
    finalizeDefault_success_hop href (deployment_cdoFrm hi.deployment (fun _ => True)) hi.deployment.cdo h
  obtain ⟨hiD,hthis,hs,ht,hslots,hcontract,hm⟩ := finalize_prefix_facts hi href hA hS hskim
  have hview : strategyView d = d.enterHop d.thisAddress (strategyOf s) := by unfold strategyView; rw [hs]
  have hrefD : RefinesPareto ctx d.thisAddress (strategyOf d) (tokenOf d) := by rw [hthis,hs,ht]; exact href
  have hnormal : normalClaimSum d = normalClaimSum s := by
    have hhop (x : ContractState) (p : Nat) (us : List Nat) (off : Nat) :
        (x.enterHop x.thisAddress (strategyOf s)).storageWords (.mapChain p us off) =
          x.storageWords (.scoped (strategyOf s).toNat (.mapChain p us off)) :=
      ClaimCore.enterHop_plainNonSlot _ _ _ _ rfl
    unfold normalClaimSum strategyView
    simp only [epochClaimBasis,epochReq,apr0InEpoch,apr0Principal,apr0Epoch,apr0Word,epochApr0Interest,
      ContractState.enterHop_readSlot,ContractState.enterHop_readMapUint,
      hhop,hs,hcontract,hm]
  have hlD : DefaultReceiptLedger d := by
    unfold DefaultReceiptLedger
    rw [hs,hcontract,hnormal]
    exact hl
  have hb := recovery_receipts_backed hiD hlD hrefD (by rw [hs]; exact hsource)
    (by rw [hview]; exact hz)
  have hbasis : receiptTotalBasis d = receiptTotalBasis s := by
    have hcaller (x : ContractState) (A : Address) (n : Nat) :
        (x.enterHop A (strategyOf s)).storageWords (.contractSlot A.toNat n) =
          x.readSlot n := Steps.enterHop_callerSlot x A (strategyOf s) n
    unfold receiptTotalBasis strategyView
    simp only [hnormal,hs,hthis,activeInterestBasis,cdoWord,
      ContractState.enterHop_readSlot,ContractState.enterHop_readMap,
      hcaller,hslots,hcontract,hm,
      instantEpochBucket,instantReceipt]
  have hpre225 : (strategyView d).readSlot 225 = (strategyView s).readSlot 225 := by
    simp only [strategyView,ContractState.enterHop_readSlot,hs,hcontract]
  have h222 := finalize_tail_recovery_slot (by rw [hdthis]; exact hi.deployment.cdo.ne_strat) hT 222 (by decide)
  have h223 := finalize_tail_recovery_slot (by rw [hdthis]; exact hi.deployment.cdo.ne_strat) hT 223 (by decide)
  have h225 := finalize_tail_recovery_slot (by rw [hdthis]; exact hi.deployment.cdo.ne_strat) hT 225 (by decide)
  have hcash : t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) =
      ubal z (tokenOf d) (strategyOf d) := by
    rw [finalize_tail_word (by rw [hdthis]; exact hi.deployment.cdo.ne_strat) hT _
      (Or.inr ⟨_,_,rfl,natne hi.deployment.cdo.strat_ne_tok.symm,
        by rw [hdthis]; exact natne hi.deployment.cdo.ne_tok.symm⟩)]
    rw [ht,hs]
    simp [ubal,ContractState.exitHop,ContractState.switchSlotWorld,
      ContractState.withStorageWords,natne hi.deployment.cdo.strat_ne_tok.symm]
  rw [h222,h223,h225,hcash]
  rw [hbasis,hpre225,hslots] at hb
  exact ⟨hb.1,hb.2.1,hb.2.2.1⟩

end ParetoCreditVault.Audit.Verity.Source.G3RecoveryClosure
