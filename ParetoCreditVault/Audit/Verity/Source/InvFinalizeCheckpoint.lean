import ParetoCreditVault.Audit.Verity.Source.InvFinalizeCdoReserve
import ParetoCreditVault.Audit.Verity.Source.InvariantOrdinaryPrice

/-!
INV-1 track I-c, iteration 3, part (2d): price checkpoints after the
generated public `finalizeDefault`. Inside `_forceUpdateAccounting` the
`skipDefaultCheck` word is 1, so `_virtualPriceAux` never takes the
"unchanged NAV keeps old price" branch; every remaining branch satisfies
`price * supply ≤ newNAV * 1e18` by construction (zero supply, zero price,
or `newNAV * 1e18 / supply`).
-/

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsCdo

theorem virtualPriceValue_checkpoint_skip (s : ContractState) (tr : Address)
    (nav lastNAV ltn sr : Uint256)
    (hskip : s.readSlot IdleCDOCreditVault.skipDefaultCheck.slot ≠ 0) :
    (virtualPriceValue s tr nav lastNAV ltn sr).1.val * (supplyAt s tr).val ≤
      (toUint256 (Core.Int256.add (toInt256 ltn) (virtualPriceValue s tr nav lastNAV ltn sr).2)).val * 10^18 := by
  unfold virtualPriceValue
  split_ifs with h1 h2 h3
  · have hz : supplyAt s tr = 0 := by simpa using h1
    simp [hz]
  · simp
  · exfalso; apply hskip; exact beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ h3).2
  · unfold priceFinish
    dsimp only
    have hO : IdleCDOCreditVault.ONE_TRANCHE_TOKEN.val = 10^18 := by decide
    set n := toUint256 (Core.Int256.add (toInt256 ltn)
      (accountingTrancheGain s tr nav lastNAV ltn sr))
    change ((EVM.Uint256.div (EVM.Uint256.mul n IdleCDOCreditVault.ONE_TRANCHE_TOKEN) (supplyAt s tr)).val) *
      (supplyAt s tr).val ≤ n.val * 10^18
    have hmul : (EVM.Uint256.mul n IdleCDOCreditVault.ONE_TRANCHE_TOKEN).val ≤ n.val * 10^18 := by
      simp only [EVM.Uint256.mul, Core.Uint256.mul, Core.Uint256.val_ofNat, hO]
      exact Nat.mod_le _ _
    apply le_trans _ hmul
    simp only [EVM.Uint256.div, Core.Uint256.div]
    split_ifs with hz
    · simp
    · simp only [Core.Uint256.val_ofNat]
      have hlt : (EVM.Uint256.mul n IdleCDOCreditVault.ONE_TRANCHE_TOKEN).val / (supplyAt s tr).val <
          Core.Uint256.modulus :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (EVM.Uint256.mul n IdleCDOCreditVault.ONE_TRANCHE_TOKEN).isLt
      rw [Nat.mod_eq_of_lt hlt]
      exact Nat.div_mul_le_self _ _


/-- Forced accounting with `skipDefaultCheck := 1`: both stored price/NAV
pairs satisfy the checkpoint inequality against the (unchanged) supplies. -/
theorem forcedAccounting_checkpoints (m : ContractState) (strat tok : Address) :
    let q := m.writeSlot 1211023 1
    ((forcedAccountingState m strat tok).readSlot 220).val * (supplyAt q (q.readAddrSlot aaTrancheSlot)).val ≤
      ((forcedAccountingState m strat tok).readSlot 222).val * 10^18 ∧
    ((forcedAccountingState m strat tok).readSlot 221).val * (supplyAt q (q.readAddrSlot bbTrancheSlot)).val ≤
      ((forcedAccountingState m strat tok).readSlot 223).val * 10^18 := by
  intro q
  obtain ⟨hA,hB,hpA,hpB⟩ := forcedAccountingState_readNAV m strat tok
  have hskip : (uaFeeState q strat tok).readSlot IdleCDOCreditVault.skipDefaultCheck.slot ≠ 0 := by
    rw [uaFeeState_readSlot _ _ _ _ (by decide) (by decide)]
    simp [q, ContractState.readSlot_writeSlot_same, IdleCDOCreditVault.skipDefaultCheck]
    decide
  have hsup (tr : Address) : supplyAt (uaFeeState q strat tok) tr = supplyAt q tr := fee_state_supply _ _ _ _
  refine ⟨?_,?_⟩
  · rw [hA, hpA]
    have hc := virtualPriceValue_checkpoint_skip (uaFeeState q strat tok) (q.readAddrSlot aaTrancheSlot)
      (uaNav q strat tok) (uaLastNAV q) (q.readSlot lastNAVAASlot) (q.readSlot trancheAPRSplitRatioSlot) hskip
    rw [hsup] at hc
    split
    · simp
    · exact hc
  · rw [hB, hpB]
    have hc := virtualPriceValue_checkpoint_skip (uaFeeState q strat tok) (q.readAddrSlot bbTrancheSlot)
      (uaNav q strat tok) (uaLastNAV q) (q.readSlot lastNAVBBSlot) (q.readSlot trancheAPRSplitRatioSlot) hskip
    rw [hsup] at hc
    exact hc


set_option maxHeartbeats 8000000 in
/-- Task 2, last two fields: price checkpoints after public `finalizeDefault`. -/
theorem cdo_finalizeDefault_preserves_checkpoints {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hD : DeployState s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    EmptyOrCheckpoint t (aaOf t) IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot ∧
    EmptyOrCheckpoint t (bbOf t) IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot := by
  have hw := hD.deployment
  have hwc := hw.cdo
  have hI := deployment_cdoFrm hw (fun _ => True)
  obtain ⟨a,d,z,bb,hA,hS,hskim,hdthis,hAC,hAU,hz,hT⟩ := finalizeDefault_success_hop href hI hwc h
  set m := d.exitHop z d.thisAddress (strategyOf s)
  set F := forcedAccountingState (defaultAccountingSeed m (strategyOf s) bb) (strategyOf s) (tokenOf s)
  have hdne : d.thisAddress ≠ strategyOf s := by rw [hdthis]; exact hwc.ne_strat
  have hFthis : (defaultEpochTail F).thisAddress = d.thisAddress := by
    simp [F,defaultEpochTail,ContractState.writeSlot,forcedAccountingState_this,
      defaultAccountingSeed,m,ContractState.exitHop]
  -- t plain slots 220-223 = F's
  have hslot (n : Nat) (hn : n = 220 ∨ n = 221 ∨ n = 222 ∨ n = 223) :
      t.readSlot n = F.readSlot n := by
    change t.storageWords (.slot n) = F.storageWords (.slot n)
    rw [hT.sw, defaultAprState_keep _ (by rw [hFthis]; exact hdne) (by simp [OwnAlias])
      (by simp [HopKey]) (by simp [toInner])]
    rcases hn with rfl | rfl | rfl | rfl <;>
      simp [defaultEpochTail,ContractState.writeSlot,ContractState.withStorageWords]
  -- tranche worlds unchanged from s, and they are third-party worlds
  have hRt := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hw FinalizeCdoKeep) h).1
  have haa : aaOf t = aaOf s := by unfold aaOf; rw [hRt.addr_eq]
  have hbb : bbOf t = bbOf s := by unfold bbOf; rw [hRt.addr_eq]
  have hthisT : t.thisAddress = s.thisAddress := hRt.this_eq
  have hsupT (tr : Address) (h1 : s.thisAddress ≠ tr) (h2 : tr ≠ strategyOf s) (h3 : tr ≠ tokenOf s) :
      Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hthisT, if_neg h1, if_neg h1]
    exact (cdo_finalizeDefault_other_world hD href h tr.toNat (natne h1).symm (natne h2) (natne h3)).1 _
  -- t agrees with the accounting input q off the accounting/tail writes
  set q := (defaultAccountingSeed m (strategyOf s) bb).writeSlot 1211023 1
  have hFq (k : StorageKey) (hk : ¬ AccW k) (hk2 : k ≠ .slot 1211023) :
      F.storageWords k = q.storageWords k := by
    simp only [F, forcedAccountingState]
    split
    · exact updateAccounting_sw sdEpoch sdEpoch_sw _ _ _ k hk
    · have hb : (k == StorageKey.slot 1211023) = false := by simpa using hk2
      simp only [ContractState.writeSlot, ContractState.withStorageWords, hb, Bool.false_eq_true, if_false]
      exact updateAccounting_sw sdEpoch sdEpoch_sw _ _ _ k hk
  have htq (k : StorageKey) (hk : ¬ AccW k) (hk2 : k ≠ .slot 1211023)
      (hnt : ∀ n, k = .slot n → n ∉ [289, 294, 1286001, 1286002, 296, 1296001, 287, 290])
      (ho : ¬ OwnAlias (defaultEpochTail F).thisAddress.toNat k)
      (hp : HopKey (strategyOf s).toNat k)
      (hw : toInner (defaultEpochTail F).thisAddress.toNat (strategyOf s).toNat k ≠ .slot IdleCreditVault.unscaledApr.slot ∧
        toInner (defaultEpochTail F).thisAddress.toNat (strategyOf s).toNat k ≠ .slot IdleCreditVault.lastApr.slot) :
      t.storageWords k = q.storageWords k := by
    rw [hT.sw, defaultAprState_keep _ (by rw [hFthis]; exact hdne) ho hp hw, ← hFq k hk hk2]
    have : (defaultEpochTail F).storageWords k = F.storageWords k := by
      simp only [defaultEpochTail, ContractState.writeSlot]
      rcases k with n | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all
    exact this
  have hqthis : q.thisAddress = s.thisAddress := by
    simp [q,defaultAccountingSeed,ContractState.writeSlot,m,ContractState.exitHop,hdthis]
  have hFt : (defaultEpochTail F).thisAddress = s.thisAddress := hFthis.trans hdthis
  have hAddr (n : Nat) : q.readAddrSlot n = t.readAddrSlot n := by
    simp only [ContractState.readAddrSlot, ContractState.storageAddr]
    rw [htq (.addr n) (by simp [AccW]) (by simp) (by simp) (by simp [OwnAlias]) (by simp [HopKey])
      (by simp [toInner])]
  have hSupQ (tr : Address) (h1 : s.thisAddress ≠ tr) (h2 : tr ≠ strategyOf s) :
      supplyAt q tr = Price1Proof.supplyOf t tr := by
    unfold supplyAt Price1Proof.supplyOf
    rw [hqthis, hthisT, if_neg h1, if_neg h1]
    exact (htq (.contractSlot tr.toNat 2) (by simp [AccW]) (by simp) (by simp)
      (by simp only [OwnAlias, hFt]; exact (natne h1).symm) (by simp [HopKey])
      (by simp [toInner, natne h2])).symm
  have hck := forcedAccounting_checkpoints (defaultAccountingSeed m (strategyOf s) bb) (strategyOf s) (tokenOf s)
  simp only [] at hck
  rw [hAddr, hAddr] at hck
  have haT : t.readAddrSlot aaTrancheSlot = aaOf t := rfl
  have hbT : t.readAddrSlot bbTrancheSlot = bbOf t := rfl
  have hA1 : s.thisAddress ≠ aaOf t := by rw [haa]; exact hwc.ne_aa
  have hA2 : aaOf t ≠ strategyOf s := by rw [haa]; exact hw.tranche_fresh.2.1
  have hB1 : s.thisAddress ≠ bbOf t := by rw [hbb]; exact hwc.ne_bb
  have hB2 : bbOf t ≠ strategyOf s := by rw [hbb]; exact hw.tranche_fresh.2.2.2
  rw [haT, hbT, hSupQ _ hA1 hA2, hSupQ _ hB1 hB2] at hck
  rw [← hslot 220 (by simp), ← hslot 222 (by simp), ← hslot 221 (by simp), ← hslot 223 (by simp)] at hck
  constructor
  · by_cases hz : Price1Proof.supplyOf t (aaOf t) = 0
    · exact Or.inl hz
    · exact Or.inr ⟨Nat.pos_of_ne_zero (fun h0 => hz (Core.Uint256.ext h0)), hck.1⟩
  · by_cases hz : Price1Proof.supplyOf t (bbOf t) = 0
    · exact Or.inl hz
    · exact Or.inr ⟨Nat.pos_of_ne_zero (fun h0 => hz (Core.Uint256.ext h0)), hck.2⟩


/-- Task 2, complete: from `FinalizeInvD s` plus the collected clause and A2,
the generated public `finalizeDefault` lands in `FinalizeInvD t` and
`EpochClosureInvD t` (full `ClosureInvD`, `RunningEndDate`, allowance). -/
theorem cdo_finalizeDefault_preserves_FinalizeInvD {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hi : FinalizeInvD s) (hcol : CollectedInstantReserveBacking s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    FinalizeInvD t ∧ EpochClosureInvD t := by
  obtain ⟨hD,hfee,hapr,hno,hinst,hres,hcdo,hst,hcl,hrp,hdist,hT,hph,hl,hre,hsa⟩ :=
    cdo_finalizeDefault_closure_except_checkpoints hi hcol href h
  obtain ⟨hca,hcb⟩ := cdo_finalizeDefault_preserves_checkpoints hi.1.1.1.1.1 href h
  have hInv : InvD t := InvD.ofPhase4 ⟨hD,hca,hcb,hfee,hapr,hno,hinst,hres,hcdo,hst,hcl⟩ hrp hdist
  have hC : ClosureInvD t := ⟨⟨⟨hInv,hT⟩,hph⟩,hl⟩
  exact ⟨⟨hC,hsa⟩,⟨hC,hre⟩⟩


/-- Proposed guarded field 23. -/
def GuardedCollectedBacking (s : ContractState) : Prop :=
  s.storageWords (.contractSlot (strategyOf s).toNat 225) = 0 → CollectedInstantReserveBacking s

/-- Task 1, guarded form across public `finalizeDefault`: holds afterwards
(vacuously, the finalized word is 1) together with ReserveBound, which
then carries the backing of the prefunded cash inside 222. -/
theorem cdo_finalizeDefault_guarded_collected {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hi : FinalizeInvD s) (hcol : CollectedInstantReserveBacking s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    GuardedCollectedBacking t ∧ ReserveBound t := by
  have hp := finalizeDefault_phase_words hi.1.1.1.1.1.deployment href h
  exact ⟨fun hz => absurd (hp.1.symm.trans hz) (by decide),
    cdo_finalizeDefault_preserves_ReserveBound hi hcol href h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Steps Steps.Witness

/-- Joint kernel non-vacuity of `cdo_finalizeDefault_preserves_FinalizeInvD`:
every hypothesis on one state with partially funded instant requests;
the generated step succeeds; both conclusions hold. -/
theorem finalizeInvD_preservation_nonvacuous : ∃ s t,
    FinalizeInvD s ∧ CollectedInstantReserveBacking s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    IdleCDOEpochVariant.finalizeDefault ctx 0 user s = .success () t ∧
    FinalizeInvD t ∧ EpochClosureInvD t := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) := by
    rw [before_strategy, before_token, show before.thisAddress = cdo by decide +kernel]
    exact pareto_refines _ _ _
  have hi : FinalizeInvD before := ⟨before_ClosureInvD, before_selfAllowance⟩
  have hp := cdo_finalizeDefault_preserves_FinalizeInvD hi before_collected href actual_success
  exact ⟨before, after, hi, before_collected, href, actual_success, hp.1, hp.2⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE
