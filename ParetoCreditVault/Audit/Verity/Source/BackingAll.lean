import ParetoCreditVault.Audit.Verity.Source.BackingPending
import ParetoCreditVault.Audit.Verity.Source.BackingRead
import ParetoCreditVault.Audit.Verity.Source.BackingShardAccountingProof
import ParetoCreditVault.Audit.Verity.Source.BackingShardDeploy
import ParetoCreditVault.Audit.Verity.Source.BackingShardDepositProof
import ParetoCreditVault.Audit.Verity.Source.BackingRequestProof
import ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff
import ParetoCreditVault.Audit.Verity.Source.BackingShardStopProof
import ParetoCreditVault.Audit.Verity.Source.BackingShardStopEpochProof
import ParetoCreditVault.Audit.Verity.Source.BackingFinalizeProved

/-!
# A-P2 CDO Token Backing: full obligation closure (`Pending.BackingAll`) and backed `PRICE-1`

1. Discharges all nine A-P2 backing obligations (`Pending.BackingAll`, B0–B8) unconditionally
   from the proved shard theorems (zero `sorry`, zero custom axioms, zero `native_decide`).
2. Replaces the per-step A-P2 assumption (`NoUnregisteredNavDrop` / `lifecycleNoUnregisteredNavDrop`)
   in `PRICE-1` with the proved backing invariant `BackingDefs.BackingInv s` (plus the `int256`
   balance range `stratBalOf s < 2 ^ 255`), yielding `price1_backed_lifecycle_episode` over the
   complete public CDO lifecycle (`depositAA`, `depositBB`, `startEpoch`, `requestWithdraw`,
   `updateAccounting`, `stopEpochWithDuration`, `finalizeDefault`), together with a joint
   non-vacuity witness (`price1_backed_lifecycle_witness`).
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingAll
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.BackingDefs
open ParetoCreditVault.Audit.Verity.Source.G5Price

set_option maxRecDepth 20000

/-! ## 1. Unconditional closure of all nine A-P2 obligations (`Pending.BackingAll`) -/

/-- B4 (`writeOffDeposit`) discharged unconditionally via B0. -/
theorem backingWriteOff_proved : Pending.BackingWriteOff :=
  BackingShardWriteOff.backingWriteOff_proved_of
    BackingShardAccountingProof.updateAccounting_backing_ne

/-- B5 (`startEpoch`) discharged unconditionally via B0. -/
theorem backingStart_proved : Pending.BackingStart :=
  BackingShardStopProof.backingStart_proved_of
    BackingShardAccountingProof.updateAccounting_backing_ne

/-- All nine A-P2 CDO token backing obligations (`Pending.BackingAll`, B0–B8). -/
theorem backingAll_proved : Pending.BackingAll :=
  ⟨BackingShardAccountingProof.backingAccounting_proved,
   BackingShardDeploy.backingDeploy_proved,
   BackingShardDepositProof.backingDeposit_proved,
   BackingRequestProof.backingRequest_proved,
   backingWriteOff_proved,
   backingStart_proved,
   BackingShardStopEpochProof.backingStop_proved,
   BackingFinalizeProved.backingFinalize_proved,
   BackingShardDeploy.backingPreserve_proved⟩

/-! ## 2. Discharging A-P2 from `BackingInv` and backed `PRICE-1` -/

/-- Backed `PRICE-1` pre-state domain: `InvFacts`, initialized positive AA price,
nonempty AA tranche, CDO token backing `BackingInv`, and `stratBalOf s < 2 ^ 255`.
Note that `AP3NavBB s` (`lastNAVBB < 2 ^ 255`) is derived rather than assumed. -/
def BackedPriceDomain (s : ContractState) : Prop :=
  InvFacts s ∧ Price1.initializedNonemptyAA s ∧ APNonempty s ∧
    BackingInv s ∧ stratBalOf s < 2 ^ 255

theorem BackedPriceDomain.toG5PriceDomain {s : ContractState} (h : BackedPriceDomain s) :
    G5PriceDomain s := by
  obtain ⟨hi, hinit, hne, hb, hsb⟩ := h
  have hnav := hb.navSum_le
  refine ⟨hi, hinit, hne, ?_⟩
  unfold AP3NavBB
  simp only [navAAOf, navBBOf] at hnav
  omega

/-- At any post-skim lifecycle accounting entry `u`, `BackingInv s` (plus `stratBalOf s < 2^255`)
discharges `G5Price.NoUnregisteredNavDropAt ctx u` without any A-P2 premise. -/
theorem lifecycle_noUnregisteredNavDropAt_of_backing
    {ctx : Contracts.ExecutableCallContext} {s u : ContractState}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hb : BackingInv s) (hsb : stratBalOf s < 2 ^ 255)
    (hu : lifecycleAccountingEntry s u) :
    NoUnregisteredNavDropAt ctx u := by
  intro s1 s2 nav hacc hnav
  have hsum := BackingRead.lifecycle_accrue_read_sum hw href hu hacc hnav
  obtain ⟨e, c, r, rfl⟩ := hu
  have hbSkim : BackingInv (skimState s (tokenOf s)) :=
    BackingShardWriteOff.backingInv_skimState hw.cdo hb
  have hbU : BackingInv (withJ (skimState s (tokenOf s)) e c r) :=
    BackingShardWriteOff.backingInv_withJ e c r hbSkim
  have hk : AddrKeep s (skimState s (tokenOf s)) :=
    keep_underlyingsTo s _ _ (natne hw.cdo.ne_tok)
  have htokEq : (withJ (skimState s (tokenOf s)) e c r).readAddrSlot IdleCDOCreditVault.token.slot =
      tokenOf s := by
    have h1 : (skimState s (tokenOf s)).readAddrSlot IdleCDOCreditVault.token.slot =
        s.readAddrSlot IdleCDOCreditVault.token.slot :=
      congrArg wordToAddress (hk.keys (.addr IdleCDOCreditVault.token.slot) trivial)
    rw [withJ_readAddrSlot, h1]
    exact hw.cdo.tok_eq
  have htokZ : tokenBalOf (withJ (skimState s (tokenOf s)) e c r) = 0 := by
    unfold tokenBalOf
    rw [htokEq, withJ_thisAddress, hk.this_eq, withJ_storageWords]
    rw [Pending.skim_cash_word hw.cdo hb]
    rfl
  have hstratEq : stratBalOf (withJ (skimState s (tokenOf s)) e c r) = stratBalOf s := by
    unfold stratBalOf
    have hst : (withJ (skimState s (tokenOf s)) e c r).readAddrSlot
        IdleCDOCreditVault.strategyToken.slot = s.readAddrSlot IdleCDOCreditVault.strategyToken.slot := by
      rw [withJ_readAddrSlot]
      exact congrArg wordToAddress (hk.keys (.addr IdleCDOCreditVault.strategyToken.slot) trivial)
    rw [hst, withJ_thisAddress, hk.this_eq, withJ_storageWords]
    have hsT : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strategyOf s := hw.cdo.stratTok_eq
    rw [hsT]
    have hfr := underlyingsTo_frame s (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot)
      (s.storageWords (.scoped (tokenOf s).toNat (.map 0 s.thisAddress)))
      (.scoped (strategyOf s).toNat (.map 101 s.thisAddress))
      (by simp [OwnAlias, natne hw.cdo.ne_strat.symm])
      (by simp [WfKey, StorageKey.isPlainNonSlot])
      (by simp)
    exact congrArg Core.Uint256.val hfr
  refine ⟨?_, ?_⟩
  · rw [htokZ, hstratEq] at hsum
    omega
  · have hbound := pendingNavBound_of_backing_arithmetic hbU.fees_le hbU.backing hsum
    simpa only [navAAOf, navBBOf, unclaimedFeesOf, pendingMgmtFeesOf,
      Price1.unclaimedFeesOf, Price1.pendingManagementFeesOf] using hbound

/-- Same A-P2 discharge after `writeSlot skipDefaultCheck.slot 1` (inside `updateAccounting`). -/
theorem forced_noUnregisteredNavDropAt_of_backing
    {ctx : Contracts.ExecutableCallContext} {s u : ContractState}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hb : BackingInv s) (hsb : stratBalOf s < 2 ^ 255)
    (hu : lifecycleAccountingEntry s u) :
    NoUnregisteredNavDropAt ctx (u.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1) := by
  intro s1 s2 nav hacc hnav
  obtain ⟨e, c, r, rfl⟩ := hu
  let U0 := withJ (skimState s (tokenOf s)) e c r
  let U1 := U0.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1
  have hk0 : AddrKeep s (skimState s (tokenOf s)) :=
    keep_underlyingsTo s _ _ (natne hw.cdo.ne_tok)
  have hk1 : AddrKeep s U1 :=
    (hk0.trans (keep_withJ _ e c r)).trans (AddrKeep.writeSlot U0 _ 1)
  have hw1 := hw.cdo.of_keep hk1
  have href1 := href_of_keep href hk1
  have hsum := BackingRead.accrue_read_sum hw1 href1 hacc hnav
  have hbSkim : BackingInv (skimState s (tokenOf s)) :=
    BackingShardWriteOff.backingInv_skimState hw.cdo hb
  have hb0 : BackingInv U0 := BackingShardWriteOff.backingInv_withJ e c r hbSkim
  have hb1 : BackingInv U1 := BackingShardAccountingProof.backingInv_writeSkip 1 hb0
  have htok1 : U1.readAddrSlot IdleCDOCreditVault.token.slot = tokenOf s := hw1.tok_eq
  have hst1 : U1.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strategyOf s := hw1.stratTok_eq
  have hst0 : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strategyOf s := hw.cdo.stratTok_eq
  have htokZ : tokenBalOf U1 = 0 := by
    unfold tokenBalOf
    rw [htok1, hk1.this_eq]
    simp only [U1, U0, ContractState.storageWords_writeSlot, withJ_storageWords]
    rw [Pending.skim_cash_word hw.cdo hb]
    rfl
  have hstratEq : stratBalOf U1 = stratBalOf s := by
    unfold stratBalOf
    rw [hst1, hk1.this_eq, hst0]
    simp only [U1, U0, ContractState.storageWords_writeSlot, withJ_storageWords]
    have hfr := underlyingsTo_frame s (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot)
      (s.storageWords (.scoped (tokenOf s).toNat (.map 0 s.thisAddress)))
      (.scoped (strategyOf s).toNat (.map 101 s.thisAddress))
      (by simp [OwnAlias, natne hw.cdo.ne_strat.symm])
      (by simp [WfKey, StorageKey.isPlainNonSlot])
      (by simp)
    exact congrArg Core.Uint256.val hfr
  refine ⟨?_, ?_⟩
  · rw [htokZ, hstratEq] at hsum
    omega
  · have hbound := pendingNavBound_of_backing_arithmetic hb1.fees_le hb1.backing hsum
    simpa only [navAAOf, navBBOf, unclaimedFeesOf, pendingMgmtFeesOf,
      Price1.unclaimedFeesOf, Price1.pendingManagementFeesOf] using hbound

/-- Complete public CDO lifecycle price step with **no** A-P2 hypothesis on any arm.
(As in `G5Price`, `depositDuringEpoch` is excluded by CE-4.) -/
inductive BackedLifecyclePriceStep : ContractState → ContractState → Prop where
  | depositAA {s t} {ctx : Contracts.ExecutableCallContext} {amount v}
      (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (keyring : s.readAddrSlot keyringSlot = zeroAddress)
      (call : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) :
      BackedLifecyclePriceStep s t
  | depositBB {s t} {ctx : Contracts.ExecutableCallContext} {amount v}
      (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (keyring : s.readAddrSlot keyringSlot = zeroAddress)
      (call : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) :
      BackedLifecyclePriceStep s t
  | startEpoch {s t} {ctx : Contracts.ExecutableCallContext}
      (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (call : IdleCDOEpochVariant.startEpoch ctx s = .success () t) :
      BackedLifecyclePriceStep s t
  | requestWithdraw {s t} {ctx : Contracts.ExecutableCallContext} {amount v} {tr : Address}
      (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (keyring : s.readAddrSlot keyringSlot = zeroAddress)
      (call : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
      BackedLifecyclePriceStep s t
  | updateAccounting {s t} {ctx : Contracts.ExecutableCallContext}
      (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (call : IdleCDOEpochVariant.updateAccounting ctx s = .success () t) :
      BackedLifecyclePriceStep s t
  | stopEpochWithDuration {s t} {apr interest duration loss : Uint256}
      (hloss : loss != 0)
      (call : (IdleCDOEpochVariant.stopEpochWithDuration Price1.ctx apr interest duration loss).run s =
        .success () t) :
      BackedLifecyclePriceStep s t
  | finalizeDefault {s t} {amount : Uint256} {source : Address}
      (call : (IdleCDOEpochVariant.finalizeDefault Price1.ctx amount source).run s =
        .success () t) :
      BackedLifecyclePriceStep s t

/-- Positive management-fee accrual at either a lifecycle accounting entry or a forced
`updateAccounting` entry (`skipDefaultCheck := 1`). -/
def backedManagementFeeAccrual (s : ContractState) : Prop :=
  lifecycleManagementFeeAccrual s ∨
    ∃ ctx u v, lifecycleAccountingEntry s u ∧
      IdleCDOCreditVault._accrueManagementFee ctx
        (u.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1) = .success () v ∧
      0 < (u.readSlot IdleCDOCreditVault.pendingManagementFees.slot).val +
        ((v.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
          (u.readSlot IdleCDOCreditVault.unclaimedFees.slot).val)

/-- Permitted AA price-reduction reasons for `BackedLifecyclePriceStep`. -/
def BackedLifecycleException (s t : ContractState) : Prop :=
  Price1Proof.registeredLossInSourceStep s t ∨
    Price1Proof.defaultFinalizationInSourceStep s t ∨
    backedManagementFeeAccrual s

private theorem updateAccounting_drop_of_backing {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext}
    (dom : BackedPriceDomain s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (call : IdleCDOEpochVariant.updateAccounting ctx s = .success () t)
    (drop : Price1.priceAAOf t < Price1.priceAAOf s) :
    backedManagementFeeAccrual s := by
  have gdom := dom.toG5PriceDomain
  let ⟨hi, _, _, hb, hsb⟩ := dom
  have hw := hi.deployment.cdo
  have h : (do
    IdleCDOEpochVariant._checkOnlyOwnerOrGuardian
    IdleCDOEpochVariant._skimDonatedAssets ctx
    IdleCDOEpochVariant._forceUpdateAccounting ctx) s = .success () t := by
    simpa only [IdleCDOEpochVariant.updateAccounting, IdleCDOEpochVariant._skimDonatedAssets,
      bind_assoc_c] using call
  peel auth s1 hauth
  have hs1 := Price1Proof.epoch_checkOnlyOwnerOrGuardian_inv hauth
  subst s1
  peel sk s2 hsk
  obtain ⟨ev, ca, re, rfl⟩ := (skim_success href hw hsk).exists'
  let u := withJ (skimState s (tokenOf s)) ev ca re
  have hentry : lifecycleAccountingEntry s u := ⟨ev, ca, re, rfl⟩
  unfold IdleCDOEpochVariant._forceUpdateAccounting at h
  peel was ss hread
  obtain ⟨-, hss⟩ := getStorage_inv hread
  rw [hss] at h
  peel w s3 hs3
  obtain rfl := setStorage_inv hs3
  peel shutdown a hacc
  have hprice : t.readSlot priceAASlot = a.readSlot priceAASlot := by
    split at h
    · obtain ⟨-, rfl⟩ := pure_success.mp h
      rfl
    · obtain rfl := setStorage_inv h
      rw [ContractState.readSlot_writeSlot_other]
      decide
  let u1 := u.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1
  have hbound : NoUnregisteredNavDropAt ctx u1 :=
    forced_noUnregisteredNavDropAt_of_backing hi.deployment href hb hsb hentry
  by_cases hf : ∃ v, IdleCDOCreditVault._accrueManagementFee ctx u1 = .success () v ∧
      0 < Price1.pendingManagementFeesOf u1 +
        (Price1.unclaimedFeesOf v - Price1.unclaimedFeesOf u1)
  · obtain ⟨v, ha, hp⟩ := hf
    right
    refine ⟨ctx, u, v, hentry, ha, ?_⟩
    simpa only [u1, Price1.pendingManagementFeesOf, Price1.unclaimedFeesOf,
      ContractState.readSlot_writeSlot_other _ (by decide : IdleCDOCreditVault.pendingManagementFees.slot ≠ IdleCDOEpochVariant.skipDefaultCheck.slot),
      ContractState.readSlot_writeSlot_other _ (by decide : IdleCDOCreditVault.unclaimedFees.slot ≠ IdleCDOEpochVariant.skipDefaultCheck.slot)] using hp
  · have hN : LifecycleNavBound ctx u1 := by
      intro v w nav ha hv
      obtain ⟨hr, hle⟩ := hbound v w nav ha hv
      have hz : ¬ 0 < Price1.pendingManagementFeesOf u1 +
          (Price1.unclaimedFeesOf v - Price1.unclaimedFeesOf u1) := fun hp => hf ⟨v, ha, hp⟩
      refine ⟨hr, ?_⟩
      unfold Price1.unclaimedFeesOf at hle hz
      omega
    obtain ⟨h0, h1, h2, h3⟩ := lifecycle_priceBounds hi gdom.2.2.1 gdom.2.2.2 hentry
    have h0' : 0 < (Price1Proof.supplyOf u1 (u1.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val := by
      simpa only [u1, Price1Proof.readAddrSlot_writeSlot',
        Price1Proof.supplyOf_writeSlot _ _ _ (by decide : IdleCDOEpochVariant.skipDefaultCheck.slot ≠ 2)] using h0
    have h1' : (u1.readSlot IdleCDOCreditVault.priceAA.slot).val *
        (Price1Proof.supplyOf u1 (u1.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val ≤
        (u1.readSlot IdleCDOCreditVault.lastNAVAA.slot).val * 10 ^ 18 := by
      simpa only [u1, Price1Proof.readAddrSlot_writeSlot',
        Price1Proof.supplyOf_writeSlot _ _ _ (by decide : IdleCDOEpochVariant.skipDefaultCheck.slot ≠ 2),
        ContractState.readSlot_writeSlot_other _ (by decide : IdleCDOCreditVault.priceAA.slot ≠ IdleCDOEpochVariant.skipDefaultCheck.slot),
        ContractState.readSlot_writeSlot_other _ (by decide : IdleCDOCreditVault.lastNAVAA.slot ≠ IdleCDOEpochVariant.skipDefaultCheck.slot)] using h1
    have h2' : (u1.readSlot IdleCDOCreditVault.fee.slot).val ≤ 100000 := by
      simpa only [u1, ContractState.readSlot_writeSlot_other _ (by decide : IdleCDOCreditVault.fee.slot ≠ IdleCDOEpochVariant.skipDefaultCheck.slot)] using h2
    have h3' : (u1.readSlot IdleCDOCreditVault.lastNAVBB.slot).val < 2 ^ 255 := by
      simpa only [u1, ContractState.readSlot_writeSlot_other _ (by decide : IdleCDOCreditVault.lastNAVBB.slot ≠ IdleCDOEpochVariant.skipDefaultCheck.slot)] using h3
    rcases Price1Proof.epochUpdateAccounting_priceAA_ge ctx u1 a shutdown hacc h0' h1' h2' h3' hN with
      hge | ⟨v, ha, hp⟩
    · have hv := (lifecycleAccountingEntry_priceView hi hentry).2.1 IdleCDOCreditVault.priceAA.slot
      have hpre1 : u1.readSlot IdleCDOCreditVault.priceAA.slot = s.readSlot IdleCDOCreditVault.priceAA.slot := by
        rw [ContractState.readSlot_writeSlot_other _ (by decide)]
        exact hv
      have hpre : Price1.priceAAOf u1 = Price1.priceAAOf s := congrArg Core.Uint256.val hpre1
      have hpost : Price1.priceAAOf t = Price1.priceAAOf a := congrArg Core.Uint256.val hprice
      change Price1.priceAAOf u1 ≤ Price1.priceAAOf a at hge
      omega
    · right
      refine ⟨ctx, u, v, hentry, ha, ?_⟩
      simpa only [u1,
        ContractState.readSlot_writeSlot_other _ (by decide : IdleCDOCreditVault.pendingManagementFees.slot ≠ IdleCDOEpochVariant.skipDefaultCheck.slot),
        ContractState.readSlot_writeSlot_other _ (by decide : IdleCDOCreditVault.unclaimedFees.slot ≠ IdleCDOEpochVariant.skipDefaultCheck.slot)] using hp

/-- Single-step backed `PRICE-1` over the full public lifecycle with **no** A-P2 hypothesis. -/
theorem price1_backed_lifecycle_step {s t : ContractState}
    (dom : BackedPriceDomain s) (step : BackedLifecyclePriceStep s t)
    (drop : Price1.priceAAOf t < Price1.priceAAOf s) :
    BackedLifecycleException s t := by
  have gdom := dom.toG5PriceDomain
  let ⟨hi, _, _, hb, hsb⟩ := dom
  cases step with
  | depositAA href hk call =>
    unfold IdleCDOEpochVariant.depositAA at call
    obtain ⟨tr, q, htr, call⟩ := bindM_success.mp call
    obtain ⟨hv, hq⟩ := getStorageAddr_inv htr
    obtain rfl := hq.symm
    obtain ⟨m, sm, hdep, ht⟩ := bindM_success.mp call
    obtain ⟨rfl, rfl⟩ := pure_success.mp ht
    have hne : s.thisAddress ≠ tr := by rw [hv]; exact hi.deployment.cdo.ne_aa
    obtain ⟨_, _, _, hz | ⟨e, c, r, b, u, ha, hp⟩⟩ :=
      epochDeposit_price_factors href hi.deployment.cdo hne hk hdep
    · subst hz
      have hj := (epochDeposit_success href hi.deployment.cdo hne hk hdep).2.2
      have hp : sm.readSlot priceAASlot = s.readSlot priceAASlot := by
        rw [readSlot_eq_sw, hj.sw]
        simp only [epochDepositState, beq_self_eq_true, ↓reduceIte]
        exact (lifecycleAccountingEntry_priceView hi ⟨[], [], [], rfl⟩).2.1 _
      have he : Price1.priceAAOf sm = Price1.priceAAOf s := congrArg Core.Uint256.val hp
      omega
    · have entry : lifecycleAccountingEntry s (withJ (skimState s (tokenOf s)) e c r) := ⟨e, c, r, rfl⟩
      exact Or.inr (Or.inr (Or.inl (lifecycle_accounting_drop_of_pending_bound gdom entry
        (lifecycle_noUnregisteredNavDropAt_of_backing hi.deployment href hb hsb entry) ha hp drop)))
  | depositBB href hk call =>
    obtain ⟨_, _, _, hj⟩ := epochDepositBB_success href hi.deployment.cdo hk call
    unfold IdleCDOEpochVariant.depositBB at call
    obtain ⟨en, s1, hen, call⟩ := bindM_success.mp call
    obtain ⟨_, hs1⟩ := getStorage_inv hen
    obtain rfl := hs1.symm
    obtain ⟨guard, s2, hg, call⟩ := bindM_success.mp call
    unfold IdleCDOEpochVariant._checkNotAuthorized at hg
    have hne0 : ¬ (en == 0) = true := by
      intro hz; rw [if_pos hz] at hg; exact revertCustomError_not_success hg
    rw [if_neg hne0] at hg
    obtain ⟨-, rfl⟩ := pure_success.mp hg
    obtain ⟨tr, s3, htr, call⟩ := bindM_success.mp call
    obtain ⟨hv, hs3⟩ := getStorageAddr_inv htr
    obtain rfl := hs3.symm
    obtain ⟨v, sm, hc, call⟩ := bindM_success.mp call
    obtain ⟨rfl, rfl⟩ := pure_success.mp call
    have hne : s.thisAddress ≠ tr := by rw [hv]; exact hi.deployment.cdo.ne_bb
    obtain ⟨_, _, _, hz | ⟨e, c, r, b, u, ha, hp⟩⟩ :=
      epochDeposit_price_factors href hi.deployment.cdo hne hk hc
    · subst hz
      have hp : sm.readSlot priceAASlot = s.readSlot priceAASlot := by
        rw [readSlot_eq_sw, hj.sw]
        simp only [epochDepositState, beq_self_eq_true, ↓reduceIte]
        exact (lifecycleAccountingEntry_priceView hi ⟨[], [], [], rfl⟩).2.1 _
      have he : Price1.priceAAOf sm = Price1.priceAAOf s := congrArg Core.Uint256.val hp
      omega
    · have entry : lifecycleAccountingEntry s (withJ (skimState s (tokenOf s)) e c r) := ⟨e, c, r, rfl⟩
      exact Or.inr (Or.inr (Or.inl (lifecycle_accounting_drop_of_pending_bound gdom entry
        (lifecycle_noUnregisteredNavDropAt_of_backing hi.deployment href hb hsb entry) ha hp drop)))
  | startEpoch href call =>
    exact Or.inr (Or.inr (Or.inl (startEpoch_drop_of_pending_bound gdom href
      (fun u hu => lifecycle_noUnregisteredNavDropAt_of_backing hi.deployment href hb hsb hu)
      call drop)))
  | requestWithdraw href hk call =>
    obtain ⟨e, c, r, b, u, ha, hp⟩ := cdo_requestWithdraw_price_factors href hi.deployment.cdo hk call
    have entry : lifecycleAccountingEntry s (withJ (skimState s (tokenOf s)) e c r) := ⟨e, c, r, rfl⟩
    exact Or.inr (Or.inr (Or.inl (lifecycle_accounting_drop_of_pending_bound gdom entry
      (lifecycle_noUnregisteredNavDropAt_of_backing hi.deployment href hb hsb entry) ha hp drop)))
  | updateAccounting href call =>
    exact Or.inr (Or.inr (updateAccounting_drop_of_backing dom href call drop))
  | stopEpochWithDuration hloss call =>
    exact Or.inl ⟨_, _, _, _, hloss, call⟩
  | finalizeDefault call =>
    exact Or.inr (Or.inl ⟨_, _, call⟩)

/-- Finite episode of `BackedLifecyclePriceStep`s where every pre-state satisfies
`BackedPriceDomain` (no per-step A-P2 `NoUnregisteredNavDrop` hypothesis). -/
inductive BackedPriceEpisode : ContractState → ContractState → Prop where
  | nil (s : ContractState) : BackedPriceEpisode s s
  | cons {s u t : ContractState} (dom : BackedPriceDomain s) (step : BackedLifecyclePriceStep s u)
      (tail : BackedPriceEpisode u t) : BackedPriceEpisode s t

/-- Some step in a `BackedPriceEpisode` is a registered loss, default finalization, or
positive management-fee accrual. -/
inductive BackedLifecycleExceptionInEpisode : ContractState → ContractState → Prop where
  | here {s u t : ContractState} (step : BackedLifecyclePriceStep s u)
      (exc : BackedLifecycleException s u) (tail : BackedPriceEpisode u t) :
      BackedLifecycleExceptionInEpisode s t
  | later {s u t : ContractState} (step : BackedLifecyclePriceStep s u)
      (tail : BackedLifecycleExceptionInEpisode u t) :
      BackedLifecycleExceptionInEpisode s t

/-- **`PRICE-1` (backed full lifecycle, no A-P2 premise)**: across any finite episode of
public CDO lifecycle steps whose pre-states satisfy `BackedPriceDomain` (`InvFacts`,
initialized positive AA price, nonempty AA, `BackingInv`, and `stratBalOf < 2^255`),
a strict drop in the saved AA price is explained by a registered loss, default finalization,
or positive management-fee accrual. -/
theorem price1_backed_lifecycle_episode {s t : ContractState}
    (h : BackedPriceEpisode s t) (drop : Price1.priceAAOf t < Price1.priceAAOf s) :
    BackedLifecycleExceptionInEpisode s t := by
  induction h with
  | nil => exact absurd drop (Nat.lt_irrefl _)
  | @cons s u t dom step tail ih =>
    by_cases hu : Price1.priceAAOf u < Price1.priceAAOf s
    · exact .here step (price1_backed_lifecycle_step dom step hu) tail
    · exact .later step (ih (by omega))

/-! ## 3. Joint non-vacuity witness -/

theorem witness_backingInv : BackingInv LifecycleWitness.before := by
  refine ⟨by decide +kernel, by decide +kernel, ⟨?_, ?_⟩, by decide +kernel, by decide +kernel⟩
  · intro hz; exact absurd hz (by decide +kernel)
  · intro _; decide +kernel

theorem witness_backed_domain : BackedPriceDomain LifecycleWitness.before :=
  ⟨LifecycleWitness.domain.1, LifecycleWitness.domain.2.1, LifecycleWitness.domain.2.2.1,
   witness_backingInv, by decide +kernel⟩

/-- Joint non-vacuity witness for `price1_backed_lifecycle_episode`: a concrete state
satisfying `BackedPriceDomain` takes a real generated `depositAA` step forming a one-step
`BackedPriceEpisode`. -/
theorem price1_backed_lifecycle_witness :
    ∃ s t v,
      BackedPriceDomain s ∧
      IdleCDOEpochVariant.depositAA LifecycleWitness.ctx 1000000 s = .success v t ∧
      BackedLifecyclePriceStep s t ∧ BackedPriceEpisode s t := by
  obtain ⟨t, v, -, -, call, -, -⟩ := LifecycleWitness.depositAA_nonvacuous
  have st : BackedLifecyclePriceStep LifecycleWitness.before t :=
    .depositAA LifecycleWitness.refines (by decide +kernel) call
  exact ⟨LifecycleWitness.before, t, v, witness_backed_domain, call, st,
    .cons witness_backed_domain st (.nil t)⟩

end ParetoCreditVault.Audit.Verity.Source.BackingAll
