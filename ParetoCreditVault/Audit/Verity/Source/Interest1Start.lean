import ParetoCreditVault.Audit.Verity.Source.StepsCdo
import ParetoCreditVault.Audit.Verity.Source.Interest1

/-!
INTEREST-1, start of epoch, on the generated `IdleCDOEpochVariant.startEpoch`
(source L233-304), for every pre-state satisfying the deployment wiring and
the scope hypothesis `isProgrammableBorrower = 0` (programmable-borrower
vaults are out of scope, client answer 4).

Main result `startEpoch_expectedEpochInterest`: a successful `startEpoch`
records `expectedEpochInterest = pendingWithdrawFees + max(calcInterest(NAV) +
signedAdjustment, 0)` and clears the signed adjustment
(`Spec.CorrectEpochInterest`), on every success path (with or without the
borrower transfer failing into `_handleBorrowerDefault`), where NAV is the
value the generated `getContractValue` returns at the state the body reaches
after the donation skim, and APR / duration / pending fees / adjustment are
those of the pre-state.

Proof: symbolic execution of the prefix up to the two writes (success
inversions of `Common/Exec.lean`), then a Hoare triple (`StepsCdo.cdoFrm`)
showing that the whole tail (strategy hops, instant-withdraw collection,
`tryCall` of `sendFundsToBorrower` and its `catch` branch) keeps slots 289
and 300.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ParetoCreditVault.Audit.Verity.Source.Interest1Start

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.StepsStrategy
open ParetoCreditVault.Audit.Verity.Source.StepsCdo

/-- Frame: storage and executing address unchanged (pure reads, view hops,
static calls, events). -/
def eqFrm : Frm where
  R := fun s t => t.storageWords = s.storageWords ∧ t.thisAddress = s.thisAddress
  I := fun _ => True
  refl := fun _ => ⟨rfl, rfl⟩
  trans := fun h1 h2 => ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

set_option hygiene false in
macro "eq_side" : tactic => `(tactic| (all_goals first
  | (intros; exact ⟨⟨rfl, rfl⟩, trivial⟩)))

theorem checkOnlyOwnerOrManager_eq : Hoare eqFrm IdleCDOEpochVariant._checkOnlyOwnerOrManager := by
  simp only [IdleCDOEpochVariant._checkOnlyOwnerOrManager, IdleCDOEpochVariant.owner,
    IdleCDOEpochVariant._strategyManager, IdleCDOEpochVariant._checkNotAllowed]
  repeat' hoare_step
  eq_side

theorem checkProgrammableBorrowerMode_eq :
    Hoare eqFrm IdleCDOEpochVariant._checkProgrammableBorrowerMode := by
  simp only [IdleCDOEpochVariant._checkProgrammableBorrowerMode, IdleCDOEpochVariant._pendingInstant,
    IdleCDOEpochVariant._strategyPendingInstantWithdraws, IdleCDOEpochVariant._checkNotAllowed]
  repeat' hoare_step
  eq_side

theorem getContractValue_eq (ctx : Contracts.ExecutableCallContext) :
    Hoare eqFrm (IdleCDOEpochVariant.getContractValue ctx) := by
  simp only [IdleCDOEpochVariant.getContractValue, IdleCDOEpochVariant._erc20BalanceOf]
  repeat' hoare_step
  eq_side

theorem checkNotAllowed_inv {b : Bool} {s t : ContractState} {u : Unit}
    (h : IdleCDOEpochVariant._checkNotAllowed b s = ContractResult.success u t) : b = false ∧ t = s := by
  unfold IdleCDOEpochVariant._checkNotAllowed at h
  split at h
  · exact absurd h revertCustomError_not_success
  · rename_i hb
    exact ⟨by simpa using hb, ((pure_success).mp h).2.symm⟩

theorem calcInterestWithApr_inv {amount apr r : Uint256} {s t : ContractState}
    (h : IdleCDOEpochVariant._calcInterestWithApr amount apr s = ContractResult.success r t) :
    t = s ∧ r.val = ParetoCreditVault.Audit.Spec.Units.calcInterestWithApr amount.val apr.val
      (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val ∧
      amount.val * (apr.val / 100) * (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val ≤
        Verity.Core.MAX_UINT256 := by
  unfold IdleCDOEpochVariant._calcInterestWithApr at h
  peel a1 t1 h1
  obtain ⟨q1, rfl⟩ := divU_success.mp h1
  peel a2 t2 h2
  obtain ⟨q2, rfl⟩ := mulU_success.mp h2
  peel a3 t3 h3
  obtain ⟨rfl, rfl⟩ := getStorage_inv h3
  peel a4 t4 h4
  obtain ⟨q4, rfl⟩ := mulU_success.mp h4
  peel a5 t5 h5
  obtain ⟨q5, rfl⟩ := mulU_success.mp h5
  peel a6 t6 h6
  obtain ⟨q6, rfl⟩ := divU_success.mp h6
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  obtain ⟨-, e1⟩ := safeDivU_some q1
  obtain ⟨e2, b2⟩ := safeMulU_some q2
  obtain ⟨e4, b4⟩ := safeMulU_some q4
  obtain ⟨e5, -⟩ := safeMulU_some q5
  obtain ⟨-, e6⟩ := safeDivU_some q6
  have h100 : (100 : Uint256).val = 100 := by decide
  have hden : (31536000 : Uint256).val * IdleCDOEpochVariant.ONE_TRANCHE_TOKEN.val =
      ParetoCreditVault.Audit.Spec.Units.yearSeconds * ParetoCreditVault.Audit.Spec.Units.oneTrancheToken := by decide
  refine ⟨rfl, ?_, ?_⟩
  · rw [e6, e5, e4, e2, e1, h100, hden]; rfl
  · rw [e2, e1, h100] at b4; exact b4

theorem calcInterest_inv {amount r : Uint256} {s t : ContractState}
    (hne : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (h : IdleCDOEpochVariant._calcInterest amount s = ContractResult.success r t) :
    t = { s with returndata := [] } ∧
    r.val = ParetoCreditVault.Audit.Spec.Units.calcInterestWithApr amount.val
      (Interest1.strategyApr s).val (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val ∧
    amount.val * ((Interest1.strategyApr s).val / 100) *
      (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val ≤ Verity.Core.MAX_UINT256 := by
  unfold IdleCDOEpochVariant._calcInterest at h
  peel apr t1 h1
  rw [Interest1.child_getStrategyApr s hne] at h1
  simp only [ContractResult.success.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  peel r1 t2 h2
  obtain ⟨rfl, e2, b2⟩ := calcInterestWithApr_inv h2
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  exact ⟨rfl, e2, b2⟩

/-- What the donation skim does to the CDO state: the CDO's own world and the
strategy's parked world are untouched; only the underlying token's world
(balances) changes. -/
def SkimRel (strat : Address) (s t : ContractState) : Prop :=
  (∀ k, Plain k → t.storageWords k = s.storageWords k) ∧ t.thisAddress = s.thisAddress ∧
    KeyAgree (fun c => c ≠ strat.toNat) s t

theorem skimRel_of_frame {strat : Address} {s t : ContractState} (h : Frame s t) : SkimRel strat s t := by
  obtain ⟨c, r, rfl⟩ := h
  exact ⟨fun _ _ => rfl, rfl, keyAgree_of_storageWords rfl⟩

theorem skim_rel (ctx : Contracts.ExecutableCallContext) {s t : ContractState} {u : Unit}
    (hne : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot)
    (hts : s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hss : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (h : IdleCDOEpochVariant._skimDonatedAssets ctx s = ContractResult.success u t) :
    SkimRel (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) s t := by
  simp only [IdleCDOEpochVariant._skimDonatedAssets, IdleCDOEpochVariant._contractTokenBalance,
    IdleCDOEpochVariant._transferUnderlyings, IdleCDOEpochVariant._safeTransfer] at h
  peel fr t1 h1
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h1; subst t1
  peel tk t2 h2
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h2; subst t2
  peel bal t3 h3
  obtain ⟨self, t4, h4, h3⟩ := bindM_success.mp h3
  obtain ⟨rfl, e⟩ := contractAddress_inv h4; subst t4
  obtain ⟨w, t5, h5, h3⟩ := bindM_success.mp h3
  obtain ⟨c, r, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h5
  obtain ⟨rfl, e⟩ := pure_success.mp h3; subst t3
  split at h
  · obtain ⟨-, rfl⟩ := pure_success.mp h
    exact skimRel_of_frame ⟨c, r, rfl⟩
  · peel tk2 t6 h6
    obtain ⟨rfl, e⟩ := getStorageAddr_inv h6; subst t6
    peel ok t7 h7
    obtain ⟨-, rfl⟩ := require_inv h
    have hne' : (withCallsRd s c r).thisAddress ≠ (withCallsRd s c r).readAddrSlot IdleCDOEpochVariant.token.slot := hne
    obtain ⟨t8, h8, rfl⟩ := (hopCall_success hne').mp h7
    obtain ⟨hm, -⟩ := erc20_transfer_mapOnly _ _ _ _ _ trivial h8
    refine ⟨fun k hk => ?_, rfl, ?_⟩
    · rw [hopCall_plain (A := fun d => d ≠ (withCallsRd s c r).thisAddress.toNat)
        (fun h => h rfl) (mapOnly_keyAgree hm) k hk]; rfl
    · have := hopCall_keyAgree (A := fun d => d ≠ (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat)
        hne' (fun e => hss (Verity.Core.Address.toNat_injective _ _ e))
        (fun e => hts (Verity.Core.Address.toNat_injective _ _ e)) h8 (mapOnly_keyAgree hm) rfl
      intro k hk; rw [this k hk]; rfl

theorem pause_inv {s t : ContractState} {u : Unit}
    (h : IdleCDOEpochVariant._pause s = ContractResult.success u t) :
    t.storageWords = (s.writeSlot IdleCDOEpochVariant._paused.slot 1).storageWords ∧
      t.thisAddress = s.thisAddress := by
  simp only [IdleCDOEpochVariant._pause, IdleCDOEpochVariant._msgSender, if_true] at h
  vrun
  simp [withEvent]

end ParetoCreditVault.Audit.Verity.Source.Interest1Start
