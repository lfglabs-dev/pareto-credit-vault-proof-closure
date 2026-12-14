import ParetoCreditVault.Audit.Verity.Source.StepsCdo
import ParetoCreditVault.Audit.Verity.Source.Interest1
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochDeposit
import ParetoCreditVault.Audit.Verity.Source.Steps.StopEpoch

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
after the donation skim and the opening `_updateAccounting` (`startPrelude`),
and APR / duration / pending fees / adjustment are those of the pre-state
(none of them is written by the skim or the accounting step).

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
open ParetoCreditVault.Audit.Verity.Source.Steps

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

theorem readAddrSlot_of_words {t u : ContractState} (h : t.storageWords = u.storageWords) (n : Nat) :
    t.readAddrSlot n = u.readAddrSlot n := by
  show wordToAddress _ = wordToAddress _; rw [h]

theorem calc_lt (a b d : Nat) (h : a * (b / 100) * d ≤ Verity.Core.MAX_UINT256) :
    ParetoCreditVault.Audit.Spec.Units.calcInterestWithApr a b d < 2 ^ 255 := by
  unfold ParetoCreditVault.Audit.Spec.Units.calcInterestWithApr
  have hy : ParetoCreditVault.Audit.Spec.Units.yearSeconds * ParetoCreditVault.Audit.Spec.Units.oneTrancheToken
      = 31536000000000000000000000 := by decide
  rw [hy]
  have hm : Verity.Core.MAX_UINT256 / 31536000000000000000000000 < 2 ^ 255 := by decide
  exact Nat.lt_of_le_of_lt (Nat.div_le_div_right h) hm

/-- The state `startEpoch` reaches after its opening `_skimDonatedAssets` and
`_updateAccounting` (journal fields aside), at the pre-state's wiring. -/
def startPrelude (s : ContractState) : ContractState :=
  epochPrelude s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) (s.readAddrSlot IdleCDOEpochVariant.token.slot)

/-- The state at which `startEpoch` observes the NAV: it differs from
`startPrelude s` (the pre-state after the donation skim and the opening
`_updateAccounting`) only in the four flags written before the read
(`isEpochRunning`, `_paused`, the two withdraw-request flags) and the
opening-unclaimed-fees snapshot, which records the post-accounting
`unclaimedFees`. Address slots and the executing address are the pre-state's. -/
structure StartNavState (s u : ContractState) : Prop where
  this_eq : u.thisAddress = s.thisAddress
  addr_eq : ∀ n, u.readAddrSlot n = s.readAddrSlot n
  opening_fees : u.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot =
    (startPrelude s).readSlot IdleCDOEpochVariant.unclaimedFees.slot
  slot_eq : ∀ n, n ≠ IdleCDOEpochVariant.isEpochRunning.slot → n ≠ IdleCDOEpochVariant._paused.slot →
    n ≠ IdleCDOEpochVariant.allowAAWithdrawRequest.slot → n ≠ IdleCDOEpochVariant.allowBBWithdrawRequest.slot →
    n ≠ IdleCDOEpochVariant.openingUnclaimedFees.slot →
    u.readSlot n = (startPrelude s).readSlot n
  strategy_world : KeyAgree (fun c => c ≠ (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat) (startPrelude s) u

/-- `startPrelude s` is exactly the approved reference state `epochPrelude s strat tok`
at the CDO's wiring. -/
theorem startPrelude_eq {strat tok aa bb : Address} {s : ContractState}
    (hw : CdoWired strat tok aa bb s) : startPrelude s = epochPrelude s strat tok := by
  show epochPrelude s (s.readAddrSlot 212) (s.readAddrSlot 207) = _
  rw [hw.strat_eq, hw.tok_eq]

theorem prelude_slot {strat tok aa bb : Address} {s : ContractState}
    (hw : CdoWired strat tok aa bb s) (n : Nat) (hn : ¬ AccW (.slot n)) :
    (epochPrelude s strat tok).readSlot n = s.readSlot n :=
  prelude_frame hw (.slot n) (by simp [OwnAlias]) (by simp [WfKey]) hn (by simp [SkimW])

theorem startEpoch_accounted_snapshot {ctx : Contracts.ExecutableCallContext} {s t : ContractState}
    (h : IdleCDOEpochVariant.startEpoch ctx s = .success () t) :
    ∃ pre skimmed accounted ok u nav u',
      IdleCDOEpochVariant._skimDonatedAssets ctx pre = .success () skimmed ∧
      IdleCDOEpochVariant._updateAccounting ctx skimmed = .success ok accounted ∧
      IdleCDOEpochVariant.getContractValue ctx u = .success nav u' ∧
      u.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot =
        accounted.readSlot IdleCDOEpochVariant.unclaimedFees.slot := by
  unfold IdleCDOEpochVariant.startEpoch at h
  peel owner s1 howner
  peel duration s2 hduration
  peel defaulted s3 hdefaulted
  split at h
  · peel a s4 ha
    exact absurd ha revertCustomError_not_success
  peel now s4 hnow
  peel endDate s5 hend
  peel buffer s6 hbuffer
  peel bufferEnd s7 hsum
  peel allowed s8 hallowed
  repeat peelu
  peel mode pre hmode
  peel skim skimmed hskim
  cases skim
  peel ok accounted hacc
  peel fees a hfees
  obtain ⟨rfl, hfa⟩ := getStorage_inv hfees
  subst a
  peel snapshot b hsnap
  obtain rfl := setStorage_inv hsnap
  peel running c hrun
  obtain rfl := setStorage_inv hrun
  peel paused d hpause
  obtain ⟨hw, -⟩ := pause_inv hpause
  peel aa e haa
  obtain rfl := setStorage_inv haa
  peel bb f hbb
  obtain rfl := setStorage_inv hbb
  peel strat u hstrat
  obtain ⟨-, rfl⟩ := getStorageAddr_inv hstrat
  peel nav u' hnav
  refine ⟨_, _, _, _, _, _, _, hskim, hacc, hnav, ?_⟩
  rw [ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide)]
  change d.storageWords (.slot _) = _
  rw [hw]
  change (((accounted.writeSlot _ _).writeSlot _ _).writeSlot _ _).readSlot
    IdleCDOEpochVariant.openingUnclaimedFees.slot = _
  rw [ContractState.readSlot_writeSlot_other _ (by decide),
    ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_same]

theorem startNavState_latestHarvestBlock {s u : ContractState} (hu : StartNavState s u) :
    u.readSlot IdleCDOEpochVariant.latestHarvestBlock.slot =
      (startPrelude s).readSlot IdleCDOEpochVariant.latestHarvestBlock.slot :=
  hu.slot_eq _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem availableInterest_inv {gross r : Uint256} {s t : ContractState}
    (h : IdleCDOEpochVariant._availableInterest gross s = ContractResult.success r t) :
    t = s ∧ ∃ adjd : Verity.Core.Int256,
      Verity.Core.Int256.safeAdd (toInt256 gross)
        (toInt256 (s.readSlot IdleCDOEpochVariant.interestForOverUnderPerformance.slot)) = some adjd ∧
      ((adjd > toInt256 0 ∧ r = toUint256 adjd) ∨ (¬ adjd > toInt256 0 ∧ r = 0)) := by
  unfold IdleCDOEpochVariant._availableInterest at h
  peel adjw s1 h1
  obtain ⟨rfl, e⟩ := getStorage_inv h1; subst s1
  peel adj s1b h1b
  obtain ⟨rfl, rfl⟩ := pure_success.mp h1b
  peel adjd s2 h2
  obtain ⟨hadj, e⟩ := addI_success.mp h2; subst s2
  split at h
  · rename_i hgt
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    exact ⟨rfl, adjd, hadj, Or.inl ⟨hgt, rfl⟩⟩
  · rename_i hle
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    exact ⟨rfl, adjd, hadj, Or.inr ⟨hle, rfl⟩⟩

private theorem cdo_hop_strategy_slot {strat tok a : Address} {keep : Nat → Prop} {α : Type} {body : Contract α}
    (hb : ∀ x, Hoare (StepsStrategy.stratFrm x) body)
    (ha : ∃ s, (StepsCdo.cdoFrm strat tok keep).I s ∧ a = s.readAddrSlot StepsCdo.strategySlot) :
    Hoare (StepsCdo.cdoFrm strat tok keep) (Contract.hopCall a body) := by
  obtain ⟨s0, hI0, rfl⟩ := ha
  rw [hI0.strat_eq]
  exact StepsCdo.cdo_hop_strategy hb

set_option maxHeartbeats 8000000 in
/-- INTEREST-1 (start): on every successful run of the generated `startEpoch`
(any call context, any pre-state with the deployment wiring below and
`isProgrammableBorrower = 0`), the recorded `expectedEpochInterest` is
`pendingWithdrawFees + max(calcInterest(NAV) + adjustment, 0)` and the signed
adjustment is cleared (`Spec.CorrectEpochInterest`). NAV is the value the
generated `getContractValue` returns at the state `u` at which the body reads
it (`StartNavState`: `startPrelude s`, i.e. the pre-state after the skim of
donated underlying and the opening `_updateAccounting`, up to four flag slots
and the exact post-accounting fee snapshot); APR is the strategy's `lastApr`, duration / pending fees /
adjustment are the pre-state's. Covers every success path of the tail,
including the `tryCall` catch branch (`_handleBorrowerDefault`). -/
theorem startEpoch_expectedEpochInterest (s s' : ContractState) (ctx : Contracts.ExecutableCallContext)
    (hne_s : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hne_t : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot)
    (hts : s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hw : StratWired s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot))
    {strat tok aa bb : Address} (href : RefinesPareto ctx s.thisAddress strat tok)
    (hwS : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.startEpoch ctx s = ContractResult.success () s') :
    ∃ u nav u', StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue ctx u = ContractResult.success nav u' ∧
      ParetoCreditVault.Audit.Spec.CorrectEpochInterest
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val (Interest1.strategyApr s).val
        (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val (Interest1.adjustmentOf s)
        (s'.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val (Interest1.adjustmentOf s') := by
  have hsE := hwS.strat_eq
  have htE := hwS.tok_eq
  subst hsE htE
  simp only [IdleCDOEpochVariant.startEpoch] at h
  peel u1 s1 h1
  cases u1
  obtain ⟨rd, rfl⟩ := stopEpoch_authorize_state _ _ h1
  peel ed s2 h2
  obtain ⟨rfl, e⟩ := getStorage_inv h2; subst s2
  peel df s3 h3
  obtain ⟨rfl, e⟩ := getStorage_inv h3; subst s3
  split at h
  · peel u s4 h4
    exact absurd h4 revertCustomError_not_success
  peel now s4 h4
  obtain ⟨rfl, e⟩ := blockTimestamp_inv h4; subst s4
  peel ee s5 h5
  obtain ⟨rfl, e⟩ := getStorage_inv h5; subst s5
  peel bp s6 h6
  obtain ⟨rfl, e⟩ := getStorage_inv h6; subst s6
  peel be s7 h7
  obtain ⟨hbe, e⟩ := addU_success.mp h7; subst s7
  peel u2 s8 h8
  obtain ⟨hna, e⟩ := checkNotAllowed_inv h8; subst s8
  repeat peelu
  peel u3 s9 h9
  rw [stopEpoch_mode_success { s with returndata := rd } hpb] at h9
  simp only [ContractResult.success.injEq] at h9
  obtain ⟨-, rfl⟩ := h9
  peel u4 s10 h10
  have hJs := skim_success (s := withJ s s.events s.calls rd) href
    (hwS.withJ' (e := s.events) (c := s.calls) (r := rd)) h10
  rw [skimState_withJ] at hJs
  obtain ⟨e0, c0, r0, rfl⟩ := hJs.of_withJ.exists'
  have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := fun e =>
    hwS.ne_tok (Verity.Core.Address.toNat_injective _ _ e)
  have hkS : AddrKeep s (skimState s (s.readAddrSlot IdleCDOEpochVariant.token.slot)) :=
    keep_underlyingsTo s _ _ hAB
  have hw1 := (hwS.of_keep hkS).withJ' (e := e0) (c := c0) (r := r0)
  peel acc sA hacc
  obtain ⟨-, -, hJu⟩ := epochUpdateAccounting_success (cdo := s.thisAddress) href hw1.ne_strat hw1.ne_tok
    hw1.strat_ne_tok hw1.stratTok_eq hw1.tok_eq hacc
  rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hJu
  obtain ⟨e1, c1, r1, rfl⟩ := hJu.of_withJ.exists'
  have hkU : AddrKeep s (startPrelude s) := epochPrelude_keep hwS
  have hPs : ∀ n, ¬ AccW (.slot n) → (startPrelude s).readSlot n = s.readSlot n :=
    fun n hn => prelude_slot hwS n hn
  peel openingFees so0 ho0
  obtain ⟨hopening, ho0state⟩ := getStorage_inv ho0
  subst so0
  peel openingWrite so1 ho1
  have ho1state := setStorage_inv ho1
  subst so1
  peel u5 s11 h11
  have e11 := setStorage_inv h11; subst s11
  peel u6 s12 h12
  obtain ⟨e12w, e12t⟩ := pause_inv h12
  have hopening12 : s12.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot =
      (startPrelude s).readSlot IdleCDOEpochVariant.unclaimedFees.slot := by
    unfold ContractState.readSlot ContractState.storage
    rw [e12w]
    simp only [ContractState.writeSlot]
    simp only [show (StorageKey.slot IdleCDOEpochVariant.openingUnclaimedFees.slot ==
      StorageKey.slot IdleCDOEpochVariant._paused.slot) = false by decide,
      show (StorageKey.slot IdleCDOEpochVariant.openingUnclaimedFees.slot ==
      StorageKey.slot IdleCDOEpochVariant.isEpochRunning.slot) = false by decide,
      Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
    rw [hopening]
    rfl
  peel u7 s13 h13
  have e13 := setStorage_inv h13; subst s13
  peel u8 s14 h14
  have e14 := setStorage_inv h14; subst s14
  peel st s15 h15
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h15; subst s15
  peel cv s16 h16
  have h16' := h16
  obtain ⟨⟨e16w, e16t⟩, -⟩ := Hoare.apply' (getContractValue_eq ctx) trivial h16
  have w16 : ∀ k, k ≠ .slot IdleCDOEpochVariant.isEpochRunning.slot → k ≠ .slot IdleCDOEpochVariant._paused.slot → k ≠ .slot IdleCDOEpochVariant.allowAAWithdrawRequest.slot → k ≠ .slot IdleCDOEpochVariant.allowBBWithdrawRequest.slot → k ≠ .slot IdleCDOEpochVariant.openingUnclaimedFees.slot →
      s16.storageWords k = (startPrelude s).storageWords k := by
    intro k k1 k2 k3 k4 k5
    rw [e16w]
    simp only [ContractState.writeSlot]
    rw [if_neg (by simpa using k4), if_neg (by simpa using k3), e12w]
    simp only [ContractState.writeSlot]
    rw [if_neg (by simpa using k2), if_neg (by simpa using k1), if_neg (by simpa using k5)]
    rfl
  have a16 : ∀ n, s16.readAddrSlot n = s.readAddrSlot n := fun n => by
    show wordToAddress _ = wordToAddress _
    rw [w16 (.addr n) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact congrArg wordToAddress (hkU.keys (.addr n) trivial)
  have t16 : s16.thisAddress = s.thisAddress := by
    rw [e16t]; show s12.thisAddress = _; rw [e12t]; exact hkU.this_eq
  clear h2 h3 h4 h5 h6 h7 h8 h11 h12 h13 h14 h15
  peel ai s17 h17
  obtain ⟨e17, hai, hbound⟩ := calcInterest_inv (by rw [a16, t16]; exact hne_s) h17
  subst s17
  have apr16 : Interest1.strategyApr s16 = Interest1.strategyApr s := by
    unfold Interest1.strategyApr Interest1.strategySlot
    rw [a16, w16 _ (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact prelude_frame hwS _ (by simp only [OwnAlias]; exact fun e => hne_s (Verity.Core.Address.toNat_injective _ _ e).symm)
      (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])
  have r16 : ∀ n, n ≠ IdleCDOEpochVariant.isEpochRunning.slot → n ≠ IdleCDOEpochVariant._paused.slot →
      n ≠ IdleCDOEpochVariant.allowAAWithdrawRequest.slot → n ≠ IdleCDOEpochVariant.allowBBWithdrawRequest.slot →
      n ≠ IdleCDOEpochVariant.openingUnclaimedFees.slot →
      s16.readSlot n = (startPrelude s).readSlot n := fun n n1 n2 n3 n4 n5 =>
    w16 (.slot n) (by simpa using n1) (by simpa using n2) (by simpa using n3) (by simpa using n4) (by simpa using n5)
  have q16 : ∀ n, n ≠ IdleCDOEpochVariant.isEpochRunning.slot → n ≠ IdleCDOEpochVariant._paused.slot →
      n ≠ IdleCDOEpochVariant.allowAAWithdrawRequest.slot → n ≠ IdleCDOEpochVariant.allowBBWithdrawRequest.slot →
      n ≠ IdleCDOEpochVariant.openingUnclaimedFees.slot → ¬ AccW (.slot n) →
      s16.readSlot n = s.readSlot n := fun n n1 n2 n3 n4 n5 n6 =>
    (r16 n n1 n2 n3 n4 n5).trans (hPs n n6)
  rw [apr16, q16 _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [AccW, StorageKey.slot.injEq, not_or]; decide)] at hai hbound
  peel available s19 h19
  obtain ⟨e19, adjd, hadj, hcl⟩ := availableInterest_inv h19
  subst s19
  peel pf s20 h20
  obtain ⟨rfl, e⟩ := getStorage_inv h20; subst s20
  peel ex s21 h21
  obtain ⟨hex, e⟩ := addU_success.mp h21; subst s21
  peel u9 s22 h22
  have e22 := setStorage_inv h22; subst s22
  peel u10 s23 h23
  have e23 := setStorage_inv h23; subst s23
  have a12 : ∀ n, s12.readAddrSlot n = s.readAddrSlot n := fun n => by
    have := a16 n; rw [readAddrSlot_of_words e16w] at this; simpa [readAddrSlot_writeSlot] using this
  simp only [readAddrSlot_writeSlot, a12] at h
  refine (fun hA => ?_) (Hoare.apply' (F := cdoFrm (s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (s.readAddrSlot IdleCDOEpochVariant.token.slot) (fun n => n = 289 ∨ n = 300)) ?_ ?_ h)
  on_goal 3 =>
    show CdoInv _ _ _
    have ws : ∀ m, s16.storageWords (.scoped (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat (.addr m)) =
        s.storageWords (.scoped (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat (.addr m)) := fun m =>
      (w16 _ (by simp) (by simp) (by simp) (by simp) (by simp)).trans
        (hkU.keys _ (fun e => hne_s (Verity.Core.Address.toNat_injective _ _ e).symm))
    exact {
      strat_eq := by simp only [readAddrSlot_writeSlot]; exact a16 _
      tok_eq := by simp only [readAddrSlot_writeSlot]; exact a16 _
      this_ne_strat := by show s16.thisAddress ≠ _; rw [t16]; exact hne_s
      this_ne_tok := by show s16.thisAddress ≠ _; rw [t16]; exact hne_t
      tok_ne_strat := hts
      wired := by
        unfold StratWired
        simp only [ContractState.writeSlot, StorageKey.scoped_ne_slot, beq_iff_eq, if_false]
        show (wordToAddress (s16.storageWords _)).toNat ≠ s16.thisAddress.toNat ∧
          (wordToAddress (s16.storageWords _)).toNat ≠ s16.thisAddress.toNat
        rw [ws, ws, t16]; exact hw
      pb0 := by
        rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_other _ (by decide)]
        show s16.readSlot _ = 0
        rw [q16 _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by simp only [AccW, StorageKey.slot.injEq, not_or]; decide)]; exact hpb }
  on_goal 2 =>
    simp only [IdleCDOEpochVariant._strategyTotEpochDeposits, IdleCDOEpochVariant._strategySendInterestAndDeposits,
      IdleCDOEpochVariant._pendingInstant, IdleCDOEpochVariant._strategyPendingInstantWithdraws,
      IdleCDOEpochVariant._contractTokenBalance, IdleCDOEpochVariant._strategyPendingWithdraws,
      IdleCDOEpochVariant._collectInstantWithdrawFunds,
      IdleCDOEpochVariant._strategyCollectInstantWithdrawFunds, IdleCDOEpochVariant._transferUnderlyings,
      IdleCDOEpochVariant._safeTransfer, IdleCDOEpochVariant._strategyReserveDefaultRecovery,
      IdleCDOEpochVariant.sendFundsToBorrower, IdleCDOEpochVariant._borrower,
      IdleCDOEpochVariant._strategyBorrower, IdleCDOEpochVariant._checkNotAllowed,
      IdleCDOEpochVariant._handleBorrowerDefault, IdleCDOEpochVariant.paused, IdleCDOEpochVariant._pause,
      IdleCDOEpochVariant._msgSender, IdleCDOEpochVariant._startEpochProgrammableBorrower]
    repeat' (first
      | exact cdo_hop_strategy (fun x => sendInterestAndDeposits_frame x _ _)
      | exact cdo_hop_strategy (fun x => collectInstantWithdrawFunds_frame x _ _)
      | exact cdo_hop_strategy_slot (fun x => collectInstantWithdrawFunds_frame x _ _) ‹_›
      | exact cdo_hop_strategy (fun x => reserveDefaultRecovery_frame x _)
      | exact cdo_hop_token (erc20_transfer_mapOnly _ _) ‹_›
      | (refine bind_pb0 ?_; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
      | refine Hoare.tryWith' ?_ (fun _ => ?_) (fun _ => ?_)
      | refine cdo_selfCall ?_
      | exact cdo_writeSlot _ _ (by decide) (by decide)
      | exact cdo_withEvent
      | exact cdo_withCallsRd
      | exact cdo_viewRet
      | hoare_step)
  obtain ⟨hR, -⟩ := hA
  have h289 := hR.keep_eq IdleCDOEpochVariant.expectedEpochInterest.slot (Or.inl (Or.inl rfl))
  have h300 := hR.keep_eq IdleCDOEpochVariant.interestForOverUnderPerformance.slot (Or.inl (Or.inr rfl))
  refine ⟨_, cv, s16, ?_, h16', ?_, ?_⟩
  · exact {
      this_eq := by show s12.thisAddress = _; rw [e12t]; exact hkU.this_eq
      addr_eq := fun n => by simp only [readAddrSlot_writeSlot]; exact a12 n
      opening_fees := by
        rw [ContractState.readSlot_writeSlot_other _ (by decide),
          ContractState.readSlot_writeSlot_other _ (by decide)]
        exact hopening12
      slot_eq := fun n n1 n2 n3 n4 n5 => by
        have := r16 n n1 n2 n3 n4 n5
        rw [show s16.readSlot n = _ from congrArg (fun w => w (StorageKey.slot n)) e16w] at this
        exact this
      strategy_world := fun k hk => by
        rw [← congrArg (fun w => w k) e16w]
        have hns : ∀ m, k ≠ .slot m := by rintro m rfl; exact hk
        exact w16 k (hns _) (hns _) (hns _) (hns _) (hns _) }
  · 
    rw [h289, ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_same]
    have pf16 : s16.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot =
        s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot := q16 _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by simp only [AccW, StorageKey.slot.injEq, not_or]; decide)
    have a300 : s16.readSlot IdleCDOEpochVariant.interestForOverUnderPerformance.slot =
        s.readSlot IdleCDOEpochVariant.interestForOverUnderPerformance.slot :=
      q16 _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp only [AccW, StorageKey.slot.injEq, not_or]; decide)
    obtain ⟨hexv, -⟩ := safeAddU_some hex
    have hadjv := safeAdd_some hadj
    have hai_lt : ai.val < 2 ^ 255 := by rw [hai]; exact calc_lt _ _ _ hbound
    rw [toInt_toInt256_of_lt ai hai_lt] at hadjv
    change (adjd : Int) = ai.val + (Verity.Core.Int256.ofUint256 (s16.readSlot _)).toInt at hadjv
    rw [a300] at hadjv
    rw [hexv]
    change (s16.readSlot _).val + _ = _
    rw [pf16]
    unfold ParetoCreditVault.Audit.Spec.startEpochExpectedInterest
    rw [← hai]
    unfold Interest1.adjustmentOf Interest1.adjustmentSlot
    rcases hcl with ⟨hgt, rfl⟩ | ⟨hle, rfl⟩
    · have h0 : ((toInt256 0 : Verity.Core.Int256) : Int) = 0 := by decide
      have hl : 0 ≤ (adjd : Int) := by
        have := hgt; change ((toInt256 0 : Verity.Core.Int256) : Int) < (adjd : Int) at this
        rw [h0] at this; omega
      have hv := toUint256_val_of_nonneg adjd hl
      omega
    · have h0 : ((toInt256 0 : Verity.Core.Int256) : Int) = 0 := by decide
      have hl : (adjd : Int) ≤ 0 := by
        have := hle; change ¬ ((toInt256 0 : Verity.Core.Int256) : Int) < (adjd : Int) at this
        rw [h0] at this; omega
      have hz : (0 : Uint256).val = 0 := rfl
      rw [hz]
      omega
  · unfold Interest1.adjustmentOf Interest1.adjustmentSlot
    rw [h300, ContractState.readSlot_writeSlot_same]
    decide

end ParetoCreditVault.Audit.Verity.Source.Interest1Start
