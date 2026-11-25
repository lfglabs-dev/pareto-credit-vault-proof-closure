import ParetoCreditVault.Audit.Verity.Source.Price1Proof
import ParetoCreditVault.Audit.Verity.Source.G2LossWitnessFacts
import ParetoCreditVault.Audit.Verity.Source.Price1Lifecycle
import ParetoCreditVault.Audit.Verity.Source.G1Apr0Nonvacuity
import ParetoCreditVault.Audit.Verity.Source.G3RecoveryCdoPrefix

/-!
# G-5 / PRICE-1-FEES and full public lifecycle

`price1_full_lifecycle_episode` additionally covers public `depositAA`,
`depositBB`, `startEpoch`, and `requestWithdraw`. A-P2 is explicit at the
post-skim accounting input; InvFacts/nonemptiness/NAV bounds are required at
each transaction boundary. The deposit/request decomposition currently
requires zero keyring. `depositDuringEpoch` remains excluded by CE-4.

Named variant of the revised PRICE-1 statement (`Spec.PricePreservationWithFees`,
fees as a permitted reduction) over a FULL EPISODE of generated public price
steps, with the episode assumptions A-P1 and the fee half of A-P3 replaced by
fields of the frozen interface `InvFacts` (PAR-PLAN, INV-FACTS-MAP fields 7, 9):

* A-P1 (checkpoint coherence of AA)  ← `InvFacts.checkpoint_aa` (field 7) plus the
  named nonemptiness premise A-P-NONEMPTY (`0 < supplyAA`); field 7 is
  "empty OR coherent" and on an empty AA tranche `_virtualPriceAux` resets the
  price (source L296-298), so nonemptiness cannot come from the interface;
* A-P3 fee bound                     ← `InvFacts.fee` (field 9);
* A-P3 `lastNAVBB < 2^255`           — REMAINS named (A-P3-NAVBB): no interface field;
* A-P2 (no unregistered NAV drop)    — REMAINS named, carried only by the two
  accounting arms exactly as in `Price1Proof.sourcePriceStep` (not by the loss /
  default arms);
* deployment / tranche wiring (fields 1, 4, 18) are carried by `InvFacts` and
  fix the AA address read by the step (`aaOf` = slot 214).

Episode: `PriceEpisode s t` is any finite sequence of generated public price
steps (`Price1Proof.sourcePriceStep`: internal `_updateAccounting`, deployed
public `updateAccounting` composite, public `stopEpochWithDuration` with a nonzero
loss, public `finalizeDefault`), each pre-state in the domain. Main theorem
`price1_fees_episode`: if the saved AA price at the end of the episode is below
the start, some step of the episode is a registered loss, a default
finalization or a management-fee accrual.

EXCLUDED (CE-4): `depositDuringEpoch` has no constructor in the episode.
`Invariant.depositDuringEpoch_can_break_AP1` is a successful generated
`depositDuringEpoch` from a coherent nonempty AA checkpoint that breaks A-P1,
so the A-P1 field is not preserved across it; the exclusion is stated as
`depositDuringEpoch_excluded_CE4` below (the CE itself is restated, not weakened).

`InvFacts` is a hypothesis at every pre-state of the episode (A-INV-FACTS,
temporary; its preservation is the INV-1 obligation).

Witness `price1_fees_joint_witness`: the merged G-2 interface witness state
`G2Loss.Witness.before` (all 23 InvFacts fields proved there) runs the actual
generated `_updateAccounting` successfully; every premise of the main theorem
(InvFacts, nonemptiness, A-P3-NAVBB, A-P2 on the accounting arm, initialized
price, the step itself, the one-step episode) is discharged by kernel evaluation.
No sorry, no axiom, no native_decide.
-/

namespace ParetoCreditVault.Audit.Verity.Source.G5Price
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Price1
open ParetoCreditVault.Audit.Verity.Source.Price1Proof
set_option maxRecDepth 20000

/-- A-P-NONEMPTY: the AA tranche token has positive supply. -/
def APNonempty (s : ContractState) : Prop := 0 < (supplyOf s (aaOf s)).val

/-- A-P3-NAVBB: the saved BB NAV fits int256 (no interface field). -/
def AP3NavBB (s : ContractState) : Prop :=
  (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val < 2 ^ 255

/-- Domain of PRICE-1-FEES at one pre-state. -/
def G5PriceDomain (s : ContractState) : Prop :=
  InvFacts s ∧ initializedNonemptyAA s ∧ APNonempty s ∧ AP3NavBB s

theorem fee_slot : IdleCDOEpochVariant.fee.slot = IdleCDOCreditVault.fee.slot := rfl
theorem priceAA_slot : IdleCDOEpochVariant.priceAA.slot = IdleCDOCreditVault.priceAA.slot := rfl
theorem navAA_slot : IdleCDOEpochVariant.lastNAVAA.slot = IdleCDOCreditVault.lastNAVAA.slot := rfl
theorem aa_slot : IdleCDOEpochVariant.AATranche.slot = IdleCDOCreditVault.AATranche.slot := rfl

/-- A-P1 and the A-P3 fee bound come from InvFacts fields 7 and 9. -/
theorem priceBounds_of_facts {s : ContractState} (hi : InvFacts s) (hn : APNonempty s)
    (hbb : AP3NavBB s) : PriceBounds s := by
  have hck : Checkpoint s (aaOf s) IdleCDOEpochVariant.priceAA.slot
      IdleCDOEpochVariant.lastNAVAA.slot := by
    rcases hi.checkpoint_aa with h0 | h
    · exfalso; unfold APNonempty at hn; rw [h0] at hn; exact absurd hn (by decide)
    · exact h
  exact ⟨hn, hck.2, hi.fee, hbb⟩

/-- One step of PRICE-1-FEES: the merged source-entry theorem with its domain
supplied by InvFacts. -/
theorem price1_fees_step :
    ParetoCreditVault.Audit.Spec.PricePreservationWithFees sourcePriceStep G5PriceDomain
      priceAAOf registeredLossInSourceStep defaultFinalizationInSourceStep
      managementFeeAccrualInSourceStep := by
  intro s s' hstep hdom hlt
  obtain ⟨hi, hinit, hn, hbb⟩ := hdom
  exact price1_source_entrypoints_under_assumptions s s' hstep
    ⟨hinit, priceBounds_of_facts hi hn hbb⟩ hlt

/-- An episode of generated public price steps; every pre-state is in the
domain (A-INV-FACTS at each boundary). No `depositDuringEpoch` constructor. -/
inductive PriceEpisode : ContractState → ContractState → Prop where
  | nil (s : ContractState) : PriceEpisode s s
  | cons {s u t : ContractState} (dom : G5PriceDomain s) (step : sourcePriceStep s u)
      (tail : PriceEpisode u t) : PriceEpisode s t

/-- Some step of the episode is one of the three permitted exceptions. -/
inductive ExceptionInEpisode : ContractState → ContractState → Prop where
  | here {s u t : ContractState} (step : sourcePriceStep s u)
      (exc : registeredLossInSourceStep s u ∨ defaultFinalizationInSourceStep s u ∨
        managementFeeAccrualInSourceStep s u)
      (tail : PriceEpisode u t) : ExceptionInEpisode s t
  | later {s u t : ContractState} (step : sourcePriceStep s u)
      (rest : ExceptionInEpisode u t) : ExceptionInEpisode s t

/-- PRICE-1-FEES (under A-INV-FACTS, A-P2 on accounting arms, A-P3-NAVBB,
A-P-NONEMPTY): over a full episode, an end price below the start price is
explained by a registered loss, a default finalization or a fee accrual. -/
theorem price1_fees_episode {s t : ContractState} (h : PriceEpisode s t)
    (hlt : priceAAOf t < priceAAOf s) : ExceptionInEpisode s t := by
  induction h with
  | nil => exact absurd hlt (Nat.lt_irrefl _)
  | @cons s u t dom step tail ih =>
    by_cases hu : priceAAOf u < priceAAOf s
    · exact .here step (price1_fees_step s u step dom hu) tail
    · exact .later step (ih (by omega))

/-- CE-4 exclusion, restated from the merged finding (not weakened): a
successful generated `depositDuringEpoch` breaks the A-P1 checkpoint, so it
is outside the episode. -/
theorem depositDuringEpoch_excluded_CE4 :
    ∃ s t v, Steps.RefinesPareto Steps.Witness.ctx s.thisAddress Steps.Witness.strat Steps.Witness.tok ∧
      DeploymentWiring s ∧
      Checkpoint s Steps.Witness.aa Steps.priceAASlot Steps.lastNAVAASlot ∧
      IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t ∧
      ¬ Checkpoint t Steps.Witness.aa Steps.priceAASlot Steps.lastNAVAASlot := by
  obtain ⟨s, t, v, hr, _, hw, hc, hd, _, _, hn⟩ := depositDuringEpoch_can_break_AP1
  exact ⟨s, t, v, hr, hw, hc, hd, hn⟩


/-! Full public lifecycle. A-P2 is evaluated at the actual skim/guard/accounting
boundary. It is not assumed on arbitrary price-preserving states. Keyring-zero
is explicit for the currently merged entrypoint decomposition lemmas. -/

/-- The exact possible accounting entry after the donation skim and read-only guard. -/
def lifecycleAccountingEntry (s u : ContractState) : Prop :=
  ∃ e c r, u = Steps.withJ (Steps.skimState s (tokenOf s)) e c r

def LifecycleNavBound (ctx : Contracts.ExecutableCallContext) (s : ContractState) : Prop :=
  ∀ s1 s2 nav, IdleCDOCreditVault._accrueManagementFee ctx s = .success () s1 →
    IdleCDOCreditVault.getContractValue ctx s1 = .success nav s2 →
    nav.val < 2 ^ 255 ∧
    (s.readSlot IdleCDOCreditVault.lastNAVAA.slot).val + (s.readSlot IdleCDOCreditVault.lastNAVBB.slot).val ≤
      nav.val + ((s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
        (s.readSlot IdleCDOCreditVault.unclaimedFees.slot).val)

def NoUnregisteredNavDropAt (ctx : Contracts.ExecutableCallContext) (pre : ContractState) : Prop :=
  ∀ s1 s2 nav, IdleCDOCreditVault._accrueManagementFee ctx pre = .success () s1 →
    IdleCDOCreditVault.getContractValue ctx s1 = .success nav s2 →
    nav.val < 2 ^ 255 ∧
    (pre.readSlot IdleCDOCreditVault.lastNAVAA.slot).val +
        (pre.readSlot IdleCDOCreditVault.lastNAVBB.slot).val ≤
      nav.val + (unclaimedFeesOf s1 - unclaimedFeesOf pre) + pendingManagementFeesOf pre

theorem noUnregisteredNavDropAt_of_lifecycleNavBound {ctx pre}
    (h : LifecycleNavBound ctx pre) : NoUnregisteredNavDropAt ctx pre := by
  intro s1 s2 nav ha hv
  obtain ⟨hr, hb⟩ := h s1 s2 nav ha hv
  exact ⟨hr, Nat.le_trans hb (Nat.le_add_right _ _)⟩

theorem pendingNavBound_of_backing_arithmetic {L S T U P U₁ nav : Nat}
    (hp : P ≤ U) (hb : L + (U - P) ≤ S) (hr : nav + U₁ = S + T) :
    L ≤ nav + (U₁ - U) + P := by omega

def lifecycleNoUnregisteredNavDrop (ctx : Contracts.ExecutableCallContext) (s : ContractState) : Prop :=
  ∀ u, lifecycleAccountingEntry s u → LifecycleNavBound ctx u

/-- Positive accrual at a genuine lifecycle accounting boundary. -/
def lifecycleManagementFeeAccrual (s : ContractState) : Prop :=
  ∃ ctx u v, lifecycleAccountingEntry s u ∧
    IdleCDOCreditVault._accrueManagementFee ctx u = .success () v ∧
    0 < (u.readSlot IdleCDOCreditVault.pendingManagementFees.slot).val +
      ((v.readSlot IdleCDOCreditVault.unclaimedFees.slot).val -
        (u.readSlot IdleCDOCreditVault.unclaimedFees.slot).val)

inductive FullLifecyclePriceStep : ContractState → ContractState → Prop where
  | existing {s t} (h : sourcePriceStep s t) : FullLifecyclePriceStep s t
  | depositAA {s t} {ctx : Contracts.ExecutableCallContext} {amount v} (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (keyring : s.readAddrSlot Steps.keyringSlot = zeroAddress)
      (ap2 : lifecycleNoUnregisteredNavDrop ctx s)
      (call : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : FullLifecyclePriceStep s t
  | depositBB {s t} {ctx : Contracts.ExecutableCallContext} {amount v} (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (keyring : s.readAddrSlot Steps.keyringSlot = zeroAddress)
      (ap2 : lifecycleNoUnregisteredNavDrop ctx s)
      (call : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : FullLifecyclePriceStep s t
  | startEpoch {s t} {ctx : Contracts.ExecutableCallContext}
      (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (ap2 : lifecycleNoUnregisteredNavDrop ctx s)
      (call : IdleCDOEpochVariant.startEpoch ctx s = .success () t) : FullLifecyclePriceStep s t
  | requestWithdraw {s t} {ctx : Contracts.ExecutableCallContext} {amount v} {tr : Address}
      (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (keyring : s.readAddrSlot Steps.keyringSlot = zeroAddress)
      (ap2 : lifecycleNoUnregisteredNavDrop ctx s)
      (call : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : FullLifecyclePriceStep s t

/-- Skimming underlying cannot alter the price/checkpoint/supply observations. -/
theorem lifecycleAccountingEntry_priceView {s u : ContractState} (hi : InvFacts s)
    (h : lifecycleAccountingEntry s u) : PriceView s u := by
  obtain ⟨e,c,r,rfl⟩ := h
  have hk := Steps.keep_underlyingsTo s (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot)
    ((s.storageWords (.scoped (tokenOf s).toNat (.map 0 s.thisAddress)))) (Steps.natne hi.deployment.cdo.ne_tok)
  refine ⟨hk.this_eq, ?_, ?_, ?_⟩
  · intro n
    unfold Steps.skimState
    exact Steps.underlyingsTo_frame s _ _ (.slot n) (by simp [Steps.OwnAlias])
      (by simp [Steps.WfKey]) (by simp)
  · intro n
    exact congrArg wordToAddress (hk.keys (.addr n) trivial)
  · intro tr
    have hthis : (Steps.skimState s (tokenOf s)).thisAddress = s.thisAddress := hk.this_eq
    simp only [supplyOf, Steps.withJ_thisAddress,Steps.withJ_storageWords,hthis]
    split_ifs with he
    · unfold Steps.skimState
      exact Steps.underlyingsTo_frame s _ _ (.slot 2) (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey]) (by simp)
    · unfold Steps.skimState
      exact Steps.underlyingsTo_frame s _ _ (.contractSlot tr.toNat 2)
        (by simp [Steps.OwnAlias,Steps.natne (Ne.symm he)]) (by simp [Steps.WfKey]) (by simp)

theorem lifecycle_priceBounds {s u : ContractState} (hi : InvFacts s)
    (hn : APNonempty s) (hbb : AP3NavBB s) (hu : lifecycleAccountingEntry s u) : PriceBounds u := by
  have hv := lifecycleAccountingEntry_priceView hi hu
  obtain ⟨h0,h1,h2,h3⟩ := priceBounds_of_facts hi hn hbb
  simpa only [PriceBounds,hv.2.1,hv.2.2.1,hv.2.2.2] using And.intro h0 (And.intro h1 (And.intro h2 h3))

theorem lifecycle_accounting_drop {s t u a : ContractState} {b : Bool}
    {ctx : Contracts.ExecutableCallContext}
    (dom : G5PriceDomain s) (entry : lifecycleAccountingEntry s u)
    (ap2 : lifecycleNoUnregisteredNavDrop ctx s)
    (call : IdleCDOEpochVariant._updateAccounting ctx u = .success b a)
    (post : t.readSlot Steps.priceAASlot = a.readSlot Steps.priceAASlot)
    (drop : priceAAOf t < priceAAOf s) : lifecycleManagementFeeAccrual s := by
  have hv := lifecycleAccountingEntry_priceView dom.1 entry
  obtain ⟨h0,h1,h2,h3⟩ := lifecycle_priceBounds dom.1 dom.2.2.1 dom.2.2.2 entry
  rcases epochUpdateAccounting_priceAA_ge ctx u a b call h0 h1 h2 h3 (ap2 u entry) with hge | ⟨v,hacc,hlt⟩
  · have hp : priceAAOf t = priceAAOf a := congrArg Core.Uint256.val post
    have hpre : priceAAOf u = priceAAOf s := congrArg Core.Uint256.val (hv.2.1 _)
    change priceAAOf u ≤ priceAAOf a at hge
    omega
  · exact ⟨ctx,u,v,entry,hacc,hlt⟩


/-- A-P2 can be discharged from explicit pre-accounting formulas. This lemma
makes journal quantification in the lifecycle entry non-vacuous. -/
theorem lifecycle_nav_bound_of_formula {s : ContractState} {ctx : Contracts.ExecutableCallContext}
    (hw : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hmath : let u := Steps.skimState s (tokenOf s)
      (Steps.uaNav u (strategyOf s) (tokenOf s)).val < 2 ^ 255 ∧
      (u.readSlot IdleCDOCreditVault.lastNAVAA.slot).val + (u.readSlot IdleCDOCreditVault.lastNAVBB.slot).val ≤
        (Steps.uaNav u (strategyOf s) (tokenOf s)).val +
        ((Steps.accruedManagementFees u (strategyOf s)).val -
          (u.readSlot IdleCDOCreditVault.unclaimedFees.slot).val)) :
    lifecycleNoUnregisteredNavDrop ctx s := by
  intro u hu s1 s2 nav hacc hnav
  obtain ⟨e,c,r,rfl⟩ := hu
  let a := Steps.skimState s (tokenOf s)
  have hk : Steps.AddrKeep s a := Steps.keep_underlyingsTo s _ _ (Steps.natne hw.cdo.ne_tok)
  have hwu := (hw.cdo.of_keep hk).withJ' (e := e) (c := c) (r := r)
  have hru := Steps.href_of_keep href (hk.trans (Steps.keep_withJ _ e c r))
  obtain ⟨c1,r1,rfl⟩ := Steps.accrueManagementFee_value hru hwu.ne_strat hwu.strat_ne_tok hwu.stratTok_eq hacc
  have hst' : (ParetoCreditVault.Audit.Common.Exec.withCallsRd
      (Steps.managementAccruedState (Steps.withJ a e c r) (strategyOf s)) c1 r1).readAddrSlot
      IdleCDOCreditVault.strategyToken.slot = strategyOf s := by
    simpa [IdleCDOCreditVault.strategyToken] using hwu.stratTok_eq
  have htk' : (ParetoCreditVault.Audit.Common.Exec.withCallsRd
      (Steps.managementAccruedState (Steps.withJ a e c r) (strategyOf s)) c1 r1).readAddrSlot
      IdleCDOCreditVault.token.slot = tokenOf s := by
    simpa [IdleCDOCreditVault.token] using hwu.tok_eq
  have hnv := (Steps.contractValue_value hru (by simpa using hwu.ne_strat) (by simpa using hwu.ne_tok)
    hwu.strat_ne_tok hst' htk' hnav).1
  have huf : (ParetoCreditVault.Audit.Common.Exec.withCallsRd
      (Steps.managementAccruedState (Steps.withJ a e c r) (strategyOf s)) c1 r1).readSlot
      IdleCDOCreditVault.unclaimedFees.slot = Steps.accruedManagementFees a (strategyOf s) := by
    simp [Steps.managementAccruedState, Steps.unclaimedFeesSlot, Steps.latestHarvestBlockSlot,
      IdleCDOCreditVault.unclaimedFees, IdleCDOCreditVault.latestHarvestBlock,
      ContractState.readSlot_writeSlot_other, ContractState.readSlot_writeSlot_same]
  have hnav_eq : nav = Steps.uaNav a (strategyOf s) (tokenOf s) := hnv
  rw [hnav_eq, huf]
  simpa only [a, Steps.withJ_readSlot] using hmath

theorem lifecycle_accounting_drop_of_pending_bound {s t u a : ContractState} {b : Bool}
    {ctx : Contracts.ExecutableCallContext}
    (dom : G5PriceDomain s) (entry : lifecycleAccountingEntry s u)
    (bound : NoUnregisteredNavDropAt ctx u)
    (call : IdleCDOEpochVariant._updateAccounting ctx u = .success b a)
    (post : t.readSlot Steps.priceAASlot = a.readSlot Steps.priceAASlot)
    (drop : priceAAOf t < priceAAOf s) : lifecycleManagementFeeAccrual s := by
  by_cases hf : ∃ v, IdleCDOCreditVault._accrueManagementFee ctx u = .success () v ∧
      0 < pendingManagementFeesOf u + (unclaimedFeesOf v - unclaimedFeesOf u)
  · obtain ⟨v, ha, hp⟩ := hf
    exact ⟨ctx, u, v, entry, ha, hp⟩
  have hN : LifecycleNavBound ctx u := by
    intro v w nav ha hv
    obtain ⟨hr, hb⟩ := bound v w nav ha hv
    have hz : ¬ 0 < pendingManagementFeesOf u + (unclaimedFeesOf v - unclaimedFeesOf u) :=
      fun hp => hf ⟨v, ha, hp⟩
    refine ⟨hr, ?_⟩
    unfold unclaimedFeesOf at hb hz
    omega
  obtain ⟨h0, h1, h2, h3⟩ := lifecycle_priceBounds dom.1 dom.2.2.1 dom.2.2.2 entry
  rcases epochUpdateAccounting_priceAA_ge ctx u a b call h0 h1 h2 h3 hN with hge | ⟨v,ha,hp⟩
  · have hpre : priceAAOf u = priceAAOf s :=
      congrArg Core.Uint256.val ((lifecycleAccountingEntry_priceView dom.1 entry).2.1 _)
    have hpost : priceAAOf t = priceAAOf a := congrArg Core.Uint256.val post
    change priceAAOf u ≤ priceAAOf a at hge
    omega
  · exact ⟨ctx, u, v, entry, ha, hp⟩

theorem startEpoch_drop_of_pending_bound {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    (dom : G5PriceDomain s) (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (bound : ∀ u, lifecycleAccountingEntry s u → NoUnregisteredNavDropAt ctx u)
    (call : IdleCDOEpochVariant.startEpoch ctx s = .success () t)
    (drop : priceAAOf t < priceAAOf s) : lifecycleManagementFeeAccrual s := by
  obtain ⟨e,c,r,b,a,ha,hp⟩ := Steps.startEpoch_price_factors href dom.1.deployment call
  have entry : lifecycleAccountingEntry s (Steps.withJ (Steps.skimState s (tokenOf s)) e c r) :=
    ⟨e,c,r,rfl⟩
  exact lifecycle_accounting_drop_of_pending_bound dom entry (bound _ entry) ha hp drop

def FullLifecycleException (s t : ContractState) : Prop :=
  registeredLossInSourceStep s t ∨ defaultFinalizationInSourceStep s t ∨
    managementFeeAccrualInSourceStep s t ∨ lifecycleManagementFeeAccrual s

/-- PRICE-1 for the complete declared public lifecycle surface. -/
theorem price1_full_lifecycle_step {s t : ContractState} (dom : G5PriceDomain s)
    (step : FullLifecyclePriceStep s t) (drop : priceAAOf t < priceAAOf s) : FullLifecycleException s t := by
  cases step with
  | existing h =>
    rcases price1_fees_step s t h dom drop with hl | hd | hf
    · exact Or.inl hl
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr (Or.inl hf))
  | startEpoch href ap2 h =>
    obtain ⟨e,c,r,b,u,ha,hp⟩ := Steps.startEpoch_price_factors href dom.1.deployment h
    exact Or.inr (Or.inr (Or.inr (lifecycle_accounting_drop dom ⟨e,c,r,rfl⟩ ap2 ha hp drop)))
  | depositAA href hk ap2 h =>
    unfold IdleCDOEpochVariant.depositAA at h
    obtain ⟨tr,q,htr,h⟩ := ParetoCreditVault.Audit.Common.Exec.bindM_success.mp h
    obtain ⟨hv,hq⟩ := ParetoCreditVault.Audit.Common.Exec.getStorageAddr_inv htr
    obtain rfl := hq.symm
    obtain ⟨m,sm,call,ht⟩ := ParetoCreditVault.Audit.Common.Exec.bindM_success.mp h
    obtain ⟨rfl,rfl⟩ := ParetoCreditVault.Audit.Common.Exec.pure_success.mp ht
    have hne : s.thisAddress ≠ tr := by rw [hv]; exact dom.1.deployment.cdo.ne_aa
    obtain ⟨_,_,_,hz | ⟨e,c,r,b,u,ha,hp⟩⟩ := Steps.epochDeposit_price_factors href dom.1.deployment.cdo hne hk call
    · subst hz
      have hj := (Steps.epochDeposit_success href dom.1.deployment.cdo hne hk call).2.2
      have hp : sm.readSlot Steps.priceAASlot = s.readSlot Steps.priceAASlot := by
        rw [Steps.readSlot_eq_sw,hj.sw]
        simp only [Steps.epochDepositState,beq_self_eq_true,↓reduceIte]
        exact (lifecycleAccountingEntry_priceView dom.1 ⟨[],[],[],rfl⟩).2.1 _
      have he : priceAAOf sm = priceAAOf s := congrArg Core.Uint256.val hp
      omega
    · exact Or.inr (Or.inr (Or.inr (lifecycle_accounting_drop dom ⟨e,c,r,rfl⟩ ap2 ha hp drop)))
  | depositBB href hk ap2 h =>
    obtain ⟨_,_,_,hj⟩ := Steps.epochDepositBB_success href dom.1.deployment.cdo hk h
    -- The generated BB wrapper is only read/guard operations before `_deposit`.
    unfold IdleCDOEpochVariant.depositBB at h
    obtain ⟨en, s1, hen, h⟩ := ParetoCreditVault.Audit.Common.Exec.bindM_success.mp h
    obtain ⟨henv, hs1⟩ := ParetoCreditVault.Audit.Common.Exec.getStorage_inv hen
    obtain rfl := hs1.symm
    obtain ⟨guard, s2, hg, h⟩ := ParetoCreditVault.Audit.Common.Exec.bindM_success.mp h
    unfold IdleCDOEpochVariant._checkNotAuthorized at hg
    have hne0 : ¬ (en == 0) = true := by
      intro hz
      rw [if_pos hz] at hg
      exact ParetoCreditVault.Audit.Common.Exec.revertCustomError_not_success hg
    rw [if_neg hne0] at hg
    obtain ⟨-, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.pure_success.mp hg
    obtain ⟨tr, s3, htr, h⟩ := ParetoCreditVault.Audit.Common.Exec.bindM_success.mp h
    obtain ⟨hv, hs3⟩ := ParetoCreditVault.Audit.Common.Exec.getStorageAddr_inv htr
    obtain rfl := hs3.symm
    obtain ⟨v, sm, hc, h⟩ := ParetoCreditVault.Audit.Common.Exec.bindM_success.mp h
    obtain ⟨rfl, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.pure_success.mp h
    have hne : s.thisAddress ≠ tr := by rw [hv]; exact dom.1.deployment.cdo.ne_bb
    obtain ⟨_,_,_,hz | ⟨e,c,r,b,u,ha,hp⟩⟩ := Steps.epochDeposit_price_factors href dom.1.deployment.cdo hne hk hc
    · subst hz
      have hp : sm.readSlot Steps.priceAASlot = s.readSlot Steps.priceAASlot := by
        rw [Steps.readSlot_eq_sw,hj.sw]
        simp only [Steps.epochDepositState,beq_self_eq_true,↓reduceIte]
        exact (lifecycleAccountingEntry_priceView dom.1 ⟨[],[],[],rfl⟩).2.1 _
      have he : priceAAOf sm = priceAAOf s := congrArg Core.Uint256.val hp
      omega
    · exact Or.inr (Or.inr (Or.inr (lifecycle_accounting_drop dom ⟨e,c,r,rfl⟩ ap2 ha hp drop)))
  | requestWithdraw href hk ap2 h =>
    obtain ⟨e,c,r,b,u,ha,hp⟩ := Steps.cdo_requestWithdraw_price_factors href dom.1.deployment.cdo hk h
    exact Or.inr (Or.inr (Or.inr (lifecycle_accounting_drop dom ⟨e,c,r,rfl⟩ ap2 ha hp drop)))

inductive ExtendedPriceEpisode : ContractState → ContractState → Prop where
  | nil (s) : ExtendedPriceEpisode s s
  | cons {s u t} (dom : G5PriceDomain s) (step : FullLifecyclePriceStep s u)
      (tail : ExtendedPriceEpisode u t) : ExtendedPriceEpisode s t

inductive FullLifecycleExceptionInEpisode : ContractState → ContractState → Prop where
  | here {s u t} (step : FullLifecyclePriceStep s u) (exc : FullLifecycleException s u)
      (tail : ExtendedPriceEpisode u t) : FullLifecycleExceptionInEpisode s t
  | later {s u t} (step : FullLifecyclePriceStep s u)
      (tail : FullLifecycleExceptionInEpisode u t) : FullLifecycleExceptionInEpisode s t

/-- Across ordinary deposits, start, requests, accounting, loss and finalization,
an AA price reduction has a registered-loss/default/positive-fee explanation.
No `depositDuringEpoch` constructor exists. InvFacts remains a pre-boundary premise. -/
theorem price1_full_lifecycle_episode {s t : ContractState} (h : ExtendedPriceEpisode s t)
    (drop : priceAAOf t < priceAAOf s) : FullLifecycleExceptionInEpisode s t := by
  induction h with
  | nil => exact absurd drop (Nat.lt_irrefl _)
  | @cons s u t dom step tail ih =>
    by_cases hu : priceAAOf u < priceAAOf s
    · exact .here step (price1_full_lifecycle_step dom step hu) tail
    · exact .later step (ih (by omega))

/-! ### Joint witness -/

namespace Witness
abbrev before : ContractState := G2Loss.Witness.before

def accountingCheck : Bool :=
  match (IdleCDOCreditVault._updateAccounting Price1.ctx).run before with
  | .success _ _ => true
  | .revert _ _ => false

theorem accounting_ok : accountingCheck = true := by decide +kernel

theorem step_exists : ∃ u, stepUpdateAccounting before u := by
  have h := accounting_ok
  unfold accountingCheck at h
  revert h
  match hr : (IdleCDOCreditVault._updateAccounting Price1.ctx).run before with
  | .success b u => intro _; exact ⟨u, b, hr⟩
  | .revert _ _ => intro h; exact absurd h Bool.false_ne_true

theorem ap2_before : ap2Check before = true := by decide +kernel

theorem domain : G5PriceDomain before :=
  ⟨G2Loss.Witness.facts, by decide +kernel, by unfold APNonempty; decide +kernel,
    by unfold AP3NavBB; decide +kernel⟩

/-- Every premise of `price1_fees_episode` (and of the one-step theorem) is
discharged together on an InvFacts state by an actual generated step. -/
theorem price1_fees_joint_witness :
    ∃ s u, G5PriceDomain s ∧ sourcePriceStep s u ∧ PriceEpisode s u ∧
      NoUnregisteredNavDrop s ∧ 0 < priceAAOf s := by
  obtain ⟨u, hu⟩ := step_exists
  have ha2 := ap2_of_check before ap2_before
  have hstep : sourcePriceStep before u := Or.inl ⟨hu, ha2⟩
  exact ⟨before, u, domain, hstep, .cons domain hstep (.nil u), ha2, domain.2.1⟩

end Witness
namespace LifecycleWitness
open Steps Steps.Witness ParetoCreditVault.Audit.Common.Exec
abbrev before := G1Apr0Nonvacuity.before
abbrev ctx := Steps.Witness.ctx

theorem domain : G5PriceDomain before :=
  ⟨G1Apr0Nonvacuity.before_facts,by decide +kernel,by unfold APNonempty; decide +kernel,
    by unfold AP3NavBB; decide +kernel⟩

theorem refines : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) := by
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  have ht : tokenOf before = tok := by decide +kernel
  rw [hc,hs,ht]; exact pareto_refines _ _ _

theorem nav_bound : lifecycleNoUnregisteredNavDrop ctx before := by
  apply lifecycle_nav_bound_of_formula domain.1.deployment refines
  decide +kernel

/-- Nonzero AA deposit, with every full-episode precondition jointly discharged. -/
theorem depositAA_nonvacuous : ∃ t v,
    G5PriceDomain before ∧ (1000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.depositAA ctx 1000000 before = .success v t ∧
    FullLifecyclePriceStep before t ∧ ExtendedPriceEpisode before t := by
  have hok : okB ((IdleCDOEpochVariant.depositAA ctx 1000000).run before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have call := run_success_iff.mp h
  have st : FullLifecyclePriceStep before t := .depositAA refines (by decide +kernel) nav_bound call
  exact ⟨t,v,domain,by decide +kernel,call,st,.cons domain st (.nil t)⟩

/-- Nonzero BB deposit exercises the separate public guard and wrapper. -/
theorem depositBB_nonvacuous : ∃ t v,
    G5PriceDomain before ∧ (1000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.depositBB ctx 1000000 before = .success v t ∧
    FullLifecyclePriceStep before t ∧ ExtendedPriceEpisode before t := by
  have hok : okB ((IdleCDOEpochVariant.depositBB ctx 1000000).run before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have call := run_success_iff.mp h
  have st : FullLifecyclePriceStep before t := .depositBB refines (by decide +kernel) nav_bound call
  exact ⟨t,v,domain,by decide +kernel,call,st,.cons domain st (.nil t)⟩

def startBefore : ContractState :=
  { before with sender := (0 : Address), blockTimestamp := 1001000 }

private theorem tokenConsistency_of_sw {s t : ContractState} {tok tok' : Address} {b sup : Nat}
    (h : TokenConsistency s tok b sup) (htok : tok' = tok) (hsw : t.storageWords = s.storageWords) :
    TokenConsistency t tok' b sup := by
  subst htok
  refine ⟨?_, ?_⟩ <;> rw [hsw]
  · exact h.1
  · exact h.2

private theorem pendingLedger_of_sw {s t : ContractState}
    (h : PendingLedger s) (hst : strategyOf t = strategyOf s) (hsw : t.storageWords = s.storageWords) :
    PendingLedger t := by
  have hrs (n : Nat) : t.readSlot n = s.readSlot n := congrArg (fun w => w (.slot n)) hsw
  have hnb (e : Uint256) : normalEpochBucket t e = normalEpochBucket s e := by
    unfold normalEpochBucket normalReceipt; simp only [hst, hsw]
  have hoa : openAPR0Sum t = openAPR0Sum s := by
    unfold openAPR0Sum openAPR0Principal; simp only [hst, hsw]
  unfold PendingLedger
  rw [hrs, hrs, hst, hsw, hnb, hoa]
  exact h

set_option maxHeartbeats 8000000 in
theorem startBefore_domain : G5PriceDomain startBefore := by
  have hi := G1Apr0Nonvacuity.before_facts
  have hsw : startBefore.storageWords = before.storageWords := rfl
  have hst : strategyOf startBefore = strategyOf before := by decide +kernel
  have htok : tokenOf startBefore = tokenOf before := by decide +kernel
  have haa : aaOf startBefore = aaOf before := by decide +kernel
  have hbb : bbOf startBefore = bbOf before := by decide +kernel
  have hd : DeployState startBefore := {
    deployment := {
      cdo := ⟨hi.deployment.cdo.1, hi.deployment.cdo.2, hi.deployment.cdo.3,
        hi.deployment.cdo.4, hi.deployment.cdo.5, hi.deployment.cdo.6,
        hi.deployment.cdo.7, hi.deployment.cdo.8, hi.deployment.cdo.9,
        hi.deployment.cdo.10, hi.deployment.cdo.11, hi.deployment.cdo.12,
        hi.deployment.cdo.13⟩
      strategy_token := hi.deployment.2
      aa_minter := hi.deployment.3
      bb_minter := hi.deployment.4
      programmable_zero := hi.deployment.5
      tranche_fresh := hi.deployment.6 }
    underlying := tokenConsistency_of_sw hi.underlying_tokens htok hsw
    strategy := tokenConsistency_of_sw hi.strategy_tokens hst hsw
    initialized := hi.recovery_initialized
    allowances := ⟨hi.allowances.1, hi.allowances.2, hi.allowances.3⟩ }
  have htr : TrancheConsistency startBefore :=
    ⟨tokenConsistency_of_sw hi.tranche_tokens.aa haa hsw,
     tokenConsistency_of_sw hi.tranche_tokens.bb hbb hsw⟩
  have hp := CollectionClosure.InvD_of_inflow_frame hi.closureInvD.1.1.1.phase4 hd
    rfl hst htok haa hbb (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (Nat.le_refl _)
  have hfacts : InvFacts startBefore := {
    deployment := hd.deployment
    underlying_tokens := hd.underlying
    strategy_tokens := hd.strategy
    tranche_tokens := htr
    recovery_initialized := hd.initialized
    allowances := hd.allowances
    checkpoint_aa := hp.2.aa
    checkpoint_bb := hp.2.bb
    fee := hp.2.fee
    apr0_accounting := hp.2.apr0
    apr0_stamps := hp.2.stamp_range
    apr0_closed := hp.2.closed_pool
    no_orphans := hp.2.no_orphans
    instant_bucket := hp.2.instant_epochs
    reserve := hp.2.reserve
    cdo_no_receipts := hp.2.cdo_no_receipts
    running_paused := hi.running_paused
    tranches_distinct := hi.tranches_distinct
    default_phase := ⟨hi.default_phase.1, hi.default_phase.2,
      hi.default_phase.3, hi.default_phase.4⟩
    loss_price_epochs := hi.loss_price_epochs
    running_end_date := hi.running_end_date
    pending_ledger := pendingLedger_of_sw hi.pending_ledger hst hsw
    collected_backing := hi.collected_backing }
  exact ⟨hfacts, by decide +kernel, by unfold APNonempty; decide +kernel,
    by unfold AP3NavBB; decide +kernel⟩

/-- The public start constructor is exercised on a nonempty coherent AA domain. -/
theorem startEpoch_nonvacuous : ∃ t,
    G5PriceDomain startBefore ∧ IdleCDOEpochVariant.startEpoch ctx startBefore = .success () t ∧
    FullLifecyclePriceStep startBefore t ∧ ExtendedPriceEpisode startBefore t := by
  have hok : okB ((IdleCDOEpochVariant.startEpoch ctx).run startBefore) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  cases v
  have call := run_success_iff.mp h
  have hrefS : RefinesPareto ctx startBefore.thisAddress (strategyOf startBefore) (tokenOf startBefore) := by
    have hc : startBefore.thisAddress = cdo := by decide +kernel
    have hs : strategyOf startBefore = strat := by decide +kernel
    have ht : tokenOf startBefore = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  have hnav : lifecycleNoUnregisteredNavDrop ctx startBefore := by
    apply lifecycle_nav_bound_of_formula startBefore_domain.1.deployment hrefS
    decide +kernel
  have st : FullLifecyclePriceStep startBefore t := .startEpoch hrefS hnav call
  exact ⟨t,startBefore_domain,call,st,.cons startBefore_domain st (.nil t)⟩

/-- A positive AA withdrawal request exercises the accounting and burn tail. -/
theorem requestWithdraw_nonvacuous : ∃ t v,
    G5PriceDomain before ∧ (1000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000 aa before = .success v t ∧
    FullLifecyclePriceStep before t ∧ ExtendedPriceEpisode before t := by
  have hok : okB ((IdleCDOEpochVariant.requestWithdraw ctx 1000000 aa).run before) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have call := run_success_iff.mp h
  have st : FullLifecyclePriceStep before t := .requestWithdraw refines (by decide +kernel) nav_bound call
  exact ⟨t,v,domain,by decide +kernel,call,st,.cons domain st (.nil t)⟩
end LifecycleWitness

end ParetoCreditVault.Audit.Verity.Source.G5Price
