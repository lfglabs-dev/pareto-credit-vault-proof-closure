import ParetoCreditVault.Audit.Verity.Source.Price1Proof
import ParetoCreditVault.Audit.Verity.Source.G2LossWitnessFacts

/-!
# G-5 / PRICE-1-FEES (under A-INV-FACTS, A-P2, A-P3-NAVBB, A-P-NONEMPTY)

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
end ParetoCreditVault.Audit.Verity.Source.G5Price
