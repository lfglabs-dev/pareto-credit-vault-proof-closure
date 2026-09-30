import ParetoCreditVault.Audit.Verity.Source.StepsCdo
import ParetoCreditVault.Audit.Verity.Source.Steps.Deposit
import ParetoCreditVault.Audit.Verity.Source.Price1Proof
import ParetoCreditVault.Audit.Verity.Source.Fidelity

/-!
M4 deployment-invariant components. All observations below are observations
of the generated contract state, including the parked tranche/strategy worlds.
Receipt accounting and the full `Inv` closure are not claimed by this module yet.
-/
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy

abbrev strategyOf (s : ContractState) : Address :=
  s.readAddrSlot IdleCDOEpochVariant.strategy.slot
abbrev tokenOf (s : ContractState) : Address :=
  s.readAddrSlot IdleCDOEpochVariant.token.slot
abbrev aaOf (s : ContractState) : Address :=
  s.readAddrSlot IdleCDOEpochVariant.AATranche.slot
abbrev bbOf (s : ContractState) : Address :=
  s.readAddrSlot IdleCDOEpochVariant.BBTranche.slot

def parkedAddr (s : ContractState) (a : Address) (n : Nat) : Address :=
  wordToAddress (s.storageWords (.scoped a.toNat (.addr n)))

/-- Deployment wiring, including tranche minters and both strategy token
fields. The token fields refer to the same underlying token. The excluded
programmable-borrower variant is recorded explicitly. -/
structure DeploymentWiring (s : ContractState) : Prop where
  cdo : Steps.CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s
  strategy_token : parkedAddr s (strategyOf s) IdleCreditVault.token.slot = tokenOf s
  aa_minter : parkedAddr s (aaOf s) Tokens.IdleCDOTranche.minter.slot = s.thisAddress
  bb_minter : parkedAddr s (bbOf s) Tokens.IdleCDOTranche.minter.slot = s.thisAddress
  programmable_zero : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0

/-- A-P1 for a specified tranche: nonempty real token supply and checkpoint
coherence, with natural-number multiplication (no word wraparound). -/
def Checkpoint (s : ContractState) (tr : Address) (price nav : Nat) : Prop :=
  0 < (Price1Proof.supplyOf s tr).val ∧
  (s.readSlot price).val * (Price1Proof.supplyOf s tr).val ≤
    (s.readSlot nav).val * 10 ^ 18

/-- A-P1 for both tranches and the A-P3 bounds consumed by PRICE-1. In
particular this predicate is not asserted on an empty BB tranche. -/
structure PriceConjuncts (s : ContractState) : Prop where
  aa : Checkpoint s (aaOf s) IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot
  bb : Checkpoint s (bbOf s) IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot
  fee : (s.readSlot IdleCDOEpochVariant.fee.slot).val ≤ IdleCDOCreditVault.FULL_ALLOC.val
  navBB_int256 : (s.readSlot IdleCDOEpochVariant.lastNAVBB.slot).val < 2 ^ 255

/-- The M3a-2 wiring hypothesis follows directly from deployment wiring. -/
theorem deployment_cdoWired {s : ContractState} (h : DeploymentWiring s) :
    Steps.CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s := h.cdo

/-- Bridge to the M3b per-call CDO frame's invariant. This is only the
frame's state predicate; it is not a composed stopEpoch preservation proof. -/
theorem deployment_cdoFrm {s : ContractState} (h : DeploymentWiring s) (keep : Nat → Prop) :
    (StepsCdo.cdoFrm (strategyOf s) (tokenOf s) keep).I s := by
  refine ⟨h.cdo.strat_eq, h.cdo.tok_eq, h.cdo.ne_strat, h.cdo.ne_tok,
    h.cdo.strat_ne_tok.symm, ?_, h.programmable_zero⟩
  constructor
  · change (parkedAddr s (strategyOf s) IdleCreditVault.token.slot).toNat ≠ s.thisAddress.toNat
    rw [h.strategy_token]
    exact Steps.natne h.cdo.ne_tok.symm
  · change (parkedAddr s (strategyOf s) IdleCreditVault.underlyingToken.slot).toNat ≠ s.thisAddress.toNat
    change (wordToAddress (s.storageWords (.scoped (strategyOf s).toNat (.addr 204)))).toNat ≠ _
    rw [h.cdo.strat_tok]
    exact Steps.natne h.cdo.ne_tok.symm

/-- The checkpoint observes exactly the supply returned by the generated
tranche-supply read, not an adversary word or a CDO-local supply. -/
theorem checkpoint_realSupply {s : ContractState} (h : DeploymentWiring s) :
    IdleCDOEpochVariant._trancheSupply (aaOf s) s =
      .success (Price1Proof.supplyOf s (aaOf s)) {s with returndata := []} := by
  rw [Fidelity.trancheSupply_reads_tranche_totalSupply _ _ h.cdo.ne_aa]
  simp [Price1Proof.supplyOf, h.cdo.ne_aa, Tokens.IdleCDOTranche._totalSupply]

/-- Discharge the state-shape assumptions used by the existing PRICE-1
proof. A-P2 remains a separate observation assumption. -/
theorem priceConjuncts_priceBounds {s : ContractState} (h : PriceConjuncts s) :
    Price1Proof.PriceBounds s :=
  ⟨h.aa.1, h.aa.2, h.fee, h.navBB_int256⟩

/-! CE-4 witness: the deposit receives interest-bearing shares against a
checkpoint whose expected-interest word is zero. This uses the merged
post-state summary and kernel evaluation, never a replacement program. -/
namespace CE4
open Steps Steps.Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := epochDD.writeContractSlot aa.toNat 2 1000000000000000000000
  let s := s.writeContractSlot strat.toNat IdleCreditVault.lastApr.slot 10000000000000000000
  s.writeContractSlot strat.toNat IdleCreditVault.unscaledApr.slot 10000000000000000000

theorem before_wired : CdoWired strat tok aa bb before :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem before_checkpoint : Checkpoint before aa priceAASlot lastNAVAASlot := by
  unfold Checkpoint
  decide +kernel

def succeeds : Bool := okB ((IdleCDOEpochVariant.depositDuringEpoch ctx 1000000 aa).run before)

theorem succeeds_true : succeeds = true := by decide +kernel

theorem summary_breaks_checkpoint :
    ¬ Checkpoint (ddState before strat tok aa 1000000) aa priceAASlot lastNAVAASlot := by
  unfold Checkpoint
  decide +kernel

end CE4

/-- Kernel witness of a successful generated depositDuringEpoch that starts
with A-P1 and ends without A-P1, under the merged summary's actual wiring
and refinement hypotheses. -/
theorem depositDuringEpoch_can_break_AP1 :
    ∃ s t v, Steps.RefinesPareto Steps.Witness.ctx s.thisAddress Steps.Witness.strat Steps.Witness.tok ∧
      Steps.CdoWired Steps.Witness.strat Steps.Witness.tok Steps.Witness.aa Steps.Witness.bb s ∧
      Checkpoint s Steps.Witness.aa Steps.priceAASlot Steps.lastNAVAASlot ∧
      IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t ∧
      ¬ Checkpoint t Steps.Witness.aa Steps.priceAASlot Steps.lastNAVAASlot := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB CE4.succeeds_true
  have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hkey : CE4.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
  have hJ := (Steps.depositDuringEpoch_success href CE4.before_wired hkey h).2.2.2.2
  refine ⟨CE4.before, t, v, href, CE4.before_wired, CE4.before_checkpoint, h, ?_⟩
  intro hc
  apply CE4.summary_breaks_checkpoint
  rw [hJ] at hc
  exact hc

end ParetoCreditVault.Audit.Verity.Source.Invariant
