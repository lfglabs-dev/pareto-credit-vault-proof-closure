import ParetoCreditVault.Audit.Verity.Source.InvInterface
import ParetoCreditVault.Audit.Verity.Source.Loss1Full
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStopFull

/-!
G-2: LOSS-1 (under A-INV-FACTS; zero override; zero APR0 principal).
The independent predicate is unchanged. Receipt sums use the full address
space and the real generated 226 channel. These are allocation theorems;
the original guarantee's other clauses are tracked separately in pending JSON.
The public two-argument `stopEpoch` supplies loss zero; registered positive
loss is exposed by `stopEpochWithDuration`.
-/
namespace ParetoCreditVault.Audit.Verity.Source.G2Loss
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.StepsCdo
open Cdo Strategy

/-- Real current-epoch normal receipts, excluding historical funded epochs. -/
def normalQ (s : ContractState) : Nat :=
  normalEpochBucket s
    (s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.epochNumber.slot))

/-- Field 22 identifies pending with real receipts, including open APR0
principal. It does not identify pending with instant receipts (228/229). -/
theorem ledger_identification (s : ContractState) (hi : InvFacts s)
    (hopen : s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0)
    (hdefault : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) :
    (Loss1Full.pendingBasis s (strategyOf s) (tokenOf s)).val =
      normalQ s + openAPR0Sum s := by
  rw [Loss1Full.pendingBasis_entry (deployment_stopInv hi.deployment)]
  exact hi.pending_ledger hopen hdefault

/-- The full-domain bucket is the existing complete-stop receipt channel. -/
theorem normalQ_channel (s : ContractState) :
    normalQ s = Loss1Full.entryNormalReceiptSum s (strategyOf s)
      (s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.epochNumber.slot)) := rfl

/-- Successful generated stops discharge the open/nondefault guards using
fields 19 and 21; no extra ledger guard premise is introduced. -/
theorem successful_stop_ledger_guards (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr interest loss : Uint256} {t : ContractState}
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t) :
    s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0 ∧
      s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
  have hr := (stopEpoch_entry_success ctx apr interest loss s t hi.deployment.programmable_zero h).1
  refine ⟨hi.running_end_date hr, ?_⟩
  by_contra hd
  exact hr (hi.default_phase.defaulted_stopped hd)

/-- On a successful stop, Q is the actual entry normal + APR0 receipt ledger,
without restricting APR0 principal or override. This is entry identification,
not a claim that APR0 preparation leaves Q unchanged. -/
theorem successful_stop_entry_ledger (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr interest loss : Uint256} {t : ContractState}
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t) :
    (Loss1Full.pendingBasis s (strategyOf s) (tokenOf s)).val =
      normalQ s + openAPR0Sum s := by
  obtain ⟨ho, hd⟩ := successful_stop_ledger_guards s hi h
  exact ledger_identification s hi ho hd

/-- Field 10 discharges the APR0 receipt term when aggregate principal is zero. -/
theorem openAPR0Sum_zero (s : ContractState) (hi : InvFacts s)
    (hd : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hprincipal : s.storageWords (.contractSlot (strategyOf s).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) = 0) : openAPR0Sum s = 0 := by
  have ha := hi.apr0_accounting.1 hd
  change (s.storageWords (.contractSlot (strategyOf s).toNat
    IdleCreditVault.apr0TotalPrincipal.slot)).val = openAPR0Sum s at ha
  rw [hprincipal] at ha
  exact ha.symm

/-- LOSS-1 independent predicate instantiated at actual generated bases.
A-LOSS-ZERO-APR0 is an explicit variant premise, not an invariant change.
Override is syntactically zero. Cash and minted selectors are both covered. -/
theorem internal_allocation (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr loss : Uint256} {t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hprincipal : s.storageWords (.contractSlot (strategyOf s).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hloss : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    Spec.ExplicitLossAllocation loss.val (normalQ s)
      (Loss1Full.activeBasis s (strategyOf s) (tokenOf s)).val
      (normalQ s - (stopLossPreviewValue
        (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
        (strategyOf s) (tokenOf s) loss).1.val)
      (stopLossPreviewValue (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
        (strategyOf s) (tokenOf s) loss).2.val := by
  have hI := deployment_stopInv hi.deployment
  have hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strategyOf s :=
    hi.deployment.cdo.stratTok_eq
  have hC : stratTok s (strategyOf s) IdleCreditVault.idleCDO.slot = s.thisAddress :=
    hi.deployment.cdo.strat_cdo
  have hp := successful_stop_entry_ledger s hi h
  have hz := openAPR0Sum_zero s hi (successful_stop_ledger_guards s hi h).2 hprincipal
  rw [hz, Nat.add_zero] at hp
  by_cases hm : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0
  · have ha := Loss1Full.cash_explicitAllocation href hI hST hC hprincipal hm hloss h
    simpa only [hp] using ha
  · have ha := Loss1Full.minted_explicitAllocation href hI hST hC hprincipal hm hloss h
    simpa only [hp] using ha

/-- Public registered-loss branch: the generated duration wrapper first runs
exactly `_stopEpoch`; subsequent parameter/APR writes do not change its
allocation inputs. No synthetic public loss parameter is added to stopEpoch. -/
theorem stopEpochWithDuration_allocation (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr duration loss : Uint256} {t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hprincipal : s.storageWords (.contractSlot (strategyOf s).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hloss : loss ≠ 0)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr 0 duration loss s = .success () t) :
    Spec.ExplicitLossAllocation loss.val (normalQ s)
      (Loss1Full.activeBasis s (strategyOf s) (tokenOf s)).val
      (normalQ s - (stopLossPreviewValue
        (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
        (strategyOf s) (tokenOf s) loss).1.val)
      (stopLossPreviewValue (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
        (strategyOf s) (tokenOf s) loss).2.val := by
  obtain ⟨u, hu, _⟩ := stopEpoch_duration_success ctx apr 0 duration loss s t h
  exact internal_allocation s hi href hprincipal hloss hu

/-- The ordinary public stop has no registered-loss argument in the source. -/
theorem stopEpoch_loss_zero (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr interest : Uint256} {t : ContractState}
    (h : IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success () t) :
    IdleCDOEpochVariant._stopEpoch ctx apr interest 0 s = .success () t := by
  simpa only [IdleCDOEpochVariant.stopEpoch] using h

/-- Fixed override >1 enforces the source's regime-dependent interest floor
(`expectedEpochInterest` for single-tranche fixed-rate vaults, `pendingWithdrawFees`
otherwise) and preserves the current unscaled APR. This covers nonzero APR0 too,
but is a guard result, not allocation closure. -/
theorem fixed_override_guard (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr interest duration loss : Uint256} {t : ContractState}
    (hoverride : interest > 1)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) :
    (if isSingleTrancheFixedRateValue s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) then
      s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot
     else
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val ≤ interest.val ∧
    apr = s.storageWords (.contractSlot
      (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat IdleCreditVault.unscaledApr.slot) := by
  obtain ⟨u, hu, _⟩ := stopEpoch_duration_success ctx apr interest duration loss s t h
  exact stopEpoch_overrideGuard_success ctx apr interest loss s u
    hi.deployment.programmable_zero hi.deployment.cdo.ne_strat hoverride hu

end ParetoCreditVault.Audit.Verity.Source.G2Loss
