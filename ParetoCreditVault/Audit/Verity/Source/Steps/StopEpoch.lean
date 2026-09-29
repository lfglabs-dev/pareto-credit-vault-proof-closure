import ParetoCreditVault.Audit.Verity.Source.StepsCdo
import ParetoCreditVault.Audit.Verity.Source.StepsLinks
import ParetoCreditVault.Audit.Verity.Source.Fidelity

/-!
Step summaries for the generated epoch-stop implementation.
The helper lemmas below are shared by the cash and minted-interest paths.
-/

namespace ParetoCreditVault.Audit.Verity.Source.Steps

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.StepsCdo

/-- In the non-programmable scope, resolution preserves the supplied interest
argument and the entire state, including the close sentinel. -/
theorem stopEpoch_resolveInterest_success
    (ctx : Contracts.ExecutableCallContext) (i : Uint256) (s : ContractState)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0) :
    IdleCDOEpochVariant._resolveStopEpochInterest ctx i s =
      ContractResult.success i s := by
  simp [IdleCDOEpochVariant._resolveStopEpochInterest, getStorage,
    Verity.bind, Bind.bind, Pure.pure, Verity.pure, hpb]

/-- Interest resolution has an empty frame in the CDO wiring invariant. -/
theorem stopEpoch_resolveInterest_frame
    (strat tok : Address) (keep : Nat → Prop)
    (ctx : Contracts.ExecutableCallContext) (i : Uint256) :
    Hoare (cdoFrm strat tok keep) (IdleCDOEpochVariant._resolveStopEpochInterest ctx i) := by
  intro s v t hI h
  rw [stopEpoch_resolveInterest_success ctx i s hI.pb0] at h
  cases h
  exact ⟨(cdoFrm strat tok keep).refl s, hI⟩

open ParetoCreditVault.Audit.Verity.Source.Strategy

/-- The strategy APR setter changes exactly `lastApr` when it succeeds. -/
theorem stopEpoch_setApr_success (a : Uint256) (s t : ContractState)
    (h : IdleCreditVault.setApr a s = ContractResult.success () t) :
    t = s.writeSlot IdleCreditVault.lastApr.slot a := by
  simp only [IdleCreditVault.setApr, bind_assoc_c, pure_bind_c] at h
  peel cdo s1 h1
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h1
  subst s1
  peel u s2 h2
  have hs2 : s2 = s := by
    split at h2
    · obtain ⟨sender, s3, h3, h2⟩ := bindM_success.mp h2
      obtain ⟨rfl, e⟩ := msgSender_inv h3
      subst s3
      obtain ⟨manager, s4, h4, h2⟩ := bindM_success.mp h2
      obtain ⟨rfl, e⟩ := getStorageAddr_inv h4
      subst s4
      split at h2
      · exact False.elim (revertCustomError_not_success h2)
      · exact (pure_success.mp h2).2.symm
    · exact (pure_success.mp h2).2.symm
  subst s2
  peel maxApr s3 h3
  obtain ⟨rfl, e⟩ := getStorage_inv h3
  subst s3
  peel u2 s4 h4
  have hs4 : s4 = s := by
    split at h4
    · exact False.elim (revertCustomError_not_success h4)
    · exact (pure_success.mp h4).2.symm
  subst s4
  exact setStorage_inv h

/-- The next-epoch APR write preserves every field except the strategy's two
APR slots. The quotient uses the source multiplication/division order. -/
theorem stopEpoch_setAprsWithBuffer_success (a d b : Uint256) (s t : ContractState)
    (h : IdleCreditVault.setAprsWithBuffer a d b s = ContractResult.success () t) :
    ∃ scaled : Uint256,
      scaled.val = (if d = 0 then a.val else a.val * (d.val + b.val) / d.val) ∧
      t = (s.writeSlot IdleCreditVault.unscaledApr.slot a).writeSlot
        IdleCreditVault.lastApr.slot scaled := by
  simp only [IdleCreditVault.setAprsWithBuffer, bind_assoc_c, pure_bind_c] at h
  peel u s1 h1
  have hs1 := setStorage_inv h1
  subst s1
  split at h
  · rename_i hd
    refine ⟨a, ?_, stopEpoch_setApr_success _ _ _ h⟩
    simp only [beq_iff_eq] at hd
    rw [if_pos hd]
  · rename_i hd
    peel period s2 h2
    obtain ⟨hp, e⟩ := addU_success.mp h2
    subst s2
    peel prod s3 h3
    obtain ⟨hm, e⟩ := mulU_success.mp h3
    subst s3
    peel scaled s4 h4
    obtain ⟨hq, e⟩ := divU_success.mp h4
    subst s4
    refine ⟨scaled, ?_, stopEpoch_setApr_success _ _ _ h⟩
    simp only [beq_iff_eq] at hd
    rw [if_neg hd, (safeDivU_some hq).2, (safeMulU_some hm).1,
      (safeAddU_some hp).1]

/-- Writing the next strategy APR preserves the CDO wiring and all of its
scalar accounting slots; the two APR writes live in the strategy world. -/
theorem stopEpoch_setScaledApr_frame (strat tok : Address) (keep : Nat → Prop)
    (a : Uint256) :
    Hoare (cdoFrm strat tok keep) (IdleCDOEpochVariant._setScaledApr a) := by
  intro s v t hI h
  simp only [IdleCDOEpochVariant._setScaledApr,
    IdleCDOEpochVariant._strategySetAprsWithBuffer, bind_assoc_c, pure_bind_c] at h
  peel strategy s1 h1
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h1
  subst s1
  peel duration s2 h2
  obtain ⟨rfl, e⟩ := getStorage_inv h2
  subst s2
  peel buffer s3 h3
  obtain ⟨rfl, e⟩ := getStorage_inv h3
  subst s3
  rw [hI.strat_eq] at h
  exact cdo_hop_strategy (fun x => StepsStrategy.setAprsWithBuffer_frame x a _ _)
    s v t hI h

/-- The CDO's next-epoch APR helper writes the requested APR and its duration
scaling into the parked strategy world. -/
theorem stopEpoch_setScaledApr_success (strat tok : Address) (a : Uint256)
    (s t : ContractState) (hI : (cdoFrm strat tok (fun _ => True)).I s)
    (h : IdleCDOEpochVariant._setScaledApr a s = ContractResult.success () t) :
    t.storageWords (.contractSlot strat.toNat IdleCreditVault.unscaledApr.slot) = a ∧
    (t.storageWords (.contractSlot strat.toNat IdleCreditVault.lastApr.slot)).val =
      (if s.readSlot IdleCDOEpochVariant.epochDuration.slot = 0 then a.val
       else a.val * ((s.readSlot IdleCDOEpochVariant.epochDuration.slot).val +
         (s.readSlot IdleCDOEpochVariant.bufferPeriod.slot).val) /
         (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val) := by
  simp only [IdleCDOEpochVariant._setScaledApr,
    IdleCDOEpochVariant._strategySetAprsWithBuffer, bind_assoc_c, pure_bind_c] at h
  peel strategy s1 h1
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h1
  subst s1
  peel duration s2 h2
  obtain ⟨rfl, e⟩ := getStorage_inv h2
  subst s2
  peel buffer s3 h3
  obtain ⟨rfl, e⟩ := getStorage_inv h3
  subst s3
  rw [hI.strat_eq] at h
  obtain ⟨r, hr, rfl⟩ := (hopCall_success hI.this_ne_strat).mp h
  obtain ⟨scaled, hv, rfl⟩ := stopEpoch_setAprsWithBuffer_success _ _ _ _ _ hr
  rw [ContractState.exitHop_contractSlot_callee,
    ContractState.exitHop_contractSlot_callee]
  constructor
  · change ((s.enterHop s.thisAddress strat).writeSlot IdleCreditVault.unscaledApr.slot a
      |>.writeSlot IdleCreditVault.lastApr.slot scaled).readSlot IdleCreditVault.unscaledApr.slot = a
    rw [ContractState.readSlot_writeSlot_other _ (by decide),
      ContractState.readSlot_writeSlot_same]
  · change (((s.enterHop s.thisAddress strat).writeSlot IdleCreditVault.unscaledApr.slot a
      |>.writeSlot IdleCreditVault.lastApr.slot scaled).readSlot IdleCreditVault.lastApr.slot).val = _
    rw [ContractState.readSlot_writeSlot_same]
    exact hv

end ParetoCreditVault.Audit.Verity.Source.Steps
