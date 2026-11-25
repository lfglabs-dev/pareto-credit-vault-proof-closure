import ParetoCreditVault.Audit.Verity.Source.BackingShardStart

/-!
Gen-2 Backing, stop shard (B6). With the original `CdoWired` both conjuncts
of `Pending.BackingStop` were FALSE, by the same aliased-tranche gap as
B5 and the accounting shard. The running copy of `aliasStart`
(isEpochRunning = 1, end date 0) satisfies wiring, refinement and
`BackingInv`, and the `_updateAccounting` inside `_stopEpoch` leaves
navAA = navBB = 11 > stratBal = 12 / 2. The minimal missing premise
`aaOf s ≠ bbOf s` is now `CdoWired.aa_ne_bb` (SPEC-CHANGES §9): the witness
is excluded and `BackingStopNe` discharges `Pending.BackingStop`
(`backingStop_of_ne`).
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardStop
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open BackingShardStart

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def aliasRunning : ContractState := aliasStart.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 1

theorem aliasRunning_not_wiring : ¬ Invariant.DeploymentWiring aliasRunning :=
  fun hw => hw.cdo.aa_ne_bb (by decide +kernel)

theorem aliasRunning_refines : RefinesPareto aliasCtx aliasRunning.thisAddress
    (Invariant.strategyOf aliasRunning) (Invariant.tokenOf aliasRunning) :=
  pareto_refines _ _ _

theorem aliasRunning_backing : BackingDefs.BackingInv aliasRunning := by
  constructor
  · decide +kernel
  · decide +kernel
  · constructor
    · intro h; exact absurd h (by decide +kernel)
    · intro h; exact absurd h (by decide +kernel)
  · decide +kernel
  · decide +kernel

theorem aliasRunning_tranches_eq : Invariant.aaOf aliasRunning = Invariant.bbOf aliasRunning := by
  decide +kernel

theorem stop_overBacked :
    overBacked (IdleCDOEpochVariant.stopEpoch aliasCtx 0 0 aliasRunning) = true := by
  decide +kernel

theorem stopWithDuration_overBacked :
    overBacked (IdleCDOEpochVariant.stopEpochWithDuration aliasCtx 0 0 1 0 aliasRunning) = true := by
  decide +kernel

/-- B6 with the minimal missing premise, tranche distinctness. -/
def BackingStopNe : Prop :=
  (∀ {ctx : Contracts.ExecutableCallContext} {apr interest : Uint256} {s t : ContractState},
    Invariant.DeploymentWiring s → Invariant.aaOf s ≠ Invariant.bbOf s →
    RefinesPareto ctx s.thisAddress (Invariant.strategyOf s) (Invariant.tokenOf s) →
    BackingDefs.BackingInv s →
    IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success () t → BackingDefs.BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {apr interest duration loss : Uint256}
    {s t : ContractState},
    Invariant.DeploymentWiring s → Invariant.aaOf s ≠ Invariant.bbOf s →
    RefinesPareto ctx s.thisAddress (Invariant.strategyOf s) (Invariant.tokenOf s) →
    BackingDefs.BackingInv s →
    IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t →
    BackingDefs.BackingInv t)

theorem backingStop_of_ne (H : BackingStopNe) : Pending.BackingStop :=
  ⟨fun hw href hb hr => H.1 hw hw.cdo.aa_ne_bb href hb hr,
   fun hw href hb hr => H.2 hw hw.cdo.aa_ne_bb href hb hr⟩

end ParetoCreditVault.Audit.Verity.Source.BackingShardStop
