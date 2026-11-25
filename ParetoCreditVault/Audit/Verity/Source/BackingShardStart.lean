import ParetoCreditVault.Audit.Verity.Source.BackingPending
import ParetoCreditVault.Audit.Verity.Source.BackingAccountingArithmetic

/-!
Gen-2 Backing, start shard (B5). `Pending.BackingStart` is FALSE as stated
(kernel-checked below). `DeploymentWiring` does not force `aaOf ≠ bbOf`; with
aliased tranches the opening `_updateAccounting` of `startEpoch` credits the
full gain to both saved NAVs (navAA = navBB = 1, stratBal = 12 becomes
navAA = navBB = 11 > 12, and the rest of `startEpoch` succeeds). This is the
same gap as the accounting shard. The minimal missing premise is
`aaOf s ≠ bbOf s` (`BackingStartNe`).
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardStart
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def aliasStart : ContractState :=
  { storageArray := fun _ => []
    msgValue := 0
    blockTimestamp := 0
    knownAddresses := fun _ => Core.FiniteAddressSet.empty
    thisAddress := Core.Address.ofNat 4
    sender := Core.Address.ofNat 1
    storageWords := fun k =>
      if k = .addr 212 then 2
      else if k = .addr 213 then 2
      else if k = .addr 207 then 3
      else if k = .addr 214 then 5
      else if k = .addr 215 then 5
      else if k = .addr 228 then 7
      else if k = .addr 101 then 1
      else if k = .slot 222 then 1
      else if k = .slot 223 then 1
      else if k = .slot 218 then 100000
      else if k = .slot 1211023 then 1
      else if k = .slot 209 then 1000000000000000000
      else if k = .slot 287 then 1
      else if k = .scoped 2 (.addr 201) then 3
      else if k = .scoped 2 (.addr 204) then 3
      else if k = .scoped 2 (.addr 205) then 4
      else if k = .scoped 5 (.addr 5) then 4
      else if k = .contractSlot 5 2 then 1
      else if k = .scoped 2 (.map 101 (Core.Address.ofNat 4)) then 12
      else 0 }

abbrev aliasCtx := Links.paretoCtx (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3)

def overBacked {α : Type} : ContractResult α → Bool
  | .success _ t => decide (BackingDefs.stratBalOf t < BackingDefs.navAAOf t + BackingDefs.navBBOf t)
  | .revert _ _ => false

theorem aliasStart_wiring : Invariant.DeploymentWiring aliasStart := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · rfl
    · rfl
  all_goals decide +kernel

theorem aliasStart_refines : RefinesPareto aliasCtx aliasStart.thisAddress
    (Invariant.strategyOf aliasStart) (Invariant.tokenOf aliasStart) :=
  pareto_refines _ _ _

theorem aliasStart_backing : BackingDefs.BackingInv aliasStart := by
  constructor
  · decide +kernel
  · decide +kernel
  · constructor
    · intro h; exact absurd h (by decide +kernel)
    · intro h; exact absurd h (by decide +kernel)
  · decide +kernel
  · decide +kernel

theorem aliasStart_overBacked :
    overBacked (IdleCDOEpochVariant.startEpoch aliasCtx aliasStart) = true := by
  decide +kernel

theorem not_backing_of_overBacked {α : Type} {r : ContractResult α}
    (h : overBacked r = true) : ∃ v t, r = .success v t ∧ ¬ BackingDefs.BackingInv t := by
  cases r with
  | success v t =>
    refine ⟨v, t, rfl, fun hb => ?_⟩
    have hl := hb.navSum_le
    have hg : BackingDefs.stratBalOf t < BackingDefs.navAAOf t + BackingDefs.navBBOf t := by
      simpa [overBacked] using h
    omega
  | «revert» m t => simp [overBacked] at h

/-- B5 is false as stated: aliased tranches (`aaOf = bbOf`) let the opening
`_updateAccounting` credit the whole gain to both saved NAVs. -/
theorem backingStart_false : ¬ Pending.BackingStart := by
  intro H
  obtain ⟨u, t, hr, hn⟩ := not_backing_of_overBacked aliasStart_overBacked
  cases u
  exact hn (H aliasStart_wiring aliasStart_refines aliasStart_backing hr)

/-- The only gap used: the witness's tranche slots coincide. -/
theorem aliasStart_tranches_eq : Invariant.aaOf aliasStart = Invariant.bbOf aliasStart := by
  decide +kernel

/-- B5 with the minimal missing premise, tranche distinctness. -/
def BackingStartNe : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {s t : ContractState},
    Invariant.DeploymentWiring s → Invariant.aaOf s ≠ Invariant.bbOf s →
    RefinesPareto ctx s.thisAddress (Invariant.strategyOf s) (Invariant.tokenOf s) →
    BackingDefs.BackingInv s →
    IdleCDOEpochVariant.startEpoch ctx s = .success () t → BackingDefs.BackingInv t

end ParetoCreditVault.Audit.Verity.Source.BackingShardStart
