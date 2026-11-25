import ParetoCreditVault.Audit.Verity.Source.BackingPending
import ParetoCreditVault.Audit.Verity.Source.BackingAccountingArithmetic

/-!
Gen-2 Backing, accounting shard. `UpdateAccountingBacking` is the reusable
interface for downstream leaves (deposit, request, stop): `BackingInv` on the
post-skim entry (own cash word zero) plus a successful inner
`_updateAccounting` gives `BackingInv` on the result, with the executing
address, `feeReceiver` and `_owner` kept.

Result: both `UpdateAccountingBacking` and `Pending.BackingAccounting` are
FALSE as stated (kernel-checked below). `CdoWired` does not force
`aa ≠ bb`. When the AA and BB tranche slots alias one token, both
`_virtualPriceAux` calls take the AA branch, so the full gain is credited to
both saved NAVs. Witness: navAA = navBB = 1 and stratBal = 12 (BackingInv
holds, cash word 0) become navAA = navBB = 11 > 12/2. The missing premise is
tranche distinctness, `aa ≠ bb`.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps

/-- Reusable accounting-step backing statement (frozen signature). -/
def UpdateAccountingBacking : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {entry out : ContractState} {flag : Bool},
    RefinesPareto ctx entry.thisAddress strat tok → CdoWired strat tok aa bb entry →
    BackingDefs.BackingInv entry →
    entry.storageWords (.scoped tok.toNat (.map 0 entry.thisAddress)) = 0 →
    IdleCDOEpochVariant._updateAccounting ctx entry = .success flag out →
    BackingDefs.BackingInv out ∧ out.thisAddress = entry.thisAddress ∧
      out.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot =
        entry.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ∧
      out.readAddrSlot IdleCDOEpochVariant._owner.slot =
        entry.readAddrSlot IdleCDOEpochVariant._owner.slot

set_option maxRecDepth 16384

/-- `UpdateAccountingBacking` with the tranche-distinctness premise `aa ≠ bb`
that the aliased-tranche witness below shows to be necessary. -/
def UpdateAccountingBackingNe : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {entry out : ContractState} {flag : Bool},
    RefinesPareto ctx entry.thisAddress strat tok → CdoWired strat tok aa bb entry → aa ≠ bb →
    BackingDefs.BackingInv entry →
    entry.storageWords (.scoped tok.toNat (.map 0 entry.thisAddress)) = 0 →
    IdleCDOEpochVariant._updateAccounting ctx entry = .success flag out →
    BackingDefs.BackingInv out ∧ out.thisAddress = entry.thisAddress ∧
      out.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot =
        entry.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ∧
      out.readAddrSlot IdleCDOEpochVariant._owner.slot =
        entry.readAddrSlot IdleCDOEpochVariant._owner.slot

/-- `Pending.BackingAccounting` with the tranche-distinctness premise `aa ≠ bb`. -/
def BackingAccountingNe : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address} {s t : ContractState},
    RefinesPareto ctx s.thisAddress strat tok → CdoWired strat tok aa bb s → aa ≠ bb →
    BackingDefs.BackingInv s →
    IdleCDOEpochVariant.updateAccounting ctx s = .success () t → BackingDefs.BackingInv t

/-- Wired CDO world whose AA and BB tranche slots name the same token (5). -/
def aliasState : ContractState :=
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
      else if k = .scoped 2 (.addr 204) then 3
      else if k = .scoped 2 (.addr 205) then 4
      else if k = .contractSlot 5 2 then 1
      else if k = .scoped 2 (.map 101 (Core.Address.ofNat 4)) then 12
      else 0 }

abbrev aliasCtx := Links.paretoCtx (Core.Address.ofNat 4) (Core.Address.ofNat 2) (Core.Address.ofNat 3)

def overBacked {α : Type} : ContractResult α → Bool
  | .success _ t => decide (BackingDefs.stratBalOf t < BackingDefs.navAAOf t + BackingDefs.navBBOf t)
  | .revert _ _ => false

theorem alias_refines : RefinesPareto aliasCtx aliasState.thisAddress
    (Core.Address.ofNat 2) (Core.Address.ofNat 3) :=
  pareto_refines _ _ _

theorem alias_wired : CdoWired (Core.Address.ofNat 2) (Core.Address.ofNat 3)
    (Core.Address.ofNat 5) (Core.Address.ofNat 5) aliasState := by
  constructor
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

theorem alias_backing : BackingDefs.BackingInv aliasState := by
  constructor
  · decide +kernel
  · decide +kernel
  · constructor
    · intro h; exact absurd h (by decide +kernel)
    · intro h; exact absurd h (by decide +kernel)
  · decide +kernel
  · decide +kernel

theorem alias_cash :
    aliasState.storageWords (.scoped (Core.Address.ofNat 3).toNat (.map 0 aliasState.thisAddress)) = 0 := by
  decide +kernel

theorem alias_overBacked :
    overBacked (IdleCDOEpochVariant._updateAccounting aliasCtx aliasState) = true := by
  decide +kernel

theorem alias_public_overBacked :
    overBacked (IdleCDOEpochVariant.updateAccounting aliasCtx aliasState) = true := by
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

/-- `UpdateAccountingBacking` is refuted by the aliased-tranche world. -/
theorem updateAccountingBacking_false : ¬ UpdateAccountingBacking := by
  intro H
  obtain ⟨flag, out, hr, hn⟩ := not_backing_of_overBacked alias_overBacked
  exact hn (H alias_refines alias_wired alias_backing alias_cash hr).1

/-- `Pending.BackingAccounting` is refuted by the same world, via the public entry. -/
theorem backingAccounting_false : ¬ Pending.BackingAccounting := by
  intro H
  obtain ⟨u, out, hr, hn⟩ := not_backing_of_overBacked alias_public_overBacked
  cases u
  exact hn (H alias_refines alias_wired alias_backing hr)

/-- The aliasing is the only gap the witness uses: its tranche slots coincide. -/
theorem alias_tranches_eq :
    aliasState.readAddrSlot IdleCDOEpochVariant.AATranche.slot =
      aliasState.readAddrSlot IdleCDOEpochVariant.BBTranche.slot := by
  decide +kernel

end ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting
