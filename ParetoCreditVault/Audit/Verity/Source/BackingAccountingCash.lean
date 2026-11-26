import ParetoCreditVault.Audit.Verity.Source.BackingDefs
import ParetoCreditVault.Audit.Verity.Source.Steps.HopFrame
import ParetoCreditVault.Audit.Verity.Source.Steps.Projections

/-!
Cash-aware accounting backing: a successful `IdleCDOEpochVariant._updateAccounting`
preserves `navAA + navBB + (uf - pmf) ≤ stratBal + tokenBal` (strategy shares plus
idle underlying cash), together with the other `BackingInv` fields.

Status: WIP.
-/

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

namespace ParetoCreditVault.Audit.Verity.Source.BackingAccountingCash
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.BackingDefs

/-- `BackingInv` with the backing bound widened by the CDO's idle underlying cash. -/
structure CashInv (s : ContractState) : Prop where
  fees_le : pendingMgmtFeesOf s ≤ unclaimedFeesOf s
  backing : navAAOf s + navBBOf s + (unclaimedFeesOf s - pendingMgmtFeesOf s) ≤
    stratBalOf s + tokenBalOf s
  supplyZero : SupplyZeroImpliesNavZero s
  feeReceiver_ne : s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ s.thisAddress
  owner_ne : s.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ s.thisAddress

theorem CashInv.of_backingInv {s : ContractState} (h : BackingInv s) : CashInv s :=
  ⟨h.fees_le, Nat.le_trans h.backing (Nat.le_add_right _ _), h.supplyZero, h.feeReceiver_ne,
    h.owner_ne⟩

/-- Main lemma: `_updateAccounting` preserves the cash-aware backing invariant. -/
theorem updateAccounting_cash {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {entry out : ContractState} {flag : Bool}
    (href : RefinesPareto ctx entry.thisAddress strat tok) (hw : CdoWired strat tok aa bb entry)
    (hab : aa ≠ bb) (hb : CashInv entry)
    (h : IdleCDOEpochVariant._updateAccounting ctx entry = .success flag out) :
    CashInv out ∧ out.thisAddress = entry.thisAddress ∧
      out.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot =
        entry.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ∧
      out.readAddrSlot IdleCDOEpochVariant._owner.slot =
        entry.readAddrSlot IdleCDOEpochVariant._owner.slot := by
  sorry

end ParetoCreditVault.Audit.Verity.Source.BackingAccountingCash
