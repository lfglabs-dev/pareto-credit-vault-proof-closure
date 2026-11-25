import ParetoCreditVault.Audit.Verity.Source.BackingPending
import ParetoCreditVault.Audit.Verity.Source.BackingAccountingArithmetic

/-!
Gen-2 Backing, accounting shard. `UpdateAccountingBacking` is the reusable
interface for downstream leaves (deposit, request, stop): `BackingInv` on the
post-skim entry (own cash word zero) plus a successful inner
`_updateAccounting` gives `BackingInv` on the result, with the executing
address, `feeReceiver` and `_owner` kept. WIP: the statement is fixed; its
proof `updateAccounting_backing` lands in a follow-up commit.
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

end ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting
