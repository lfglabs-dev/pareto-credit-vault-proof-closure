import ParetoCreditVault.Audit.Verity.Source.BackingPending
import ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting

/-!
A-P2 backing, shard B2 (`depositAA` / `depositBB` / `depositDuringEpoch`, base and
keyring planes): `Pending.BackingDeposit` from the accounting-step statement
`BackingShardAccounting.UpdateAccountingBackingNe` (taken as a hypothesis until it lands).

Proof shape. After the skim and the accounting step (`hacc`), the deposit tail
raises the selected tranche's saved NAV by the received underlying (checked add,
`received ≤ amount`), raises the CDO strategy-token balance by `amount` (the strategy
`_mint` checks the supply add at slot 103; with `StratBalLeSupply` the unchecked
balance add at slot 101 cannot wrap) and leaves fees, the fee receiver and the owner
unchanged. A tranche mint leaves a nonzero supply (`MIN_LIQUIDITY` is locked on the
first mint), so `SupplyZeroImpliesNavZero` survives.

Preservation of the premise. `DeployState.strategy` (`TokenConsistency … 101 103`)
implies `StratBalLeSupply`; folding the premise into `BackingInv` would need every
shard to preserve it, which external strategy-token transfers, burns and direct
mints break (see `deployState_of_parkedKeep`, InvariantDeploymentBase).
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardDepositProof
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open BackingDefs

/-- Arithmetic core: the deposit effect on the `BackingInv` observations. -/
theorem backingInv_of_effect {u t : ContractState} (hb : BackingInv u) (amt : Nat)
    (hthis : t.thisAddress = u.thisAddress)
    (huf : unclaimedFeesOf t = unclaimedFeesOf u) (hpm : pendingMgmtFeesOf t = pendingMgmtFeesOf u)
    (hnav : navAAOf t + navBBOf t ≤ navAAOf u + navBBOf u + amt)
    (hsb : stratBalOf t = stratBalOf u + amt)
    (hsz : SupplyZeroImpliesNavZero t)
    (hfr : t.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot =
      u.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot)
    (how : t.readAddrSlot IdleCDOEpochVariant._owner.slot =
      u.readAddrSlot IdleCDOEpochVariant._owner.slot) :
    BackingInv t := by
  have h1 := hb.fees_le
  have h2 := hb.backing
  refine ⟨?_, ?_, hsz, ?_, ?_⟩
  · rw [hpm, huf]; exact h1
  · rw [huf, hpm, hsb]; omega
  · rw [hfr, hthis]; exact hb.feeReceiver_ne
  · rw [how, hthis]; exact hb.owner_ne

/-- No-wrap of the strategy balance add under the checked supply add. -/
theorem stratBal_add_noWrap {bal sup amount : Uint256} (hle : bal.val ≤ sup.val)
    (hm : sup.val + amount.val < Core.Uint256.modulus) :
    (EVM.Uint256.add bal amount).val = bal.val + amount.val :=
  Core.Uint256.addNoWrap (by omega)

end ParetoCreditVault.Audit.Verity.Source.BackingShardDepositProof
