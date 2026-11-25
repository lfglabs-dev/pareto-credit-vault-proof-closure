import ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting
import ParetoCreditVault.Audit.Verity.Source.BackingShardRequest
import ParetoCreditVault.Audit.Verity.Source.Interest1Stop

/-!
Gen-2 Backing, B4 (`Pending.BackingWriteOff`). WIP.

On base 20f325cc `CdoWired` carries `aa_ne_bb`, so `Pending.BackingWriteOff` needs no
separate tranche-distinctness premise. The accounting step is still an open interface
(`BackingShardAccounting.UpdateAccountingBacking`), used as the hypothesis `hacc`.

Proof plan (open): skim keeps `BackingInv` and zeroes the cash word; `hacc` gives
`BackingInv U`; `_withdrawOps` lowers the tranche NAV by `und` (checked subtraction, so
`und ≤ nav ≤ stratBal`); the strategy burn lowers `stratBal` by the same `und` without
wrap; fees and address slots are framed. `StratBalLeSupply` is not needed: the burn is
a subtraction bounded by the saved NAV.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Invariant
open BackingDefs BackingShardAccounting

/-- Arithmetic core of B4: the NAV and the strategy balance drop by the same `und`. -/
theorem writeOff_backing_arith (navT navO feeGap bal und : Nat)
    (hle : und ≤ navT) (h : navT + navO + feeGap ≤ bal) :
    (navT - und) + navO + feeGap ≤ bal - und := by
  omega

/-- The same, with the tranche order swapped. -/
theorem writeOff_backing_arith' (navO navT feeGap bal und : Nat)
    (hle : und ≤ navT) (h : navO + navT + feeGap ≤ bal) :
    navO + (navT - und) + feeGap ≤ bal - und := by
  omega

/-- No wrap in the strategy burn: `und ≤ stratBal`. -/
theorem writeOff_burn_le (navT navO feeGap bal und : Nat)
    (hle : und ≤ navT) (h : navT + navO + feeGap ≤ bal) : und ≤ bal := by
  omega

/-- Supply-zero core: burning the whole supply converts to the whole saved NAV. -/
theorem writeOff_full_burn (supply nav : Nat) (hs : 0 < supply) :
    supply * nav / supply = nav :=
  Nat.mul_div_cancel_left nav hs

end ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff
