import ParetoCreditVault.Audit.Verity.Source.BackingPending
import ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting
import ParetoCreditVault.Audit.Verity.Source.FeeFloorShardDeposit
import ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff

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
open BackingDefs BackingShardAccounting BackingShardWriteOff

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

open ParetoCreditVault.Audit.Verity.Source.Strategy in
open ParetoCreditVault.Audit.Verity.Source.Steps in
open ParetoCreditVault.Audit.Verity.Source.Invariant in
/-- The strategy `deposit` checks the strategy-token supply add (slot 103). -/
theorem strategy_deposit_mint_checked {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {u t : ContractState} {v : Uint256}
    (hUT : u.thisAddress ≠ u.readAddrSlot 204) (hpos : amount > 0)
    (h : IdleCreditVault.deposit ctx amount u = .success v t) :
    ((hopEffect u (u.readAddrSlot 204) (fun w =>
      erc20TransferFromState w u.sender u.thisAddress amount)).readSlot 103).val + amount.val
      < Core.Uint256.modulus := by
  unfold IdleCreditVault.deposit at h
  peel _x s1 hown
  obtain ⟨hs1, hsend⟩ := request_onlyCDO_state hown
  obtain rfl := hs1.symm
  peel snd s2 hsender
  obtain ⟨rfl, hs2⟩ := msgSender_inv hsender
  obtain rfl := hs2.symm
  clear hown hsender
  dsimp only at h
  rw [if_pos hpos] at h
  peel ut s3 hut
  obtain ⟨hut', hs3⟩ := getStorageAddr_inv hut
  obtain rfl := hs3.symm
  subst hut'
  peel self s4 hself
  obtain ⟨rfl, hs4⟩ := contractAddress_inv hself
  obtain rfl := hs4.symm
  peel _y s5 hstf
  unfold IdleCreditVault._safeTransferFrom at hstf
  rw [bindM_success] at hstf
  obtain ⟨ok, s6, hhop, hreq⟩ := hstf
  obtain ⟨-, rfl⟩ := require_inv hreq
  have hJ := hopCall_effect hUT (fun u t w hb => (erc20_transferFrom_success hb).2) hhop
  obtain ⟨e1, c1, r1, rfl⟩ := hJ.exists'
  peel _z s7 hmint
  simpa using strategy_mint_checked hmint

end ParetoCreditVault.Audit.Verity.Source.BackingShardDepositProof
