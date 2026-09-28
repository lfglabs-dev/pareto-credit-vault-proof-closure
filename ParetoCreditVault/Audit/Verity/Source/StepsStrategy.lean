import ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault
import ParetoCreditVault.Audit.Common.Exec

/-!
Frame lemmas for the strategy (`IdleCreditVault`) and ERC-20 bodies that the
CDO enters through mutable hops (`Contract.hopCall`).

Each lemma says: a successful run of the callee body, started with
`thisAddress ≠ x` and with every token address it hops into different from
`x`, leaves the PARKED storage world of contract `x` untouched
(`KeyAgree (· ≠ x)`). With `x` the CDO this is exactly the premise of
`Exec.hopCall_plain`: the CDO's own slots, address slots and mappings are
restored unchanged by the hop, whatever the callee did to its own world.

The ERC-20 bodies only write their own plain mapping channels, so they
satisfy `KeyAgree A` for every `A`.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ParetoCreditVault.Audit.Verity.Source.StepsStrategy

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Strategy


/-- Parked world of contract `x` (a contract id). -/
abbrev Keeps (x : Address) := KeyAgree (fun c => c ≠ x.toNat)

theorem erc20_transfer_ka (A : Nat → Prop) (dst : Address) (amt : Uint256) (s t : ContractState)
    (v : Bool) (h : Tokens.ERC20.transfer dst amt s = ContractResult.success v t) : KeyAgree A s t := by
  simp only [Tokens.ERC20.transfer, Tokens.ERC20._transfer, Tokens.ERC20._beforeTokenTransfer,
    Tokens.ERC20._afterTokenTransfer, bind_assoc_c, pure_bind_c, ite_bind_c] at h
  vrun
  all_goals ka_close

theorem erc20_transferFrom_ka (A : Nat → Prop) (src dst : Address) (amt : Uint256)
    (s t : ContractState) (v : Bool)
    (h : Tokens.ERC20.transferFrom src dst amt s = ContractResult.success v t) : KeyAgree A s t := by
  simp only [Tokens.ERC20.transferFrom, Tokens.ERC20._spendAllowance, Tokens.ERC20._approve,
    Tokens.ERC20._transfer, Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    bind_assoc_c, pure_bind_c, ite_bind_c] at h
  vrun
  all_goals ka_close

/-- Hop into the ERC-20 `transfer` from a contract other than `x`, at a
target other than `x`. -/
theorem hop_transfer_keeps {x callee dst : Address} {amt : Uint256} {s r : ContractState} {v : Bool}
    (hthis : s.thisAddress.toNat ≠ x.toNat) (hc : callee.toNat ≠ x.toNat)
    (h : Contract.hopCall callee (Tokens.ERC20.transfer dst amt) s = ContractResult.success v r) :
    Keeps x s r :=
  hopCall_keyAgree_gen hthis hc (fun _ _ _ hw => erc20_transfer_ka _ _ _ _ _ _ hw) h

theorem hop_transferFrom_keeps {x callee src dst : Address} {amt : Uint256} {s r : ContractState}
    {v : Bool} (hthis : s.thisAddress.toNat ≠ x.toNat) (hc : callee.toNat ≠ x.toNat)
    (h : Contract.hopCall callee (Tokens.ERC20.transferFrom src dst amt) s =
      ContractResult.success v r) : Keeps x s r :=
  hopCall_keyAgree_gen hthis hc (fun _ _ _ hw => erc20_transferFrom_ka _ _ _ _ _ _ _ hw) h

theorem readAddrSlot_writeSlot_eq (s : ContractState) (n m : Nat) (v : Uint256) :
    (s.writeSlot n v).readAddrSlot m = s.readAddrSlot m := readAddrSlot_writeSlot s n m v

theorem sendInterestAndDeposits_keeps (x : Address) (ctx : Contracts.ExecutableCallContext)
    (amt : Uint256) (s t : ContractState) (v : Unit)
    (hthis : s.thisAddress.toNat ≠ x.toNat)
    (htok : (s.readAddrSlot IdleCreditVault.token.slot).toNat ≠ x.toNat)
    (h : IdleCreditVault.sendInterestAndDeposits ctx amt s = ContractResult.success v t) : Keeps x s t := by
  simp only [IdleCreditVault.sendInterestAndDeposits, IdleCreditVault._onlyIdleCDO, IdleCreditVault._safeTransfer,
    bind_assoc_c, pure_bind_c, ite_bind_c] at h
  vrun
  all_goals first | ka_close | skip
  have hK := hop_transfer_keeps hthis htok hs
  ka_close

theorem collectInstantWithdrawFunds_keeps (x : Address) (ctx : Contracts.ExecutableCallContext)
    (amt : Uint256) (s t : ContractState) (v : Unit)
    (hthis : s.thisAddress.toNat ≠ x.toNat)
    (htok : (s.readAddrSlot IdleCreditVault.underlyingToken.slot).toNat ≠ x.toNat)
    (h : IdleCreditVault.collectInstantWithdrawFunds ctx amt s = ContractResult.success v t) : Keeps x s t := by
  simp only [IdleCreditVault.collectInstantWithdrawFunds, IdleCreditVault._onlyIdleCDO, IdleCreditVault._safeTransferFrom,
    bind_assoc_c, pure_bind_c, ite_bind_c] at h
  vrun
  all_goals first | ka_close | skip
  have hK := hop_transferFrom_keeps (x := x) (by exact hthis) (by simpa [readAddrSlot_writeSlot] using htok) hs
  ka_close

theorem collectWithdrawFunds_keeps (x : Address) (ctx : Contracts.ExecutableCallContext)
    (amt : Uint256) (s t : ContractState) (v : Unit)
    (hthis : s.thisAddress.toNat ≠ x.toNat)
    (htok : (s.readAddrSlot IdleCreditVault.underlyingToken.slot).toNat ≠ x.toNat)
    (h : IdleCreditVault.collectWithdrawFunds ctx amt s = ContractResult.success v t) : Keeps x s t := by
  simp only [IdleCreditVault.collectWithdrawFunds, IdleCreditVault._onlyIdleCDO, IdleCreditVault._safeTransferFrom,
    bind_assoc_c, pure_bind_c, ite_bind_c] at h
  vrun
  all_goals first | ka_close | skip
  all_goals
    have hK := hop_transferFrom_keeps (x := x) hthis
      (by simpa [readAddrSlot_writeSlot, ContractState.readAddrSlot, ContractState.storageAddr,
        ContractState.writeMapUint] using htok) hs
    ka_close
