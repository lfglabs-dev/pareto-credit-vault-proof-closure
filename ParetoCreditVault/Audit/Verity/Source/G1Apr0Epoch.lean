import ParetoCreditVault.Audit.Verity.Source.G1Apr0PublicDeltas

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Steps StepsCdo Cdo Strategy Invariant Apr0Full Steps.StopValuesSupport

/-- The original strategy deposit effect increments the epoch when the CDO
is running, including zero deposit. Exact EVM addition is asserted here;
strict Nat monotonicity requires the successful checked-addition bound. -/
theorem strategyDepositState_running_epoch {s : ContractState} {cdo : Address}
    (amount : Uint256) (hC : s.readAddrSlot 205 = cdo)
    (hne : s.thisAddress ≠ cdo) (hUT : s.thisAddress ≠ s.readAddrSlot 204)
    (hrunning : s.storageWords (.contractSlot cdo.toNat 286) ≠ 0) :
    (strategyDepositState s amount).readSlot 216 = EVM.Uint256.add (s.readSlot 216) 1 := by
  let pulled := hopEffect s (s.readAddrSlot 204) (fun w => erc20TransferFromState w s.sender s.thisAddress amount)
  have he : pulled.readSlot 216 = s.readSlot 216 :=
    hopEffect_readSlot (natne hUT) (erc20TransferFromState_ownWorld _ _ _ _) 216
  have hr : pulled.storageWords (.contractSlot cdo.toNat 286) =
      s.storageWords (.contractSlot cdo.toNat 286) := by
    apply hopEffect_sw (.contractSlot cdo.toNat 286)
      (by simp [OwnAlias,natne hne.symm]) trivial
    by_cases hc : cdo.toNat = (s.readAddrSlot 204).toNat
    all_goals simp only [toInner,hc,if_true,if_false]
    all_goals apply erc20TransferFromState_sw <;> simp
  have hme : (strategyMint pulled s.sender amount).readSlot 216 = s.readSlot 216 := by
    simpa [strategyMint,mapState,ContractState.readSlot,ContractState.storage,
      ContractState.writeSlot,ContractState.writeMap] using he
  have hmr : (strategyMint pulled s.sender amount).storageWords (.contractSlot cdo.toNat 286) =
      s.storageWords (.contractSlot cdo.toNat 286) := by
    simpa [strategyMint,mapState,ContractState.writeSlot,ContractState.writeMap] using hr
  unfold strategyDepositState
  by_cases hp : amount > 0
  · rw [if_pos hp]
    change ((if (strategyMint pulled s.sender amount).storageWords
      (.contractSlot (s.readAddrSlot 205).toNat 286) != 0 then
      ((strategyMint pulled s.sender amount).writeSlot 213 0).writeSlot 216
        (EVM.Uint256.add ((strategyMint pulled s.sender amount).readSlot 216) 1)
      else (strategyMint pulled s.sender amount).writeSlot 213
        (EVM.Uint256.add ((strategyMint pulled s.sender amount).readSlot 213) amount))).readSlot 216 = _
    rw [hC,hmr]
    simp only [show (s.storageWords (.contractSlot cdo.toNat 286) != 0) = true by simpa using hrunning,
      if_true,ContractState.readSlot_writeSlot_same,hme]
  · rw [if_neg hp,hC]
    simp only [show (s.storageWords (.contractSlot cdo.toNat 286) != 0) = true by simpa using hrunning,
      if_true,ContractState.readSlot_writeSlot_same]

/-- Successful original generated deposit, with running CDO, has the exact
epoch increment derived from its generated summary. No epoch frame is assumed. -/
theorem generated_running_deposit_epoch {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {s t : ContractState} {amount result : Uint256}
    (href : RefinesPareto ctx cdo strat tok)
    (hC : s.readAddrSlot 205 = cdo) (hne : s.thisAddress ≠ cdo)
    (hUT : s.thisAddress ≠ s.readAddrSlot 204)
    (hrunning : s.storageWords (.contractSlot cdo.toNat 286) ≠ 0)
    (hcall : IdleCreditVault.deposit ctx amount s = .success result t) :
    t.readSlot 216 = EVM.Uint256.add (s.readSlot 216) 1 := by
  have hj := (strategy_deposit_success href hC hne hUT hcall).2.2
  rw [stopJrnl_readSlot hj]
  exact strategyDepositState_running_epoch amount hC hne hUT hrunning

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
