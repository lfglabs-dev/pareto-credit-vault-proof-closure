import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Commit
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Strategy

theorem apr0CommitState_principal (s : ContractState) (principal net : Uint256) :
    (apr0CommitState s principal net).readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0 := by
  unfold apr0CommitState
  exact ContractState.readSlot_writeSlot_same _ _ _

theorem apr0CommitState_pending (s : ContractState) (principal net : Uint256) :
    (apr0CommitState s principal net).readSlot IdleCreditVault.pendingWithdraws.slot =
      if net != 0 then EVM.Uint256.add (s.readSlot IdleCreditVault.pendingWithdraws.slot) net
      else s.readSlot IdleCreditVault.pendingWithdraws.slot := by
  unfold apr0CommitState
  split <;> simp [ContractState.readSlot, ContractState.writeSlot, ContractState.writeMapUint, ContractState.storage, IdleCreditVault.pendingWithdraws, IdleCreditVault.apr0TotalPrincipal]

theorem apr0CommitState_rate (s : ContractState) (principal net : Uint256) :
    (apr0CommitState s principal net).readMapUint IdleCreditVault.apr0RateByEpoch.slot
      (s.readSlot IdleCreditVault.epochNumber.slot) =
      if net != 0 then EVM.Uint256.div (EVM.Uint256.mul net 1000000000000000000) principal
      else s.readMapUint IdleCreditVault.apr0RateByEpoch.slot (s.readSlot IdleCreditVault.epochNumber.slot) := by
  unfold apr0CommitState
  split <;> simp [ContractState.readMapUint, ContractState.writeSlot, ContractState.writeMapUint, ContractState.storageMapUint, IdleCreditVault.pendingWithdraws, IdleCreditVault.apr0TotalPrincipal]

end ParetoCreditVault.Audit.Verity.Source.Steps
