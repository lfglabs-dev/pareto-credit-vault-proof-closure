import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossRecovery
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def lossCollectBasisState (s : ContractState) (amount : Uint256) : ContractState :=
  let basis := s.readSlot IdleCreditVault.pendingWithdraws.slot
  if amount < basis then
    lossRecoveryCommitState s (EVM.Uint256.div (EVM.Uint256.mul amount IdleCreditVault.RECOVERY_FULL) basis)
  else s.writeSlot IdleCreditVault.pendingWithdraws.slot (EVM.Uint256.sub basis amount)

theorem lossRecoveryCommitState_pending (s : ContractState) (price : Uint256) :
    (lossRecoveryCommitState s price).readSlot IdleCreditVault.pendingWithdraws.slot = 0 := by
  simp [lossRecoveryCommitState, ContractState.readSlot, ContractState.writeSlot, ContractState.writeMapUint]

theorem lossRecoveryCommitState_rate (s : ContractState) (price : Uint256) :
    (lossRecoveryCommitState s price).readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot
      (s.readSlot IdleCreditVault.epochNumber.slot) = price := by
  simp [lossRecoveryCommitState, ContractState.readMapUint, ContractState.storageMapUint, ContractState.writeMapUint]

theorem lossCollectBasisState_pending (s : ContractState) (amount : Uint256) :
    (lossCollectBasisState s amount).readSlot IdleCreditVault.pendingWithdraws.slot =
      if amount < s.readSlot IdleCreditVault.pendingWithdraws.slot then 0
      else EVM.Uint256.sub (s.readSlot IdleCreditVault.pendingWithdraws.slot) amount := by
  simp only [lossCollectBasisState]
  split
  · exact lossRecoveryCommitState_pending _ _
  · simp [ContractState.readSlot, ContractState.writeSlot]

theorem lossCollectBasisState_rate (s : ContractState) (amount : Uint256) :
    (lossCollectBasisState s amount).readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot
      (s.readSlot IdleCreditVault.epochNumber.slot) =
      if amount < s.readSlot IdleCreditVault.pendingWithdraws.slot then
        EVM.Uint256.div (EVM.Uint256.mul amount IdleCreditVault.RECOVERY_FULL)
          (s.readSlot IdleCreditVault.pendingWithdraws.slot)
      else s.readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot (s.readSlot IdleCreditVault.epochNumber.slot) := by
  simp only [lossCollectBasisState]
  split
  · exact lossRecoveryCommitState_rate _ _
  · rfl

end ParetoCreditVault.Audit.Verity.Source.Steps
