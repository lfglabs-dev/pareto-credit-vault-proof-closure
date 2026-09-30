import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossPreview
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def lossRecoveryCommit (price : Uint256) : Contract Unit := do
  setStorage IdleCreditVault.pendingWithdraws 0
  let epoch ← getStorage IdleCreditVault.epochNumber
  setMappingUint IdleCreditVault.lossRecoveryPriceByEpoch epoch price

def lossRecoveryCommitState (s : ContractState) (price : Uint256) : ContractState :=
  (s.writeSlot IdleCreditVault.pendingWithdraws.slot 0).writeMapUint
    IdleCreditVault.lossRecoveryPriceByEpoch.slot (s.readSlot IdleCreditVault.epochNumber.slot) price

set_option maxHeartbeats 200000 in
theorem lossRecoveryCommit_success {price : Uint256} {s t : ContractState} {result : Unit}
    (h : lossRecoveryCommit price s = .success result t) : t = lossRecoveryCommitState s price := by
  unfold lossRecoveryCommit at h
  peel ignored s1 hw
  have hs1 := setStorage_inv hw
  subst s1
  peel epoch s2 he
  obtain ⟨hv, hs2⟩ := getStorage_inv he
  subst s2
  have hv' : epoch = s.readSlot IdleCreditVault.epochNumber.slot := by
    rw [hv]
    exact ContractState.readSlot_writeSlot_other _
      (by decide : IdleCreditVault.epochNumber.slot ≠ IdleCreditVault.pendingWithdraws.slot) 0
  rw [hv'] at h
  exact setMappingUint_inv h

end ParetoCreditVault.Audit.Verity.Source.Steps
