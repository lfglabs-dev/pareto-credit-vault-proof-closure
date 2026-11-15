import ParetoCreditVault.Audit.Verity.Source.Steps.EpochRequest

namespace ParetoCreditVault.Audit.Verity.Source.Interest1Stop
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- Write-off interest uses signed addition before the cast and scales by the
full epoch plus buffer, preserving source division order. -/
def writeOffBase (u : ContractState) : Nat :=
  (u.readSlot IdleCDOEpochVariant.lastNAVAA.slot).val +
    (u.readSlot IdleCDOEpochVariant.lastNAVBB.slot).val +
    (u.readSlot IdleCDOEpochVariant.unclaimedFees.slot).val -
    (u.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot).val

def writeOffRawInterest (u : ContractState) (und : Uint256) : Nat :=
  let E := (u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val
  let F := (u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
  if und.val = 0 ∨ E ≤ F then 0
  else (und.val * (E - F)) / writeOffBase u

def writeOffPostExpected (u : ContractState) (und : Uint256) : Nat :=
  let E := (u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val
  let F := (u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
  let i := writeOffRawInterest u und
  if E ≤ F ∨ E - F ≤ i then F else E - i

def writeOffInterest (u : ContractState) (und : Uint256) : Nat :=
  let E := (u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val
  let F := (u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
  Nat.min (E - F) (writeOffRawInterest u und)

end ParetoCreditVault.Audit.Verity.Source.Interest1Stop
