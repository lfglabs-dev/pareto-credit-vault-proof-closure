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

namespace ParetoCreditVault.Audit.Verity.Source.Pending
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Interest1Stop

/-- Pending proof obligation for `Interest1Stop.writeOffDeposit_interest`. -/
def WriteOffInterest : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState}
    (_href : RefinesPareto ctx s.thisAddress strat tok) (_hw : CdoWired strat tok aa bb s)
    (_h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t),
    ∃ U u und,
      Jrnl (epochPrelude s strat tok) U ∧
      IdleCDOEpochVariant._trancheToUnderlyings amount tr U = .success und u ∧
      RefinesPareto ctx u.thisAddress strat tok ∧ CdoWired strat tok aa bb u ∧
      u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot =
        s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot ∧
      u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot =
        s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot ∧
      u.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot =
        s.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot ∧
      (t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val =
        writeOffPostExpected u und ∧
      ((s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val ≤
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val →
        (t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val +
          writeOffInterest u und =
          (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val)

end ParetoCreditVault.Audit.Verity.Source.Pending
