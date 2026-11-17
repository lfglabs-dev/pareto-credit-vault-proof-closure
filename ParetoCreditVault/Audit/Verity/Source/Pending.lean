import ParetoCreditVault.Audit.Verity.Source.Steps.EpochRequest
import ParetoCreditVault.Audit.Verity.Source.Steps.StopEntry
import ParetoCreditVault.Audit.Verity.Source.Interest1Start
import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeProjections

namespace ParetoCreditVault.Audit.Verity.Source.Interest1Stop
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps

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

/-- Fee-floor invariant across running epochs (`IdleCDOEpochVariant.sol`):
whenever `isEpochRunning ≠ 0`, withdraw requests on both tranches are disabled
(`allowAAWithdrawRequest = 0`, `allowBBWithdrawRequest = 0`) and
`pendingWithdrawFees ≤ expectedEpochInterest`. -/
def FeeFloorInv (s : ContractState) : Prop :=
  s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 →
    s.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot = 0 ∧
    s.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0 ∧
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val ≤
      (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val

/-- Five CDO slots read by `FeeFloorInv`: `isEpochRunning`,
`allowAAWithdrawRequest`, `allowBBWithdrawRequest`, `pendingWithdrawFees`, and
`expectedEpochInterest`. -/
def feeFloorSlot (n : Nat) : Prop :=
  n = IdleCDOEpochVariant.isEpochRunning.slot ∨
  n = IdleCDOEpochVariant.allowAAWithdrawRequest.slot ∨
  n = IdleCDOEpochVariant.allowBBWithdrawRequest.slot ∨
  n = IdleCDOEpochVariant.pendingWithdrawFees.slot ∨
  n = IdleCDOEpochVariant.expectedEpochInterest.slot

def feeFloorFrame : Frm where
  R := fun s t => ∀ n, feeFloorSlot n → t.readSlot n = s.readSlot n
  I := fun _ => True
  refl := fun _ _ _ => rfl
  trans := fun h1 h2 n hn => (h2 n hn).trans (h1 n hn)

end ParetoCreditVault.Audit.Verity.Source.Interest1Stop

namespace ParetoCreditVault.Audit.Verity.Source.Pending
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.StepsCdo
open ParetoCreditVault.Audit.Verity.Source.Interest1Stop

/-- H1 (`IdleCDOEpochVariant.sol` L250-L264, `startEpoch`): `startEpoch` either
establishes a running epoch with `allowAAWithdrawRequest = 0`,
`allowBBWithdrawRequest = 0`, and `pendingWithdrawFees ≤ expectedEpochInterest`,
or catches a borrower-send failure in `_handleBorrowerDefault` (which sets
`isEpochRunning = 0`), establishing `FeeFloorInv` in both branches. -/
def FeeFloorStart : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {s started : ContractState},
    s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot →
    s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot →
    s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot →
    s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 →
    StepsStrategy.StratWired s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) →
    IdleCDOEpochVariant.startEpoch ctx s = .success () started →
    FeeFloorInv started

/-- H2 (`IdleCDOEpochVariant.sol` L664-L727, `depositDuringEpoch`, both base and
keyring-gated planes): `depositDuringEpoch` preserves `isEpochRunning`, clears or
preserves `allowAAWithdrawRequest = 0` and `allowBBWithdrawRequest = 0` while
running, leaves `pendingWithdrawFees` unchanged, and only increases
`expectedEpochInterest` (checked unsigned addition), preserving `FeeFloorInv`. -/
def FeeFloorDeposit : Prop :=
  (∀ {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256},
    RefinesPareto ctx s.thisAddress strat tok →
    CdoWired strat tok aa bb s →
    s.readAddrSlot keyringSlot = zeroAddress →
    FeeFloorInv s →
    IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t →
    FeeFloorInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256},
    RefinesPareto ctx s.thisAddress strat tok →
    CdoWired strat tok aa bb s →
    FeeFloorInv s →
    IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t →
    FeeFloorInv t)

/-- H3 (`IdleCDOEpochVariant.sol` L955-L984, `writeOffDeposit`): `writeOffDeposit`
requires `isEpochRunning ≠ 0` and updates `expectedEpochInterest` to
`writeOffPostExpected ≥ pendingWithdrawFees` while keeping `isEpochRunning`,
`allowAAWithdrawRequest = 0`, `allowBBWithdrawRequest = 0`, and
`pendingWithdrawFees`, preserving `FeeFloorInv`. -/
def FeeFloorWriteOff : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState},
    RefinesPareto ctx s.thisAddress strat tok →
    CdoWired strat tok aa bb s →
    FeeFloorInv s →
    IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t →
    FeeFloorInv t

/-- H4 (`IdleCDOEpochVariant.sol` L741-L793, `requestWithdraw`, both base and
keyring-gated planes): when `isEpochRunning ≠ 0`, `FeeFloorInv s` gives
`allowAAWithdrawRequest = 0` and `allowBBWithdrawRequest = 0`, so `requestWithdraw`
reverts; when `isEpochRunning = 0`, `requestWithdraw` preserves `isEpochRunning = 0`,
preserving `FeeFloorInv` in all states. -/
def FeeFloorRequest : Prop :=
  (∀ {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256},
    RefinesPareto ctx s.thisAddress strat tok →
    CdoWired strat tok aa bb s →
    s.readAddrSlot keyringSlot = zeroAddress →
    FeeFloorInv s →
    IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t →
    FeeFloorInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256},
    RefinesPareto ctx s.thisAddress strat tok →
    CdoWired strat tok aa bb s →
    FeeFloorInv s →
    IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t →
    FeeFloorInv t)

/-- H5 (`IdleCDOEpochVariant.sol` L619-L638, `restoreOperations`): `restoreOperations`
writes `skipDefaultCheck := 0` and returns early when `isEpochRunning ≠ 0` before
setting `allowAAWithdrawRequest` or `allowBBWithdrawRequest`, preserving
`FeeFloorInv` and `expectedEpochInterest`. -/
def FeeFloorRestore : Prop :=
  ∀ {s t : ContractState},
    FeeFloorInv s →
    IdleCDOEpochVariant.restoreOperations s = .success () t →
    FeeFloorInv t ∧
    t.readSlot expectedEpochInterestSlot = s.readSlot expectedEpochInterestSlot

/-- H6 (frame preservation for remaining functions): any entry point with a
proved `Hoare feeFloorFrame` leaves all five `FeeFloorInv` slots unchanged and
therefore preserves `FeeFloorInv` and `expectedEpochInterest`. -/
def FeeFloorPreserve : Prop :=
  ∀ {α : Type} {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {value : α}
    (entry : Contracts.ExecutableCallContext → Contract α),
    Hoare feeFloorFrame (entry ctx) →
    FeeFloorInv s →
    entry ctx s = .success value t →
    FeeFloorInv t ∧
    t.readSlot expectedEpochInterestSlot = s.readSlot expectedEpochInterestSlot

/-- H7 (`IdleCDOEpochVariant.sol` L332-L512, `_stopEpoch` / `stopEpoch` /
`stopEpochWithDuration`): stopping an epoch under `StopInv` clears
`isEpochRunning := 0` on both the normal completion path and the catch-default
path, establishing `FeeFloorInv` vacuously. -/
def FeeFloorStop : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr interest loss : Uint256} {s t : ContractState},
    StopInv strat tok aa s →
    IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t →
    FeeFloorInv t

/-- H8 (`IdleCDOEpochVariant.sol` L595-L607, `_handleBorrowerDefault`): the
borrower-default path sets `isEpochRunning := 0`, establishing `FeeFloorInv`
vacuously. -/
def FeeFloorDefault : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {s t : ContractState},
    IdleCDOEpochVariant._handleBorrowerDefault ctx amount s = .success () t →
    FeeFloorInv t

end ParetoCreditVault.Audit.Verity.Source.Pending
