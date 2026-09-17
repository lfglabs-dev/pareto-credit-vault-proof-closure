import ParetoCreditVault.Audit.Verity.CreditVault

/-!
IdleCDOEpochVariant Gate-1 slice: `_setScaledApr` (external strategy call),
`finalizeDefault` (same evolving world), CDO claim wrappers, and the
`sendFundsToBorrower` caught self-call boundary. Failure in a try success
body is not caught by that same catch.
-/
namespace ParetoCreditVault.Audit.Verity.EpochVariant
open _root_.Verity
open ParetoCreditVault.Audit.Common
open ParetoCreditVault.Audit.Common.Arithmetic
open ParetoCreditVault.Audit.Verity.World
open ParetoCreditVault.Audit.Verity.Tokens
open ParetoCreditVault.Audit.Verity.Strategy
open ParetoCreditVault.Audit.Verity.CreditVault
open ParetoCreditVault.Audit.Common.Calls

def isEpochRunning : Contract Bool := getBool cdoIsEpochRunningSlot
def allowAAWithdrawRequest : Contract Bool := getBool cdoAllowAAWithdrawRequestSlot
def allowBBWithdrawRequest : Contract Bool := getBool cdoAllowBBWithdrawRequestSlot
def epochDuration : Contract Uint256 := getStorage ⟨cdoEpochDurationSlot⟩
def expectedEpochInterest : Contract Uint256 := getStorage ⟨cdoExpectedEpochInterestSlot⟩
def epochEndDate : Contract Uint256 := getStorage ⟨cdoEpochEndDateSlot⟩
def pendingWithdrawFees : Contract Uint256 := getStorage ⟨cdoPendingWithdrawFeesSlot⟩
def allowInstantWithdraw : Contract Bool := getBool cdoAllowInstantWithdrawSlot
def disableInstantWithdraw : Contract Bool := getBool cdoDisableInstantWithdrawSlot
def defaulted : Contract Bool := getBool cdoDefaultedSlot
def bufferPeriod : Contract Uint256 := getStorage ⟨cdoBufferPeriodSlot⟩
def isInterestMinted : Contract Bool := getBool cdoIsInterestMintedSlot
def isProgrammableBorrower : Contract Bool := getBool cdoIsProgrammableBorrowerSlot

def _setScaledApr (newApr : Uint256) : Contract Unit := do
  let strat ← cdoStrategy
  let duration ← epochDuration
  let buffer ← bufferPeriod
  Calls.external strat (Strategy.setAprsWithBuffer newApr duration buffer)

def sendFundsToBorrower (amount : Uint256) : Contract Unit := do
  let sender ← msgSender
  let this ← contractAddress
  requireNotAllowed (sender ≠ this)
  let strat ← cdoStrategy
  let b ← Calls.external strat Strategy.borrower
  CreditVault._transferUnderlyings b amount

def _handleBorrowerDefault (funds : Uint256) : Contract Unit := do
  setBool cdoDefaultedSlot true
  let prog ← isProgrammableBorrower
  requireNotAllowed (prog = true)
  let isPaused ← paused
  if !isPaused then CreditVault._pause
  setBool cdoIsEpochRunningSlot false
  setBool cdoAllowAAWithdrawRequestSlot false
  setBool cdoAllowBBWithdrawRequestSlot false
  emitEvent "BorrowerDefault" [funds] []

/-- Catch only failure of the external self-call. The success continuation
is not covered by the same catch. -/
def trySendFundsToBorrower (amount : Uint256)
    (onSuccess : Contract Unit) : Contract Unit := do
  let this ← contractAddress
  Calls.tryExternal this (sendFundsToBorrower amount)
    (fun _ => onSuccess)
    (fun _ => do
      let strat ← cdoStrategy
      CreditVault._transferUnderlyings strat amount
      Calls.external strat (Strategy.reserveDefaultRecovery amount)
      _handleBorrowerDefault amount)

def finalizeDefault (recoveredAmount : Uint256) (recoverySource : Address) : Contract Unit := do
  CreditVault._checkOnlyOwnerOrManager
  CreditVault._skimDonatedAssets
  let strat ← cdoStrategy
  let defaultBBNav ← Calls.external strat
    (Strategy.finalizeDefaultRecovery recoveredAmount recoverySource)
  setStorage ⟨cdoFeeSlot⟩ 0
  setStorage ⟨cdoManagementFeeSlot⟩ 0
  setStorage ⟨cdoUnclaimedFeesSlot⟩ 0
  let now ← blockTimestamp
  setStorage ⟨cdoLatestHarvestBlockSlot⟩ now
  setStorage ⟨cdoLastNAVBBSlot⟩ defaultBBNav
  let stratBal ← CreditVault._contractTokenBalance strategyToken
  let lastAA ← sub stratBal defaultBBNav
  setStorage ⟨cdoLastNAVAASlot⟩ lastAA
  CreditVault._forceUpdateAccounting
  setStorage ⟨cdoExpectedEpochInterestSlot⟩ 0
  setStorage ⟨cdoPendingWithdrawFeesSlot⟩ 0
  setBool cdoAllowAAWithdrawRequestSlot true
  setBool cdoAllowBBWithdrawRequestSlot true
  setBool cdoAllowInstantWithdrawSlot true
  setBool cdoDisableInstantWithdrawSlot true
  setStorage ⟨cdoEpochDurationSlot⟩ 0
  setStorage ⟨cdoEpochEndDateSlot⟩ 0
  _setScaledApr 0

def claimWithdrawRequest : Contract Unit := do
  let strat ← cdoStrategy
  let user ← msgSender
  let _ ← Calls.external strat (Strategy.claimWithdrawRequest user)

def claimInstantWithdrawRequest : Contract Unit := do
  let allowed ← allowInstantWithdraw
  requireNotAllowed (allowed = false)
  let strat ← cdoStrategy
  let user ← msgSender
  Calls.external strat (Strategy.claimInstantWithdrawRequest user)

end ParetoCreditVault.Audit.Verity.EpochVariant
