import ParetoCreditVault.Audit.Verity.Tokens

/-!
IdleCreditVault Gate-1 slice: APR setters/live readers and recovery/claim
bodies. No running-epoch guard is present on the setters. Internal `setApr`
keeps the original caller. Live `getApr` returns `lastApr`.
-/
namespace ParetoCreditVault.Audit.Verity.Strategy
open _root_.Verity
open ParetoCreditVault.Audit.Common
open ParetoCreditVault.Audit.Common.Arithmetic
open ParetoCreditVault.Audit.Verity.World
open ParetoCreditVault.Audit.Verity.Tokens
open ParetoCreditVault.Audit.Common.Calls

def idleCDO : Contract Address := getStorageAddr ⟨strategyIdleCDOSlot⟩
def manager : Contract Address := getStorageAddr ⟨strategyManagerSlot⟩
def borrower : Contract Address := getStorageAddr ⟨strategyBorrowerSlot⟩
def owner : Contract Address := getStorageAddr ⟨strategyOwnerSlot⟩
def lastApr : Contract Uint256 := getStorage ⟨strategyLastAprSlot⟩
def unscaledApr : Contract Uint256 := getStorage ⟨strategyUnscaledAprSlot⟩
def maxApr : Contract Uint256 := getStorage ⟨strategyMaxAprSlot⟩
def pendingWithdraws : Contract Uint256 := getStorage ⟨strategyPendingWithdrawsSlot⟩
def pendingInstantWithdraws : Contract Uint256 := getStorage ⟨strategyPendingInstantWithdrawsSlot⟩
def epochNumber : Contract Uint256 := getStorage ⟨strategyEpochNumberSlot⟩
def defaultRecoveryReserve : Contract Uint256 := getStorage ⟨strategyDefaultRecoveryReserveSlot⟩
def defaultRecoveryPrice : Contract Uint256 := getStorage ⟨strategyDefaultRecoveryPriceSlot⟩
def defaultRecoveryEpoch : Contract Uint256 := getStorage ⟨strategyDefaultRecoveryEpochSlot⟩
def defaultRecoveryFinalized : Contract Bool := getBool strategyDefaultRecoveryFinalizedSlot
def defaultInstantWithdrawsFinalized : Contract Bool :=
  getBool strategyDefaultInstantWithdrawsFinalizedSlot
def defaultRecoveryInitialized : Contract Bool := getBool strategyDefaultRecoveryInitializedSlot
def apr0TotalPrincipal : Contract Uint256 := getStorage ⟨strategyApr0TotalPrincipalSlot⟩

def _onlyOwner : Contract Unit := fun s =>
  if s.sender = s.readAddrSlot strategyOwnerSlot then
    ContractResult.success () s
  else
    ContractResult.revert ownableUnauthorized s

def _onlyIdleCDO : Contract Unit := do
  let sender ← msgSender
  let cdo ← idleCDO
  requireNotAllowed (sender ≠ cdo)

def getApr : Contract Uint256 := lastApr

def setMaxApr (newMax : Uint256) : Contract Unit := fun s =>
  match _onlyOwner s with
  | ContractResult.success _ s' =>
      ContractResult.success () (s'.writeSlot strategyMaxAprSlot newMax)
  | ContractResult.revert reason attempted =>
      ContractResult.revert reason attempted

/-- Source `setApr`: no running-epoch guard. Authorization uses the current
caller, so internal `setAprs`/`setAprsWithBuffer` keep manager/CDO context. -/
def setApr (apr : Uint256) : Contract Unit := fun s =>
  let cdo := s.readAddrSlot strategyIdleCDOSlot
  if cdo = zeroAddress then
    let cap := s.readSlot strategyMaxAprSlot
    if cap.val ≠ 0 ∧ cap.val < apr.val then
      ContractResult.revert notAllowed s
    else
      ContractResult.success () (s.writeSlot strategyLastAprSlot apr)
  else
    let sender := s.sender
    let mgr := s.readAddrSlot strategyManagerSlot
    if sender ≠ cdo ∧ sender ≠ mgr then
      ContractResult.revert notAllowed s
    else
      let cap := s.readSlot strategyMaxAprSlot
      if cap.val ≠ 0 ∧ cap.val < apr.val then
        ContractResult.revert notAllowed s
      else
        ContractResult.success () (s.writeSlot strategyLastAprSlot apr)

/-- `unscaledApr` is written first; `setApr` failure restores it via `Contract.run`. -/
def setAprs (newUnscaled newApr : Uint256) : Contract Unit := fun s =>
  setApr newApr (s.writeSlot strategyUnscaledAprSlot newUnscaled)

def setAprsWithBuffer (newUnscaled duration buffer : Uint256) : Contract Unit := fun s =>
  let s1 := s.writeSlot strategyUnscaledAprSlot newUnscaled
  if duration.val = 0 then
    setApr newUnscaled s1
  else
    (do
      let sum ← add duration buffer
      let product ← mul newUnscaled sum
      let scaled ← div product duration
      setApr scaled) s1

def strategyBalanceOf (account : Address) : Contract Uint256 :=
  balanceOf strategyToken account

def strategy_mint (account : Address) (amount : Uint256) : Contract Unit :=
  _mint strategyToken account amount

def strategy_burn (account : Address) (amount : Uint256) : Contract Unit :=
  _burn strategyToken account amount

def _ensureDefaultRecoveryInitialized : Contract Unit := do
  let initialized ← defaultRecoveryInitialized
  if initialized then
    Pure.pure ()
  else do
    let pendingInstant ← pendingInstantWithdraws
    requireNotAllowed (pendingInstant ≠ u256 0)
    let pending ← pendingWithdraws
    if pending ≠ u256 0 then do
      let epochEnd ← getStorage ⟨cdoEpochEndDateSlot⟩
      let isDefaulted ← getBool cdoDefaultedSlot
      requireNotAllowed (epochEnd ≠ u256 0 ∨ isDefaulted = true)
      setStorage ⟨strategyPendingWithdrawsSlot⟩ 0
      setStorage ⟨strategyApr0TotalPrincipalSlot⟩ 0
    setBool strategyDefaultRecoveryInitializedSlot true
    setBool strategyCanTransferSlot false

def _defaultPrefundedInstantReserve : Contract Uint256 := do
  let pendingInstant ← pendingInstantWithdraws
  if pendingInstant.val = 0 then
    Pure.pure (u256 0)
  else do
    let currentEpoch ← epochNumber
    let instantBasis ← readEpochMap strategyInstantWithdrawClaimsByEpochSlot currentEpoch
    if instantBasis.val > pendingInstant.val then
      sub instantBasis pendingInstant
    else
      Pure.pure (u256 0)

def defaultPendingClaimBasis : Contract Uint256 := do
  let basis ← pendingWithdraws
  let pendingInstant ← pendingInstantWithdraws
  if pendingInstant ≠ u256 0 then do
    let currentEpoch ← epochNumber
    let instantBasis ← readEpochMap strategyInstantWithdrawClaimsByEpochSlot currentEpoch
    add basis instantBasis
  else
    Pure.pure basis

def _defaultActiveInterestBasis : Contract Uint256 := do
  let expectedInterest ← getStorage ⟨cdoExpectedEpochInterestSlot⟩
  let pendingFees ← getStorage ⟨cdoPendingWithdrawFeesSlot⟩
  if expectedInterest.val ≤ pendingFees.val then
    Pure.pure (u256 0)
  else do
    let net ← sub expectedInterest pendingFees
    let fee ← getStorage ⟨cdoFeeSlot⟩
    let feeCut ← mul net fee
    let feeAmt ← div feeCut fullAlloc
    sub net feeAmt

def _defaultBBBasis (activeBalance activeInterest : Uint256) : Contract Uint256 := do
  let savedAA ← getStorage ⟨cdoLastNAVAASlot⟩
  let savedBB ← getStorage ⟨cdoLastNAVBBSlot⟩
  let activeBasis ← add activeBalance activeInterest
  if savedBB.val = 0 ∨ activeBasis.val = 0 then
    Pure.pure (u256 0)
  else if savedAA.val = 0 then
    Pure.pure activeBasis
  else do
    let savedNAV ← add savedAA savedBB
    let grossProd ← mul activeBalance savedBB
    let grossBB ← div grossProd savedNAV
    let split ← getStorage ⟨cdoTrancheAPRSplitRatioSlot⟩
    let bbShare ← sub fullAlloc split
    let interestProd ← mul activeInterest bbShare
    let bbInterest ← div interestProd fullAlloc
    add grossBB bbInterest

def _transferDefaultRecovery (user : Address) (amount : Uint256) : Contract Unit := do
  if amount.val = 0 then
    Pure.pure ()
  else do
    let reserve ← defaultRecoveryReserve
    let newReserve ← sub reserve amount
    setStorage ⟨strategyDefaultRecoveryReserveSlot⟩ newReserve
    safeTransfer underlyingToken user amount

def _transferFundedClaim (user : Address) (amount : Uint256) : Contract Unit := do
  if amount.val = 0 then
    Pure.pure ()
  else do
    let reserve ← defaultRecoveryReserve
    if reserve ≠ u256 0 then do
      let this ← contractAddress
      let bal ← balanceOf underlyingToken this
      requireNotAllowed (bal.val < reserve.val)
      let free ← sub bal reserve
      requireNotAllowed (free.val < amount.val)
    safeTransfer underlyingToken user amount

def _withdrawClaimAmountsForEpoch (user : Address) (claimEpoch : Uint256) :
    Contract (Uint256 × Uint256) := do
  let normalAmount ← readUserEpoch withdrawsRequestsByEpochBase user claimEpoch
  let principal ← getMapping ⟨strategyApr0PrincipalSlot⟩ user
  let principalEpoch ← getMapping ⟨strategyApr0PrincipalEpochSlot⟩ user
  let apr0Principal :=
    if principal ≠ u256 0 ∧ principalEpoch = claimEpoch then principal else u256 0
  let mut apr0Interest : Uint256 := u256 0
  if principal ≠ u256 0 ∧ principalEpoch = claimEpoch then do
    let rate ← readEpochMap strategyApr0RateByEpochSlot principalEpoch
    if rate ≠ u256 0 then do
      let prod ← mul principal rate
      let interest ← div prod recoveryFull
      apr0Interest := interest
  let claimBasis ← add normalAmount (← add apr0Principal apr0Interest)
  let burnAmount ← add normalAmount apr0Principal
  Pure.pure (claimBasis, burnAmount)

def _clearWithdrawClaimForEpoch (user : Address) (claimEpoch : Uint256)
    (isClearingApr0 : Bool) : Contract (Uint256 × Uint256) := do
  let (claimBasis, burnAmount) ← _withdrawClaimAmountsForEpoch user claimEpoch
  if claimBasis.val = 0 then
    Pure.pure (claimBasis, burnAmount)
  else do
    let normalAmount ← readUserEpoch withdrawsRequestsByEpochBase user claimEpoch
    if normalAmount ≠ u256 0 then do
      writeUserEpoch withdrawsRequestsByEpochBase user claimEpoch 0
      let aggregate ← getMapping ⟨strategyWithdrawsRequestsSlot⟩ user
      let remaining ← sub aggregate normalAmount
      setMapping ⟨strategyWithdrawsRequestsSlot⟩ user remaining
    let apr0Principal ← getMapping ⟨strategyApr0PrincipalSlot⟩ user
    let apr0Epoch ← getMapping ⟨strategyApr0PrincipalEpochSlot⟩ user
    if apr0Principal ≠ u256 0 ∧ apr0Epoch = claimEpoch then do
      if isClearingApr0 then do
        let totalApr0 ← apr0TotalPrincipal
        if apr0Principal.val ≥ totalApr0.val then
          setStorage ⟨strategyApr0TotalPrincipalSlot⟩ 0
        else do
          let rest ← sub totalApr0 apr0Principal
          setStorage ⟨strategyApr0TotalPrincipalSlot⟩ rest
      setMapping ⟨strategyApr0PrincipalSlot⟩ user 0
      setMapping ⟨strategyApr0PrincipalEpochSlot⟩ user 0
    let lastReq ← getMapping ⟨strategyLastWithdrawRequestSlot⟩ user
    if lastReq == claimEpoch then
      setMapping ⟨strategyLastWithdrawRequestSlot⟩ user 0
    Pure.pure (claimBasis, burnAmount)

def _claimPostDefaultWithdrawRequest (user : Address) : Contract Uint256 := do
  let amount ← getMapping ⟨strategyPostDefaultRequestsSlot⟩ user
  if amount.val = 0 then
    Pure.pure amount
  else do
    setMapping ⟨strategyPostDefaultRequestsSlot⟩ user 0
    strategy_burn user amount
    _transferDefaultRecovery user amount
    Pure.pure amount

def _claimDefaultedWithdrawRequest (user : Address) : Contract Uint256 := do
  let defaultEpoch ← defaultRecoveryEpoch
  let (claimBasis, burnAmount) ← _clearWithdrawClaimForEpoch user defaultEpoch true
  if claimBasis.val = 0 then
    Pure.pure (u256 0)
  else do
    let pending ← pendingWithdraws
    let remaining ← sub pending claimBasis
    setStorage ⟨strategyPendingWithdrawsSlot⟩ remaining
    strategy_burn user burnAmount
    let price ← defaultRecoveryPrice
    let prod ← mul claimBasis price
    let paid ← div prod recoveryFull
    _transferDefaultRecovery user paid
    Pure.pure paid

def _claimLossAdjustedWithdrawRequest (user : Address) : Contract Uint256 := do
  let lossEpoch ← getMapping ⟨strategyLastWithdrawRequestSlot⟩ user
  let lossPrice ← readEpochMap strategyLossRecoveryPriceByEpochSlot lossEpoch
  if lossPrice.val = 0 then
    Pure.pure (u256 0)
  else do
    let (claimBasis, burnAmount) ← _clearWithdrawClaimForEpoch user lossEpoch false
    if claimBasis.val = 0 then
      Pure.pure (u256 0)
    else do
      strategy_burn user burnAmount
      let prod ← mul claimBasis lossPrice
      let paid ← div prod recoveryFull
      _transferFundedClaim user paid
      Pure.pure paid

def _settleApr0 (user : Address) : Contract Unit := do
  let principal ← getMapping ⟨strategyApr0PrincipalSlot⟩ user
  if principal.val = 0 then
    Pure.pure ()
  else do
    let reqEpoch ← getMapping ⟨strategyApr0PrincipalEpochSlot⟩ user
    let current ← epochNumber
    if reqEpoch.val ≥ current.val then
      Pure.pure ()
    else do
      let settledP ← getMapping ⟨strategyApr0SettledPrincipalSlot⟩ user
      let newSettledP ← add settledP principal
      setMapping ⟨strategyApr0SettledPrincipalSlot⟩ user newSettledP
      let rate ← readEpochMap strategyApr0RateByEpochSlot reqEpoch
      if rate ≠ u256 0 then do
        let prod ← mul principal rate
        let interest ← div prod recoveryFull
        let settledI ← getMapping ⟨strategyApr0SettledInterestSlot⟩ user
        let newSettledI ← add settledI interest
        setMapping ⟨strategyApr0SettledInterestSlot⟩ user newSettledI
      setMapping ⟨strategyApr0PrincipalSlot⟩ user 0
      setMapping ⟨strategyApr0PrincipalEpochSlot⟩ user 0

def _claimFundedWithdrawRequest (user : Address) : Contract Uint256 := do
  let epochEnd ← getStorage ⟨cdoEpochEndDateSlot⟩
  let lastReq ← getMapping ⟨strategyLastWithdrawRequestSlot⟩ user
  let current ← epochNumber
  requireNotAllowed (epochEnd ≠ u256 0 ∧ current.val ≤ lastReq.val)
  _settleApr0 user
  let normalAmount ← getMapping ⟨strategyWithdrawsRequestsSlot⟩ user
  let settledP ← getMapping ⟨strategyApr0SettledPrincipalSlot⟩ user
  let openP ← getMapping ⟨strategyApr0PrincipalSlot⟩ user
  let apr0Principal ← add settledP openP
  let apr0Interest ← getMapping ⟨strategyApr0SettledInterestSlot⟩ user
  let amount ← add normalAmount (← add apr0Principal apr0Interest)
  let burnAmt ← add normalAmount apr0Principal
  strategy_burn user burnAmt
  setMapping ⟨strategyWithdrawsRequestsSlot⟩ user 0
  setMapping ⟨strategyLastWithdrawRequestSlot⟩ user 0
  if apr0Principal ≠ u256 0 ∨ apr0Interest ≠ u256 0 then do
    setMapping ⟨strategyApr0PrincipalSlot⟩ user 0
    setMapping ⟨strategyApr0PrincipalEpochSlot⟩ user 0
    setMapping ⟨strategyApr0SettledPrincipalSlot⟩ user 0
    setMapping ⟨strategyApr0SettledInterestSlot⟩ user 0
  _transferFundedClaim user amount
  Pure.pure amount

def claimWithdrawRequest (user : Address) : Contract Uint256 := do
  _onlyIdleCDO
  let finalized ← defaultRecoveryFinalized
  if finalized then do
    let postAmt ← _claimPostDefaultWithdrawRequest user
    if postAmt ≠ u256 0 then
      return postAmt
    let defaultedAmt ← _claimDefaultedWithdrawRequest user
    let lossAmt ← _claimLossAdjustedWithdrawRequest user
    let withLoss ← add defaultedAmt lossAmt
    let funded ← _claimFundedWithdrawRequest user
    add withLoss funded
  else do
    let lossAmt ← _claimLossAdjustedWithdrawRequest user
    let funded ← _claimFundedWithdrawRequest user
    add lossAmt funded

def _claimDefaultedInstantWithdrawRequest (user : Address) : Contract Uint256 := do
  let defaultEpoch ← defaultRecoveryEpoch
  let claimBasis ← readUserEpoch instantWithdrawsRequestsByEpochBase user defaultEpoch
  if claimBasis.val = 0 then
    Pure.pure claimBasis
  else do
    writeUserEpoch instantWithdrawsRequestsByEpochBase user defaultEpoch 0
    let aggregate ← getMapping ⟨strategyInstantWithdrawsRequestsSlot⟩ user
    let remainingUser ← sub aggregate claimBasis
    setMapping ⟨strategyInstantWithdrawsRequestsSlot⟩ user remainingUser
    let pending ← pendingInstantWithdraws
    if claimBasis.val ≥ pending.val then
      setStorage ⟨strategyPendingInstantWithdrawsSlot⟩ 0
    else do
      let rest ← sub pending claimBasis
      setStorage ⟨strategyPendingInstantWithdrawsSlot⟩ rest
    let epochClaims ← readEpochMap strategyInstantWithdrawClaimsByEpochSlot defaultEpoch
    let restClaims ← sub epochClaims claimBasis
    writeEpochMap strategyInstantWithdrawClaimsByEpochSlot defaultEpoch restClaims
    strategy_burn user claimBasis
    let price ← defaultRecoveryPrice
    let prod ← mul claimBasis price
    let paid ← div prod recoveryFull
    _transferDefaultRecovery user paid
    Pure.pure claimBasis

def claimInstantWithdrawRequest (user : Address) : Contract Unit := do
  _onlyIdleCDO
  let recFinal ← defaultRecoveryFinalized
  let instFinal ← defaultInstantWithdrawsFinalized
  if recFinal = true ∧ instFinal = true then
    let _ ← _claimDefaultedInstantWithdrawRequest user
  let amount ← getMapping ⟨strategyInstantWithdrawsRequestsSlot⟩ user
  strategy_burn user amount
  setMapping ⟨strategyInstantWithdrawsRequestsSlot⟩ user 0
  _transferFundedClaim user amount

def reserveDefaultRecovery (amount : Uint256) : Contract Unit := do
  _onlyIdleCDO
  let finalized ← defaultRecoveryFinalized
  requireNotAllowed (finalized = true)
  let reserve ← defaultRecoveryReserve
  let newReserve ← add reserve amount
  setStorage ⟨strategyDefaultRecoveryReserveSlot⟩ newReserve

def finalizeDefaultRecovery (recoveredAmount : Uint256) (recoverySource : Address) :
    Contract Uint256 := do
  _onlyIdleCDO
  _ensureDefaultRecoveryInitialized
  let cdo ← idleCDO
  let alreadyFinal ← defaultRecoveryFinalized
  let isDefaulted ← getBool cdoDefaultedSlot
  requireNotAllowed (alreadyFinal = true ∨ isDefaulted = false)
  requireNotAllowed (recoveredAmount ≠ u256 0 ∧ recoverySource = zeroAddress)
  let activeBalance ← strategyBalanceOf cdo
  let activeInterest ← _defaultActiveInterestBasis
  let activeBasis ← add activeBalance activeInterest
  let defaultBBNav0 ← _defaultBBBasis activeBalance activeInterest
  let pendingBasis ← defaultPendingClaimBasis
  let totalBasis ← add activeBasis pendingBasis
  requireNotAllowed (totalBasis.val = 0)
  let prefunded ← _defaultPrefundedInstantReserve
  let heldReserve ← defaultRecoveryReserve
  let reserveAmount ← add recoveredAmount (← add prefunded heldReserve)
  let recProd ← mul reserveAmount recoveryFull
  let recoveryPrice ← div recProd totalBasis
  setBool strategyDefaultRecoveryFinalizedSlot true
  setStorage ⟨strategyDefaultRecoveryReserveSlot⟩ reserveAmount
  setStorage ⟨strategyDefaultRecoveryPriceSlot⟩ recoveryPrice
  let currentEpoch ← epochNumber
  setStorage ⟨strategyDefaultRecoveryEpochSlot⟩ currentEpoch
  let pendingInstant ← pendingInstantWithdraws
  setBool strategyDefaultInstantWithdrawsFinalizedSlot (pendingInstant != u256 0)
  let activeProd ← mul activeBasis recoveryPrice
  let activeFinalNAV ← div activeProd recoveryFull
  let bbProd ← mul defaultBBNav0 recoveryPrice
  let defaultBBNav ← div bbProd recoveryFull
  if activeBalance.val > activeFinalNAV.val then do
    let delta ← sub activeBalance activeFinalNAV
    strategy_burn cdo delta
  else if activeFinalNAV.val > activeBalance.val then do
    let delta ← sub activeFinalNAV activeBalance
    strategy_mint cdo delta
  if recoveredAmount ≠ u256 0 then
    safeTransferFrom underlyingToken recoverySource (← contractAddress) recoveredAmount
  Pure.pure defaultBBNav

end ParetoCreditVault.Audit.Verity.Strategy
