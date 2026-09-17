import ParetoCreditVault.Audit.Verity.Strategy

/-!
IdleCDOCreditVault Gate-1 fragment: live APR readers, token-balance NAV,
forced accounting, and CDO-side helpers used by finalizeDefault.
-/
namespace ParetoCreditVault.Audit.Verity.CreditVault
open _root_.Verity
open ParetoCreditVault.Audit.Common
open ParetoCreditVault.Audit.Common.Arithmetic
open ParetoCreditVault.Audit.Verity.World
open ParetoCreditVault.Audit.Verity.Tokens
open ParetoCreditVault.Audit.Verity.Strategy
open ParetoCreditVault.Audit.Common.Calls

def cdoOwner : Contract Address := getStorageAddr ⟨cdoOwnerSlot⟩
def cdoToken : Contract Address := getStorageAddr ⟨cdoTokenSlot⟩
def cdoStrategy : Contract Address := getStorageAddr ⟨cdoStrategySlot⟩
def cdoStrategyToken : Contract Address := getStorageAddr ⟨cdoStrategyTokenSlot⟩
def AATranche : Contract Address := getStorageAddr ⟨cdoAATrancheSlot⟩
def BBTranche : Contract Address := getStorageAddr ⟨cdoBBTrancheSlot⟩
def feeReceiver : Contract Address := getStorageAddr ⟨cdoFeeReceiverSlot⟩
def fee : Contract Uint256 := getStorage ⟨cdoFeeSlot⟩
def managementFee : Contract Uint256 := getStorage ⟨cdoManagementFeeSlot⟩
def unclaimedFees : Contract Uint256 := getStorage ⟨cdoUnclaimedFeesSlot⟩
def latestHarvestBlock : Contract Uint256 := getStorage ⟨cdoLatestHarvestBlockSlot⟩
def priceAA : Contract Uint256 := getStorage ⟨cdoPriceAASlot⟩
def priceBB : Contract Uint256 := getStorage ⟨cdoPriceBBSlot⟩
def lastNAVAA : Contract Uint256 := getStorage ⟨cdoLastNAVAASlot⟩
def lastNAVBB : Contract Uint256 := getStorage ⟨cdoLastNAVBBSlot⟩
def trancheAPRSplitRatio : Contract Uint256 := getStorage ⟨cdoTrancheAPRSplitRatioSlot⟩
def oneToken : Contract Uint256 := getStorage ⟨cdoOneTokenSlot⟩
def skipDefaultCheck : Contract Bool := getBool cdoSkipDefaultCheckSlot
def paused : Contract Bool := getBool cdoPausedSlot
def isAYSActive : Contract Bool := getBool cdoIsAYSActiveSlot
def minAprSplitAYS : Contract Uint256 := getStorage ⟨cdoMinAprSplitAYSSlot⟩

def _contractTokenBalance (token : TokenId) : Contract Uint256 := do
  let this ← contractAddress
  balanceOf token this

def tokenIdOf (addr : Address) : Contract TokenId := do
  let aa ← AATranche
  let bb ← BBTranche
  if addr == aa then Pure.pure aaTrancheToken
  else if addr == bb then Pure.pure bbTrancheToken
  else do
    let stratTok ← cdoStrategyToken
    if addr == stratTok then Pure.pure strategyToken
    else do
      let tok ← cdoToken
      require (addr == tok) notAllowed
      Pure.pure underlyingToken

def _trancheSupply (tranche : Address) : Contract Uint256 := do
  let token ← tokenIdOf tranche
  totalSupply token

def _tranchePrice (tranche : Address) : Contract Uint256 := do
  let supply ← _trancheSupply tranche
  if supply.val = 0 then
    oneToken
  else do
    let aa ← AATranche
    if tranche == aa then priceAA else priceBB

def _lastSavedNAV (tranche : Address) : Contract Uint256 := do
  let aa ← AATranche
  if tranche == aa then lastNAVAA else lastNAVBB

def _managedContractValue : Contract Uint256 := do
  let strategyTokBal ← _contractTokenBalance strategyToken
  let fees ← unclaimedFees
  if strategyTokBal.val > fees.val then sub strategyTokBal fees else Pure.pure (u256 0)

def getContractValue : Contract Uint256 := do
  let stratBal ← _contractTokenBalance strategyToken
  let raw ← _contractTokenBalance underlyingToken
  let fees ← unclaimedFees
  let gross ← add stratBal raw
  sub gross fees

def _getStrategyApr : Contract Uint256 := fun s =>
  Calls.external (s.readAddrSlot cdoStrategySlot) Strategy.getApr s

def _calculateManagementFee (nav duration : Uint256) : Contract Uint256 := do
  let feeRate ← managementFee
  let prod1 ← mul nav feeRate
  let prod2 ← mul prod1 duration
  div prod2 managementFeeDivisor

def _accrueManagementFee : Contract Unit := do
  let nav ← _managedContractValue
  let now ← blockTimestamp
  let last ← latestHarvestBlock
  let duration ← sub now last
  let accrued ← _calculateManagementFee nav duration
  let fees ← unclaimedFees
  let newFees ← add fees accrued
  setStorage ⟨cdoUnclaimedFeesSlot⟩ newFees
  setStorage ⟨cdoLatestHarvestBlockSlot⟩ now

def _pause : Contract Unit := do
  let isPaused ← paused
  requireNotAllowed (isPaused = true)
  setBool cdoPausedSlot true

def _emergencyShutdown (isAAWithdrawAllowed : Bool) : Contract Unit := do
  let isPaused ← paused
  if !isPaused then _pause
  if !isAAWithdrawAllowed then
    setBool cdoAllowAAWithdrawRequestSlot false
  setBool cdoAllowBBWithdrawRequestSlot false
  setBool cdoSkipDefaultCheckSlot true

def _virtualPriceAux (tranche : Address) (nav lastNAV lastTrancheNAV split : Uint256) :
    Contract (Uint256 × Int256) := do
  let trancheSupply ← _trancheSupply tranche
  if trancheSupply.val = 0 then do
    let ot ← oneToken
    return (ot, (0 : Int256))
  if lastNAV.val = 0 ∧ nav.val = 0 then
    return (u256 0, (0 : Int256))
  let navI := asInt256 nav
  let lastNAVI := asInt256 lastNAV
  let mut totalGain ← subInt navI lastNAVI
  let skip ← skipDefaultCheck
  if _root_.Verity.Core.Int256.toInt totalGain = 0 ∧ skip = false then do
    let saved ← _tranchePrice tranche
    return (saved, (0 : Int256))
  if (0 : Int) < _root_.Verity.Core.Int256.toInt totalGain then do
    let feeW ← fee
    let feeI := asInt256 feeW
    let fullI := asInt256 fullAlloc
    let feeProd ← mulInt totalGain feeI
    let feeAmt ← divInt feeProd fullI
    totalGain ← subInt totalGain feeAmt
  let aa ← AATranche
  let isAA := tranche == aa
  let mut totalTrancheGain : Int256 := 0
  if lastTrancheNAV.val = 0 then
    totalTrancheGain := (0 : Int256)
  else if lastNAV == lastTrancheNAV then
    totalTrancheGain := totalGain
  else if (0 : Int) < _root_.Verity.Core.Int256.toInt totalGain then do
    let fullI := asInt256 fullAlloc
    let splitI := asInt256 split
    let bbShare ← subInt fullI splitI
    let totalBBGain ← divInt (← mulInt totalGain bbShare) fullI
    if isAA then
      totalTrancheGain ← subInt totalGain totalBBGain
    else
      totalTrancheGain := totalBBGain
  else do
    let savedBB ← lastNAVBB
    let savedBBI := asInt256 savedBB
    let maxBBLoss ← subInt (0 : Int256) savedBBI
    let totalBBLoss :=
      if _root_.Verity.Core.Int256.toInt maxBBLoss < _root_.Verity.Core.Int256.toInt totalGain then totalGain else maxBBLoss
    if isAA then
      totalTrancheGain ← subInt totalGain totalBBLoss
    else
      totalTrancheGain := totalBBLoss
  let lastI := asInt256 lastTrancheNAV
  let newNavI ← addInt lastI totalTrancheGain
  let newNavU := asUint256 newNavI
  let prod ← mul newNavU oneTrancheToken
  let vprice ← div prod trancheSupply
  Pure.pure (vprice, totalTrancheGain)

def virtualPrice (tranche : Address) : Contract Uint256 := do
  let nav ← _managedContractValue
  let aa ← lastNAVAA
  let bb ← lastNAVBB
  let lastNAV ← add aa bb
  let lastTranche ← _lastSavedNAV tranche
  let split ← trancheAPRSplitRatio
  let (vp, _) ← _virtualPriceAux tranche nav lastNAV lastTranche split
  Pure.pure vp

def _instantBalance (tranche : Address) : Contract Uint256 := do
  let supply ← _trancheSupply tranche
  let price ← _tranchePrice tranche
  let prod ← mul supply price
  div prod oneTrancheToken

def _virtualBalance (tranche : Address) : Contract Uint256 := do
  let supply ← _trancheSupply tranche
  let vp ← virtualPrice tranche
  let prod ← mul supply vp
  div prod oneTrancheToken

def _getAARatio (instant : Bool) : Contract Uint256 := do
  let aa ← AATranche
  let bb ← BBTranche
  let AABal ← if instant then _instantBalance aa else _virtualBalance aa
  let BBBal ← if instant then _instantBalance bb else _virtualBalance bb
  let contractVal ← add AABal BBBal
  if contractVal.val = 0 then
    Pure.pure (u256 0)
  else do
    let prod ← mul AABal fullAlloc
    div prod contractVal

def getApr (tranche : Address) : Contract Uint256 := do
  let aaRatio ← _getAARatio false
  let stratApr ← _getStrategyApr
  if aaRatio.val = 0 ∨ aaRatio = fullAlloc then do
    let aa ← AATranche
    if (tranche == aa) == (aaRatio.val == 0) then Pure.pure (u256 0) else Pure.pure stratApr
  else do
    let split ← trancheAPRSplitRatio
    let aa ← AATranche
    if tranche ≠ aa then do
      let bbAprShare ← sub fullAlloc split
      let denom ← sub fullAlloc aaRatio
      let prod ← mul stratApr bbAprShare
      div prod denom
    else do
      let prod ← mul stratApr split
      div prod aaRatio

def _calcInterestWithApr (amount apr : Uint256) : Contract Uint256 := do
  let duration ← getStorage ⟨cdoEpochDurationSlot⟩
  let aprDiv ← div apr (u256 100)
  let prod1 ← mul amount aprDiv
  let prod2 ← mul prod1 duration
  let yearProd ← mul yearSeconds oneTrancheToken
  div prod2 yearProd

def _calcInterest (amount : Uint256) : Contract Uint256 := do
  let apr ← _getStrategyApr
  _calcInterestWithApr amount apr

def _updateAccounting : Contract Bool := do
  _accrueManagementFee
  let savedAA ← lastNAVAA
  let savedBB ← lastNAVBB
  let lastNAV ← add savedAA savedBB
  let nav ← getContractValue
  let split ← trancheAPRSplitRatio
  if nav.val > lastNAV.val then do
    let gain ← sub nav lastNAV
    let feeW ← fee
    let feeProd ← mul gain feeW
    let feeAmt ← div feeProd fullAlloc
    let fees ← unclaimedFees
    let newFees ← add fees feeAmt
    setStorage ⟨cdoUnclaimedFeesSlot⟩ newFees
  let aa ← AATranche
  let bb ← BBTranche
  let (priceA0, totalAAGain) ← _virtualPriceAux aa nav lastNAV savedAA split
  let (priceB, totalBBGain) ← _virtualPriceAux bb nav lastNAV savedBB split
  let savedAAI := asInt256 savedAA
  let newAAI ← addInt savedAAI totalAAGain
  let newAA := asUint256 newAAI
  setStorage ⟨cdoLastNAVAASlot⟩ newAA
  let savedBBI := asInt256 savedBB
  let newBBI ← addInt savedBBI totalBBGain
  let newBB := asUint256 newBBI
  setStorage ⟨cdoLastNAVBBSlot⟩ newBB
  let bbWiped :=
    _root_.Verity.Core.Int256.toInt totalBBGain < 0 ∧
      (-_root_.Verity.Core.Int256.toInt totalBBGain) ≥ Int.ofNat savedBB.val
  let shutdown := bbWiped ∨ (lastNAV.val ≠ 0 ∧ nav.val = 0)
  if shutdown then do
    let skip ← skipDefaultCheck
    if !skip then require false defaultError
    _emergencyShutdown true
  let priceA := if shutdown ∧ nav.val = 0 then u256 0 else priceA0
  setStorage ⟨cdoPriceAASlot⟩ priceA
  setStorage ⟨cdoPriceBBSlot⟩ priceB
  Pure.pure shutdown

def _forceUpdateAccounting : Contract Unit := do
  let wasSkipping ← skipDefaultCheck
  setBool cdoSkipDefaultCheckSlot true
  let shutdown ← _updateAccounting
  if !shutdown then
    setBool cdoSkipDefaultCheckSlot wasSkipping

def _transferUnderlyings (toAddr : Address) (amount : Uint256) : Contract Unit := do
  if amount.val = 0 then Pure.pure ()
  else safeTransfer underlyingToken toAddr amount

def _skimDonatedAssets : Contract Unit := do
  let bal ← _contractTokenBalance underlyingToken
  let recv ← feeReceiver
  _transferUnderlyings recv bal

def _checkOnlyOwnerOrManager : Contract Unit := do
  let sender ← msgSender
  let own ← cdoOwner
  let strat ← cdoStrategy
  let mgr ← Calls.external strat Strategy.manager
  requireNotAllowed (sender ≠ own ∧ sender ≠ mgr)

end ParetoCreditVault.Audit.Verity.CreditVault
