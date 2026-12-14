import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOCreditVault
import ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault
import ParetoCreditVault.Audit.Verity.Source.Tokens.IdleCDOTranche

/-!
Source: `contracts/IdleCDOEpochVariant.sol` (idle-tranches 440fe50), lines 18-1031.
Solidity: `contract IdleCDOEpochVariant is IdleCDOCreditVault`. Storage: slots
286..301 (solc 0.8.10 layout). Packed slots use the logical-slot scheme of
`IdleCDOStorage` (`1000000 + slot * 1000 + offset` for members at offset > 0):
slot 286 packs `isEpochRunning`/`allowAAWithdrawRequest`/`allowBBWithdrawRequest`,
slot 296 packs `allowInstantWithdraw`/`disableInstantWithdraw`/`defaulted`/
`keyring`, slot 301 packs `isDepositDuringEpochDisabled`/`isInterestMinted`.

Conventions are those of `IdleCDOCreditVault.lean`. Additional deviations:
* The three `try this.f(x) {..} catch {..}` blocks use
  `tryCall (selfCall f(x)) then (..) catch (..)`. The pinned Verity only
  accepts `selfCall f` without arguments (and only for functions without
  external calls); the argument form is provided by the Verity fix PR recorded
  in `audit/source-map.yaml` (VERITY-GAP).
* `prepareStopEpochWithApr0` (state-changing) and
  `previewLossAdjustedWithdrawFunds` (`view`) return two values; both are
  typed two-value calls on the bound strategy (G14 fix #2436; mutable tuple
  calls and call-context forwarding into context-taking callees, G26, Verity
  PR #2441 at 3e08b8dc): each hops into the generated strategy body with the
  caller's executable call context, and a callee revert bubbles, as in
  Solidity (L360-364, L393).
* The strategy's public getters (`manager`, `borrower`,
  `pendingInstantWithdraws`, `pendingWithdraws`, `totEpochDeposits`,
  `unscaledApr`, `maxApr`) are declared on the bound `IIdleCreditVault`
  (G23 fix #2439, Verity PR #2441): each lowers to a view hop reading the
  strategy's own storage field. The former unbound `IIdleCreditVaultState`
  oracle interface is gone.
* Zero-argument calls to helpers that take the executable call context are
  spelled `f()` (VERITY-GAP G20).
* `override` bodies cannot reference helpers of this contract (they are
  elaborated at the parent's position), so `_deposit` and `updateAccounting`
  inline `isWalletAllowed`/`_skimDonatedAssets`; `super._deposit` (no `super`
  in Verity) is inlined as the parent body (VERITY-GAP).
* `_additionalInit` is transcribed; its scaled-APR helper body is inlined at
  the initialization call site for parent override ordering (G6).
* Programmable-borrower branches are translated but out of scope (client
  answer 4).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Cdo

open _root_.Verity hiding pure bind
open _root_.Verity.EVM.Uint256
open _root_.Verity.Stdlib.Math
open Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber

verity_contract IdleCDOEpochVariant is IdleCDOCreditVault where
  storage
    isEpochRunning : Uint256 := slot 286
    allowAAWithdrawRequest : Uint256 := slot 1286001
    allowBBWithdrawRequest : Uint256 := slot 1286002
    epochDuration : Uint256 := slot 287
    instantWithdrawDelay : Uint256 := slot 288
    expectedEpochInterest : Uint256 := slot 289
    epochEndDate : Uint256 := slot 290
    instantWithdrawDeadline : Uint256 := slot 291
    lastEpochApr : Uint256 := slot 292
    instantWithdrawAprDelta : Uint256 := slot 293
    pendingWithdrawFees : Uint256 := slot 294
    lastEpochInterest : Uint256 := slot 295
    allowInstantWithdraw : Uint256 := slot 296
    disableInstantWithdraw : Uint256 := slot 1296001
    defaulted : Uint256 := slot 1296002
    keyring : Address := slot 1296003
    keyringPolicyId : Uint256 := slot 297
    bufferPeriod : Uint256 := slot 298
    keyringAllowWithdraw : Uint256 := slot 299
    interestForOverUnderPerformance : Int256 := slot 300
    isDepositDuringEpochDisabled : Uint256 := slot 301
    isInterestMinted : Uint256 := slot 1301001

  errors
    error NotAllowed()

  event_defs
    event AccrueInterest(interest : Uint256, fees : Uint256)
    event BorrowerDefault(funds : Uint256)

  interfaces
    -- G23 (fix #2439, Verity PR #2441): the seven auto-generated Solidity getters
    -- name public storage fields of the bound strategy (`manager` 208 and
    -- `borrower` 207 are `Address`, the others `Uint256` words at 212, 211,
    -- 213, 217, 221), so each typed call lowers to a view hop reading that
    -- Public getters of the strategy (G23: view hops reading its storage).
    interface IIdleCreditVault where
      function manager() view returns (Address)
      function borrower() view returns (Address)
      function pendingInstantWithdraws() view returns (Uint256)
      function pendingWithdraws() view returns (Uint256)
      function totEpochDeposits() view returns (Uint256)
      function unscaledApr() view returns (Uint256)
      function maxApr() view returns (Uint256)
      function apr0TotalPrincipal() view returns (Uint256)
      function previewLossAdjustedWithdrawFunds(Uint256) view returns (Uint256, Uint256)
      function prepareStopEpochWithApr0Resolved(Uint256, Bool) returns (Uint256, Uint256)
      function sendInterestAndDeposits(Uint256)
      function collectInstantWithdrawFunds(Uint256)
      function collectWithdrawFunds(Uint256)
      function reserveDefaultRecovery(Uint256)
      function finalizeDefaultRecovery(Uint256, Address) returns (Uint256)
      function requestWithdraw(Uint256, Address, Uint256)
      function requestInstantWithdraw(Uint256, Address)
      function claimWithdrawRequest(Address) returns (Uint256)
      function claimInstantWithdrawRequest(Address)
      function mintStrategyTokens(Uint256)
      function burnStrategyTokens(Uint256)
      function setAprsWithBuffer(Uint256, Uint256, Uint256)
    end
    interface IProgrammableBorrower where
      function onStartEpoch(Uint256)
      function onStopEpoch(Uint256, Bool) returns (Bool)
      function settleBorrowerInterest()
      function onDefault()
      function totalInterestDueNow() view returns (Uint256)
    end

  -- Bound callees (G1 fix #2430 since pin 6cbcbd51): a typed call on a
  -- parameter of a bound interface lowers to `Contract.hopCall` /
  -- `hopCallView` of the generated callee body at the runtime target. Since
  -- Verity PR #2441 (G24 fix #2440) every storage channel is namespaced per
  -- contract across the hop. The tranche bindings (`AATranche`, `BBTranche :
  -- IdleCDOTranche`, same callee, runtime-target dispatch of Verity PR #2458)
  -- and `token : IERC20Detailed` are declared in the parent
  -- `IdleCDOCreditVault` and merged into this contract's inherited copies.
  -- Contract-balance reads go through the parent's deferred
  -- `IERC20Upgradeable` (VERITY-GAP G25, see `_contractTokenBalance`).
  linked_contracts
    strategy : IIdleCreditVault := ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault

  -- ---------------------------------------------------------------------------
  -- VERITY-GAP wrappers: interface calls on storage-held addresses.
  -- ---------------------------------------------------------------------------
  -- Public getters of the strategy (G23: view hops reading its storage).
  function internal _strategyManager (_s : IIdleCreditVault) : Address := do
    let a ← _s.manager
    return a

  function internal _strategyBorrower (_s : IIdleCreditVault) : Address := do
    let a ← _s.borrower
    return a

  function internal _strategyPendingInstantWithdraws (_s : IIdleCreditVault) : Uint256 := do
    let v ← _s.pendingInstantWithdraws
    return v

  function internal _strategyPendingWithdraws (_s : IIdleCreditVault) : Uint256 := do
    let v ← _s.pendingWithdraws
    return v

  function internal _strategyTotEpochDeposits (_s : IIdleCreditVault) : Uint256 := do
    let v ← _s.totEpochDeposits
    return v

  function internal _strategyUnscaledApr (_s : IIdleCreditVault) : Uint256 := do
    let v ← _s.unscaledApr
    return v

  function internal _strategyMaxApr (_s : IIdleCreditVault) : Uint256 := do
    let v ← _s.maxApr
    return v

  function internal _strategyApr0TotalPrincipal (_s : IIdleCreditVault) : Uint256 := do
    let v ← _s.apr0TotalPrincipal
    return v

  -- L393 two-value view call (G14 typed tuple call on the bound strategy). The
  -- callee takes the executable call context (its `_lossActiveBasis` reads the
  -- CDO through the deferred link), so this wrapper forwards it (G26).
  function internal _strategyPreviewLossAdjustedWithdrawFunds (_s : IIdleCreditVault, _lossAmount : Uint256) : Tuple [Uint256, Uint256] := do
    let (pendingToFund, activeLoss) ← _s.previewLossAdjustedWithdrawFunds _lossAmount
    return (pendingToFund, activeLoss)

  -- L366-369 two-value state-changing call (G14 mutable typed tuple call on the
  -- bound strategy; the context is forwarded, G26).
  function internal reentrancy_trusted _strategyPrepareStopEpochWithApr0Resolved (_s : IIdleCreditVault, _interest : Uint256, _resolved : Bool) : Tuple [Uint256, Uint256] := do
    let (prepared, adjustedFees) ← _s.prepareStopEpochWithApr0Resolved _interest _resolved
    return (prepared, adjustedFees)

  function internal reentrancy_trusted _strategySendInterestAndDeposits (_s : IIdleCreditVault, _amount : Uint256) : Unit := do
    _s.sendInterestAndDeposits _amount

  function internal reentrancy_trusted _strategyCollectInstantWithdrawFunds (_s : IIdleCreditVault, _amount : Uint256) : Unit := do
    _s.collectInstantWithdrawFunds _amount

  function internal reentrancy_trusted _strategyCollectWithdrawFunds (_s : IIdleCreditVault, _amount : Uint256) : Unit := do
    _s.collectWithdrawFunds _amount

  function internal reentrancy_trusted _strategyReserveDefaultRecovery (_s : IIdleCreditVault, _amount : Uint256) : Unit := do
    _s.reserveDefaultRecovery _amount

  function internal reentrancy_trusted _strategyFinalizeDefaultRecovery (_s : IIdleCreditVault, _recoveredAmount : Uint256, _recoverySource : Address) : Uint256 := do
    let v ← _s.finalizeDefaultRecovery _recoveredAmount _recoverySource
    return v

  function internal reentrancy_trusted _strategyRequestWithdraw (_s : IIdleCreditVault, _amount : Uint256, _user : Address, _principal : Uint256) : Unit := do
    _s.requestWithdraw _amount _user _principal

  function internal reentrancy_trusted _strategyRequestInstantWithdraw (_s : IIdleCreditVault, _amount : Uint256, _user : Address) : Unit := do
    _s.requestInstantWithdraw _amount _user

  function internal reentrancy_trusted _strategyClaimWithdrawRequest (_s : IIdleCreditVault, _user : Address) : Uint256 := do
    let v ← _s.claimWithdrawRequest _user
    return v

  function internal reentrancy_trusted _strategyClaimInstantWithdrawRequest (_s : IIdleCreditVault, _user : Address) : Unit := do
    _s.claimInstantWithdrawRequest _user

  function internal reentrancy_trusted _strategyMintStrategyTokens (_s : IIdleCreditVault, _amount : Uint256) : Unit := do
    _s.mintStrategyTokens _amount

  function internal reentrancy_trusted _strategyBurnStrategyTokens (_s : IIdleCreditVault, _amount : Uint256) : Unit := do
    _s.burnStrategyTokens _amount

  function internal reentrancy_trusted _strategySetAprsWithBuffer (_s : IIdleCreditVault, _apr : Uint256, _duration : Uint256, _buffer : Uint256) : Unit := do
    _s.setAprsWithBuffer _apr _duration _buffer

  function internal reentrancy_trusted _borrowerOnStartEpoch (_b : IProgrammableBorrower, _pendingWithdraws : Uint256) : Unit := do
    _b.onStartEpoch _pendingWithdraws

  function internal reentrancy_trusted _borrowerOnStopEpoch (_b : IProgrammableBorrower, _amount : Uint256, _isClosing : Bool) : Bool := do
    let ok ← _b.onStopEpoch _amount _isClosing
    return ok

  function internal reentrancy_trusted _borrowerSettleBorrowerInterest (_b : IProgrammableBorrower) : Unit := do
    _b.settleBorrowerInterest

  function internal reentrancy_trusted _borrowerOnDefault (_b : IProgrammableBorrower) : Unit := do
    _b.onDefault

  function internal _borrowerTotalInterestDueNow (_b : IProgrammableBorrower) : Uint256 := do
    let v ← _b.totalInterestDueNow
    return v

  -- ---------------------------------------------------------------------------
  -- Helpers
  -- ---------------------------------------------------------------------------

  -- L99-101: `_checkNotAllowed(bool _revertCondition) internal pure`
  function internal pure _checkNotAllowed (_revertCondition : Bool) : Unit := do
    if _revertCondition then
      revert NotAllowed()
    else
      pure ()

  -- L93-95: `_checkOnlyOwnerOrManager() internal view`
  function allow_post_interaction_writes internal _checkOnlyOwnerOrManager () : Unit := do
    let sender ← msgSender
    let _owner ← owner
    -- short-circuit order preserved: `manager()` is only read when the sender
    -- is not the owner
    if sender != _owner then
      let _strategy ← getStorageAddr strategy
      let _manager ← _strategyManager _strategy
      _checkNotAllowed (sender != _manager)
    else
      pure ()

  -- L847-849: `_borrower() internal view`
  function internal _borrower () : Address := do
    let _strategy ← getStorageAddr strategy
    let b ← _strategyBorrower _strategy
    return b

  -- L859-861: `_pendingInstant() internal view`
  function internal _pendingInstant () : Uint256 := do
    let _strategy ← getStorageAddr strategy
    let p ← _strategyPendingInstantWithdraws _strategy
    return p

  -- L839-841: `_isInstantWithdrawEnabled() internal view virtual`
  function internal virtual _isInstantWithdrawEnabled () : Bool := do
    let _disableInstantWithdraw ← getStorage disableInstantWithdraw
    let _isProgrammableBorrower ← getStorage isProgrammableBorrower
    return (_disableInstantWithdraw == 0 && _isProgrammableBorrower == 0)

  -- L105-107: `_checkProgrammableBorrowerMode() internal view`
  function allow_post_interaction_writes internal _checkProgrammableBorrowerMode () : Unit := do
    let _isProgrammableBorrower ← getStorage isProgrammableBorrower
    if _isProgrammableBorrower != 0 then
      let _isInterestMinted ← getStorage isInterestMinted
      if _isInterestMinted == 0 then
        revert NotAllowed()
      else
        pure ()
      let pendingInstant ← _pendingInstant
      _checkNotAllowed (pendingInstant != 0)
    else
      pure ()

  -- L984-987: `isWalletAllowed(address _user) public view`
  function isWalletAllowed (_user : Address) : Bool := do
    let _keyring ← getStorageAddr keyring
    if _keyring == zeroAddress then
      return true
    else
      pure ()
    let _keyringPolicyId ← getStorage keyringPolicyId
    let ok ← _keyringCheckCredential _keyring _keyringPolicyId _user
    return ok

  -- L801-803: `_skimDonatedAssets() internal`
  function allow_post_interaction_writes internal reentrancy_trusted _skimDonatedAssets () : Unit := do
    let _feeReceiver ← getStorageAddr feeReceiver
    let _token ← getStorageAddr token
    let bal ← _contractTokenBalance _token
    _transferUnderlyings _feeReceiver bal

  -- L826-828: `_calcInterestWithApr(uint256 _amount, uint256 _apr) internal view`
  function internal _calcInterestWithApr (_amount : Uint256, _apr : Uint256) : Uint256 := do
    let aprPct ← divPanic _apr 100
    let prod1 ← mulPanic _amount aprPct
    let _epochDuration ← getStorage epochDuration
    let prod2 ← mulPanic prod1 _epochDuration
    -- 365 days * ONE_TRANCHE_TOKEN
    let denom ← mulPanic 31536000 ONE_TRANCHE_TOKEN
    let r ← divPanic prod2 denom
    return r

  -- L819-821: `_calcInterest(uint256 _amount) internal view`
  function allow_post_interaction_writes internal _calcInterest (_amount : Uint256) : Uint256 := do
    let apr ← _getStrategyApr
    let r ← _calcInterestWithApr _amount apr
    return r

  -- L834-837: `_trancheToUnderlyings(uint256 _amount, address _tranche) internal view`
  function allow_post_interaction_writes internal _trancheToUnderlyings (_amount : Uint256, _tranche : IdleCDOTranche) : Uint256 := do
    if _amount == 0 then
      return 0
    else
      pure ()
    let savedNav ← _lastSavedNAV _tranche
    let supply ← _trancheSupply _tranche
    let prod ← mulPanic _amount savedNav
    let r ← divPanic prod supply
    return r

  -- L841-843: `_checkTranche(address _tranche) internal view`
  function internal _checkTranche (_tranche : Address) : Unit := do
    let _AATranche ← getStorageAddr AATranche
    let _BBTranche ← getStorageAddr BBTranche
    _checkNotAllowed (_tranche != _AATranche && _tranche != _BBTranche)

  -- L909-912: `_calcTrancheInterestShare(uint256 _totalInterest, address _tranche) internal view`
  function internal _calcTrancheInterestShare (_totalInterest : Uint256, _tranche : Address) : Uint256 := do
    let ratio ← getStorage trancheAPRSplitRatio
    let _AATranche ← getStorageAddr AATranche
    let mut share := ratio
    if _tranche == _AATranche then
      share := ratio
    else
      let bb ← subPanic FULL_ALLOC ratio
      share := bb
    let prod ← mulPanic _totalInterest share
    let r ← divPanic prod FULL_ALLOC
    return r

  -- L944-950: `_withdrawRequestManagementFeeDuration() private view`
  function internal _withdrawRequestManagementFeeDuration () : Uint256 := do
    let _epochEndDate ← getStorage epochEndDate
    let _bufferPeriod ← getStorage bufferPeriod
    let bufferEnd ← addPanic _epochEndDate _bufferPeriod
    let _epochDuration ← getStorage epochDuration
    let mut _duration := _epochDuration
    let now ← blockTimestamp
    if now < bufferEnd then
      let remainingBuffer ← subPanic bufferEnd now
      let d ← addPanic _duration remainingBuffer
      _duration := d
    else
      pure ()
    return _duration

  -- L926-930: `_totalWithdrawFees(uint256 _principal, uint256 _interest) private view`
  function allow_post_interaction_writes internal _totalWithdrawFees (_principal : Uint256, _interest : Uint256) : Uint256 := do
    let feeDuration ← _withdrawRequestManagementFeeDuration
    let _mgmtFee ← _calculateManagementFee _principal feeDuration
    let perf ← _performanceFee _interest _mgmtFee
    let total ← addPanic _mgmtFee perf
    return total

  -- L743-748: `_projectedTrancheNAV(uint256 interest, uint256 amount) private view returns (uint256)`
  function allow_post_interaction_writes internal _projectedTrancheNAV (interest : Uint256, amount : Uint256) : Uint256 := do
    let _lastNAVAA ← getStorage lastNAVAA
    let nav ← addPanic _lastNAVAA amount
    let _epochEndDate ← getStorage epochEndDate
    let now ← blockTimestamp
    let rem ← subPanic _epochEndDate now
    let managementFees ← _calculateManagementFee nav rem
    let _unclaimedFees ← getStorage unclaimedFees
    let _openingUnclaimedFees ← getStorage openingUnclaimedFees
    let mgmtPlusUnclaimed ← addPanic managementFees _unclaimedFees
    let epochMgmtFees ← subPanic mgmtPlusUnclaimed _openingUnclaimedFees
    let perf ← _performanceFee interest epochMgmtFees
    let netInterest ← subPanic interest perf
    let navWithInt ← addPanic nav netInterest
    let projected ← subPanic navWithInt managementFees
    return projected

  -- L872-874: `_collectInstantWithdrawFunds(uint256 amount) private`
  function internal reentrancy_trusted _collectInstantWithdrawFunds (amount : Uint256) : Unit := do
    let _strategy ← getStorageAddr strategy
    _strategyCollectInstantWithdrawFunds _strategy amount

  -- L942-944: `_getUnscaledApr(IdleCreditVault credit) private view returns (uint256)`
  function internal _getUnscaledApr (credit : IIdleCreditVault) : Uint256 := do
    let apr ← _strategyUnscaledApr credit
    return apr

  -- L950-957: `_isSingleTrancheFixedRate(IdleCreditVault credit) private view returns (bool)`
  function internal _isSingleTrancheFixedRate (credit : IIdleCreditVault) : Bool := do
    let _isProgrammableBorrower ← getStorage isProgrammableBorrower
    let _isAYSActive ← getStorage isAYSActive
    let _isBBDepositEnabled ← getStorage isBBDepositEnabled
    if _isProgrammableBorrower != 0 || _isAYSActive != 0 || _isBBDepositEnabled != 0 then
      return false
    else
      let _BBTranche ← getStorageAddr BBTranche
      let bbSupply ← _trancheSupply _BBTranche
      if bbSupply != 0 then
        return false
      else
        let unscaled ← _getUnscaledApr credit
        return (unscaled != 0)

  -- L963-966: `_availableInterest(uint256 grossInterest) internal view returns (uint256)`
  function internal _availableInterest (grossInterest : Uint256) : Uint256 := do
    let adjustment ← getStorage interestForOverUnderPerformance
    let adjustedInterest ← addPanic (toInt256 grossInterest) adjustment
    if adjustedInterest > toInt256 0 then
      return (toUint256 adjustedInterest)
    else
      return 0

  -- L900-931: `_calcInterestWithdrawRequest(uint256 _amount, address _tranche) internal view returns (uint256 _interest, int256 _diff)`
  function allow_post_interaction_writes internal _calcInterestWithdrawRequest (_amount : Uint256, _tranche : Address) : Tuple [Uint256, Int256] := do
    let _duration ← getStorage epochDuration
    if _duration == 0 then
      return (0, toInt256 0)
    else
      let _strategy ← getStorageAddr strategy
      let unscaled ← _getUnscaledApr _strategy
      if unscaled == 0 then
        return (0, toInt256 0)
      else
        pure ()
    let _buffer ← getStorage bufferPeriod
    let _totalDuration ← addPanic _duration _buffer
    -- Withdrawal receipts earn epoch interest excluding the buffer.
    let managed ← _managedContractValue()
    let vaultInterest ← _calcInterest managed
    let scaledVault ← mulPanic vaultInterest _duration
    let grossVault ← divPanic scaledVault _totalDuration
    let availVault ← _availableInterest grossVault
    let totTrancheInterest ← _calcTrancheInterestShare availVault _tranche
    -- L918-920
    let _trancheBal ← _lastSavedNAV _tranche
    let mut _interest := 0
    if _trancheBal == 0 then
      _interest := 0
    else
      let prod ← mulPanic _amount totTrancheInterest
      let i ← divPanic prod _trancheBal
      _interest := i
    let amountInterest ← _calcInterest _amount
    let scaledAmount ← mulPanic amountInterest _duration
    let principalInterest ← divPanic scaledAmount _totalDuration
    let _diff ← subPanic (toInt256 principalInterest) (toInt256 _interest)
    return (_interest, _diff)

  -- L544-546: `_setScaledApr(uint256 _newApr) internal`
  function internal reentrancy_trusted _setScaledApr (_newApr : Uint256) : Unit := do
    let _strategy ← getStorageAddr strategy
    let _epochDuration ← getStorage epochDuration
    let _bufferPeriod ← getStorage bufferPeriod
    _strategySetAprsWithBuffer _strategy _newApr _epochDuration _bufferPeriod

  -- L67-90: `_additionalInit() internal virtual override`.
  function internal reentrancy_trusted allow_post_interaction_writes override _additionalInit () : Unit := do
    -- L69
    setStorage isAYSActive 0
    -- L72-76; Solidity checked timestamp subtraction.
    setStorage epochDuration 2592000
    setStorage bufferPeriod 432000
    let now ← blockTimestamp
    let firstEpochEnd ← subPanic now 432000
    setStorage epochEndDate firstEpochEnd
    -- L79-86
    setStorage allowAAWithdrawRequest 1
    setStorage allowBBWithdrawRequest 1
    setStorage disableInstantWithdraw 1
    setStorage isDepositDuringEpochDisabled 1
    -- L89; _setScaledApr L544-546 inlined for G6 parent override ordering.
    let apr ← _getStrategyApr
    let strat ← getStorageAddr strategy
    let duration ← getStorage epochDuration
    let buffer ← getStorage bufferPeriod
    _initStrategySetAprsWithBuffer strat apr duration buffer

  -- L577-599: `_handleBorrowerDefault(uint256 funds) internal`
  function internal reentrancy_trusted allow_post_interaction_writes _handleBorrowerDefault (funds : Uint256) : Unit := do
    setStorage defaulted 1
    let _isProgrammableBorrower ← getStorage isProgrammableBorrower
    if _isProgrammableBorrower != 0 then
      let b ← _borrower
      _borrowerOnDefault b
    else
      pure ()
    let isPaused ← paused
    if isPaused then
      pure ()
    else
      _pause
    setStorage isEpochRunning 0
    setStorage allowAAWithdrawRequest 0
    setStorage allowBBWithdrawRequest 0
    emit "BorrowerDefault" [funds]

  -- L991-995: `_startEpochProgrammableBorrower(uint256 _pendingWithdraws) internal`
  function allow_post_interaction_writes internal reentrancy_trusted _startEpochProgrammableBorrower (_pendingWithdraws : Uint256) : Unit := do
    let _isProgrammableBorrower ← getStorage isProgrammableBorrower
    if _isProgrammableBorrower != 0 then
      let b ← _borrower
      _borrowerOnStartEpoch b _pendingWithdraws
    else
      pure ()

  -- L1022-1030: `_resolveStopEpochInterest(uint256 _interest) internal view`
  function allow_post_interaction_writes internal _resolveStopEpochInterest (_interest : Uint256) : Uint256 := do
    let _isProgrammableBorrower ← getStorage isProgrammableBorrower
    if _isProgrammableBorrower != 0 then
      _checkNotAllowed (_interest > 1)
      let b ← _borrower
      let due ← _borrowerTotalInterestDueNow b
      let feeFloor ← getStorage pendingWithdrawFees
      let resolved ← addPanic due feeFloor
      return resolved
    else
      pure ()
    return _interest

  -- L602-615: `_emergencyShutdown(bool isAAWithdrawAllowed) internal override`
  function allow_post_interaction_writes internal override _emergencyShutdown (isAAWithdrawAllowed : Bool) : Unit := do
    let isPaused ← paused
    if isPaused then
      pure ()
    else
      _pause
    if isAAWithdrawAllowed then
      pure ()
    else
      setStorage allowAAWithdrawRequest 0
    setStorage allowBBWithdrawRequest 0
    setStorage skipDefaultCheck 1

  -- L635-637: `_beforeUnpause() internal view override`
  function internal override _beforeUnpause () : Unit := do
    let _defaulted ← getStorage defaulted
    let _isEpochRunning ← getStorage isEpochRunning
    let _skipDefaultCheck ← getStorage skipDefaultCheck
    -- `_checkNotAllowed` inlined: override bodies cannot reference child helpers (VERITY-GAP G6)
    if _defaulted != 0 || _isEpochRunning != 0 || _skipDefaultCheck != 0 then
      revert NotAllowed()
    else
      pure ()

  -- L308-311: `sendFundsToBorrower(uint256 _amount) external`
  function allow_post_interaction_writes reentrancy_trusted sendFundsToBorrower (_amount : Uint256) : Unit := do
    let sender ← msgSender
    let self ← contractAddress
    _checkNotAllowed (sender != self)
    let b ← _borrower
    _transferUnderlyings b _amount

  -- L550-553: `getFundsFromBorrower(uint256 _amount) external`
  function allow_post_interaction_writes reentrancy_trusted getFundsFromBorrower (_amount : Uint256) : Unit := do
    let sender ← msgSender
    let self ← contractAddress
    _checkNotAllowed (sender != self)
    let b ← _borrower
    _transferUnderlyingsFrom b self _amount

  -- ---------------------------------------------------------------------------
  -- Overrides of IdleCDOCreditVault (elaborated at the parent's position, so
  -- they may only use parent-level helpers; child helpers are inlined).
  -- ---------------------------------------------------------------------------

  -- L157-161: `updateAccounting() external override`
  function reentrancy_trusted allow_post_interaction_writes override updateAccounting () : Unit := do
    _checkOnlyOwnerOrGuardian
    -- inlined `_skimDonatedAssets()` (L794-796)
    let _feeReceiver ← getStorageAddr feeReceiver
    let _token ← getStorageAddr token
    let bal ← _contractTokenBalance _token
    _transferUnderlyings _feeReceiver bal
    _forceUpdateAccounting()

  -- L644-650: `_deposit(uint256 _amount, address _tranche) internal override whenNotPaused`
  function internal reentrancy_trusted allow_post_interaction_writes override _deposit (_amount : Uint256, _tranche : IdleCDOTranche) with whenNotPaused : Uint256 := do
    -- inlined `_checkNotAllowed(!isWalletAllowed(msg.sender))` (L645, L984-987)
    let sender ← msgSender
    let _keyring ← getStorageAddr keyring
    if _keyring == zeroAddress then
      pure ()
    else
      let _keyringPolicyId ← getStorage keyringPolicyId
      let allowed ← _keyringCheckCredential _keyring _keyringPolicyId sender
      if allowed then
        pure ()
      else
        revert NotAllowed()
    -- inlined `_skimDonatedAssets()` (L647)
    let _feeReceiver ← getStorageAddr feeReceiver
    let _token ← getStorageAddr token
    let donated ← _contractTokenBalance _token
    _transferUnderlyings _feeReceiver donated
    -- inlined `super._deposit(_amount, _tranche)` (IdleCDOCreditVault L191-212)
    if _amount == 0 then
      return 0
    else
      pure ()
    _guarded _amount
    let _accountingOk ← _updateAccounting()
    let _preBal ← _contractTokenBalance _token
    let self ← contractAddress
    _transferUnderlyingsFrom sender self _amount
    let _postBal ← _contractTokenBalance _token
    let received ← subPanic _postBal _preBal
    let _minted ← _mintSharesAtCurrPrice received sender _tranche
    let ratio ← _getAARatio true
    _updateSplitRatio ratio
    _depositInStrategy _amount
    return _minted

  -- L619-632: `restoreOperations() external override`
  function allow_post_interaction_writes override restoreOperations () : Unit := do
    _checkOnlyOwner
    let _defaulted ← getStorage defaulted
    let _priceAA ← getStorage priceAA
    -- `_checkNotAllowed` inlined: override bodies cannot reference child helpers (VERITY-GAP G6)
    if _defaulted != 0 || _priceAA == 0 then
      revert NotAllowed()
    else
      pure ()
    setStorage skipDefaultCheck 0
    let _isEpochRunning ← getStorage isEpochRunning
    if _isEpochRunning != 0 then
      pure ()
    else
      let isPaused ← paused
      if isPaused then
        _unpause
      else
        pure ()
      setStorage allowAAWithdrawRequest 1
      setStorage allowBBWithdrawRequest 1

  -- ---------------------------------------------------------------------------
  -- Owner / manager methods (L117-180)
  -- ---------------------------------------------------------------------------

  -- L117-125: `setEpochParams(uint256 _epochDuration, uint256 _bufferPeriod) public`
  function reentrancy_trusted allow_post_interaction_writes setEpochParams (_epochDuration : Uint256, _bufferPeriod : Uint256) : Unit := do
    _checkOnlyOwnerOrManager
    let _defaulted ← getStorage defaulted
    let _isEpochRunning ← getStorage isEpochRunning
    let currentDuration ← getStorage epochDuration
    _checkNotAllowed (_defaulted != 0 || _isEpochRunning != 0 || _epochDuration == 0 || currentDuration == 0)
    setStorage epochDuration _epochDuration
    setStorage bufferPeriod _bufferPeriod

  -- L131-137: `setInstantWithdrawParams(uint256 _delay, uint256 _aprDelta, bool _disable) public virtual`
  function reentrancy_trusted allow_post_interaction_writes virtual setInstantWithdrawParams (_delay : Uint256, _aprDelta : Uint256, _disable : Bool) : Unit := do
    _checkOnlyOwnerOrManager
    let isPaused ← paused
    _checkNotAllowed isPaused
    setStorage instantWithdrawDelay _delay
    setStorage instantWithdrawAprDelta _aprDelta
    if _disable then
      setStorage disableInstantWithdraw 1
    else
      setStorage disableInstantWithdraw 0

  -- L142-146: `setKeyringParams(address _keyring, uint256 _keyringPolicyId) external`
  function reentrancy_trusted allow_post_interaction_writes setKeyringParams (_keyring : Address, _keyringPolicyId : Uint256) : Unit := do
    _checkOnlyOwnerOrManager
    setStorageAddr keyring _keyring
    setStorage keyringPolicyId _keyringPolicyId

  -- L150-153: `setIsDepositDuringEpochDisabled(bool _isDisabled) external`
  function reentrancy_trusted allow_post_interaction_writes setIsDepositDuringEpochDisabled (_isDisabled : Bool) : Unit := do
    _checkOnlyOwnerOrManager
    if _isDisabled then
      setStorage isDepositDuringEpochDisabled 1
    else
      setStorage isDepositDuringEpochDisabled 0

  -- L167-175: `setIsInterestMinted(bool _isMinted) external`
  function allow_post_interaction_writes setIsInterestMinted (_isMinted : Bool) : Unit := do
    _checkOnlyOwner
    let _isProgrammableBorrower ← getStorage isProgrammableBorrower
    let _isInterestMinted ← getStorage isInterestMinted
    let _isEpochRunning ← getStorage isEpochRunning
    let _lastEpochInterest ← getStorage lastEpochInterest
    _checkNotAllowed (
      (_isMinted == false && _isProgrammableBorrower != 0) ||
      (((_isMinted && _isInterestMinted == 0) || (_isMinted == false && _isInterestMinted != 0)) &&
        _isEpochRunning == 0 && _lastEpochInterest != 0)
    )
    if _isMinted then
      setStorage isInterestMinted 1
    else
      setStorage isInterestMinted 0

  -- L176-180: `setIsProgrammableBorrower(bool _isProgrammable) external`
  function allow_post_interaction_writes setIsProgrammableBorrower (_isProgrammable : Bool) : Unit := do
    _checkOnlyOwner
    let _isEpochRunning ← getStorage isEpochRunning
    _checkNotAllowed (_isEpochRunning != 0)
    if _isProgrammable then
      setStorage isProgrammableBorrower 1
    else
      setStorage isProgrammableBorrower 0

  -- L194-226: `finalizeDefault(uint256 _recoveredAmount, address _recoverySource) external`
  function reentrancy_trusted allow_post_interaction_writes finalizeDefault (_recoveredAmount : Uint256, _recoverySource : Address) : Unit := do
    _checkOnlyOwnerOrManager
    _skimDonatedAssets()
    let _strategy ← getStorageAddr strategy
    let defaultBBNav ← _strategyFinalizeDefaultRecovery _strategy _recoveredAmount _recoverySource
    -- L202-206
    setStorage fee 0
    setStorage managementFee 0
    setStorage pendingManagementFees 0
    setStorage unclaimedFees 0
    let now ← blockTimestamp
    setStorage latestHarvestBlock now
    -- L209-210
    setStorage lastNAVBB defaultBBNav
    let _strategyToken ← getStorageAddr strategyToken
    let strategyTokenBalance ← _contractTokenBalance _strategyToken
    let navAA ← subPanic strategyTokenBalance defaultBBNav
    setStorage lastNAVAA navAA
    -- L213
    _forceUpdateAccounting()
    -- L215-224
    setStorage expectedEpochInterest 0
    setStorage pendingWithdrawFees 0
    setStorage allowAAWithdrawRequest 1
    setStorage allowBBWithdrawRequest 1
    setStorage allowInstantWithdraw 1
    setStorage disableInstantWithdraw 1
    setStorage epochDuration 0
    setStorage epochEndDate 0
    _setScaledApr 0

  -- L234-306: `startEpoch() external`
  function reentrancy_trusted allow_post_interaction_writes startEpoch ()
    local_obligations [manual_low_level_refinement := assumed "tryCall/selfCall compilation model is CALL-with-status to self; selector encoding is a documented gap."]
    : Unit := do
    _checkOnlyOwnerOrManager
    -- L239-240 (short-circuit order preserved: the checked sum is only
    -- evaluated when `defaulted` is false)
    let _epochDuration ← getStorage epochDuration
    let _defaulted ← getStorage defaulted
    if _defaulted != 0 then
      revert NotAllowed()
    else
      let now ← blockTimestamp
      let _epochEndDate ← getStorage epochEndDate
      let _bufferPeriod ← getStorage bufferPeriod
      let bufferEnd ← addPanic _epochEndDate _bufferPeriod
      _checkNotAllowed (now < bufferEnd || _epochDuration == 0)
    _checkProgrammableBorrowerMode
    _skimDonatedAssets()
    -- L245-254: opening carried fees must already be reflected in saved NAV
    let _accountingOk ← _updateAccounting()
    let _unclaimedFees0 ← getStorage unclaimedFees
    setStorage openingUnclaimedFees _unclaimedFees0
    setStorage isEpochRunning 1
    _pause
    setStorage allowAAWithdrawRequest 0
    setStorage allowBBWithdrawRequest 0
    let _strategy ← getStorageAddr strategy
    -- L262-265
    let contractValue ← getContractValue()
    let activeInterest ← _calcInterest contractValue
    let available ← _availableInterest activeInterest
    let _pendingWithdrawFees ← getStorage pendingWithdrawFees
    let expected ← addPanic _pendingWithdrawFees available
    setStorage expectedEpochInterest expected
    setStorage interestForOverUnderPerformance (toInt256 0)
    -- L268-270
    let now ← blockTimestamp
    let endDate ← addPanic now _epochDuration
    setStorage epochEndDate endDate
    let _instantWithdrawDelay ← getStorage instantWithdrawDelay
    let deadline ← addPanic now _instantWithdrawDelay
    setStorage instantWithdrawDeadline deadline
    -- L273-276
    let _totEpochDeposits ← _strategyTotEpochDeposits _strategy
    let _isInterestMinted ← getStorage isInterestMinted
    let mut _toSend := _totEpochDeposits
    if _isInterestMinted != 0 then
      _toSend := _totEpochDeposits
    else
      let _lastEpochInterest ← getStorage lastEpochInterest
      let s ← addPanic _lastEpochInterest _totEpochDeposits
      _toSend := s
    _strategySendInterestAndDeposits _strategy _toSend
    -- L281-284
    let pendingInstant ← _pendingInstant
    let _token ← getStorageAddr token
    let totUnderlyings ← _contractTokenBalance _token
    let _pendingWithdraws ← _strategyPendingWithdraws _strategy
    let mut toCollect := pendingInstant
    if pendingInstant > totUnderlyings then
      toCollect := totUnderlyings
    else
      pure ()
    _collectInstantWithdrawFunds toCollect
    -- L286-303
    if pendingInstant > totUnderlyings then
      _startEpochProgrammableBorrower _pendingWithdraws
    else
      setStorage allowInstantWithdraw 1
      let _toBorrower ← subPanic totUnderlyings pendingInstant
      tryCall (selfCall sendFundsToBorrower(_toBorrower)) then
        (do
          _startEpochProgrammableBorrower _pendingWithdraws)
      catch
        (do
          _transferUnderlyings _strategy _toBorrower
          _strategyReserveDefaultRecovery _strategy _toBorrower
          _handleBorrowerDefault _toBorrower)

  -- (declared before `_stopEpoch`: callee-first order, VERITY-GAP G13)
  -- L537: `_beforeStopEpoch(bool _isClosing) internal view virtual returns (uint256)`
  function internal virtual _beforeStopEpoch (_isClosing : Bool) : Uint256 := do
    return 0

  -- L540: `_afterStopEpochWithDuration() internal virtual {}`
  function internal virtual _afterStopEpochWithDuration () : Unit := do
    pure ()

  -- L332-512: `_stopEpoch(uint256 _newApr, uint256 _interest, uint256 _lossAmount) private`
  function internal reentrancy_trusted allow_post_interaction_writes _stopEpoch (_newApr : Uint256, _interest0 : Uint256, _lossAmount0 : Uint256)
    local_obligations [manual_low_level_refinement := assumed "tryCall/selfCall compilation model is CALL-with-status to self; selector encoding is a documented gap."]
    : Unit := do
    _checkOnlyOwnerOrManager
    let _isRequestingAllFunds := _interest0 == 1
    _checkProgrammableBorrowerMode
    let _strategy ← getStorageAddr strategy
    let _pendingWithdrawFees0 ← getStorage pendingWithdrawFees
    let mut _pendingWithdrawFees := _pendingWithdrawFees0
    -- L340-351
    let _isEpochRunning ← getStorage isEpochRunning
    let now ← blockTimestamp
    let _epochEndDate ← getStorage epochEndDate
    -- short-circuit order preserved: `_pendingInstant()` (a strategy read) is
    -- only evaluated when the epoch is running and its end date has passed
    if _isEpochRunning == 0 || now < _epochEndDate then
      revert NotAllowed()
    else
      let pendingInstant ← _pendingInstant
      _checkNotAllowed (pendingInstant != 0)
    if _interest0 > 1 then
      let singleFixed ← _isSingleTrancheFixedRate _strategy
      let mut minOverrideInterest := _pendingWithdrawFees
      if singleFixed then
        let _expectedEpochInterest0 ← getStorage expectedEpochInterest
        minOverrideInterest := _expectedEpochInterest0
      else
        pure ()
      if _interest0 < minOverrideInterest then
        revert NotAllowed()
      else
        let currentApr ← _getUnscaledApr _strategy
        _checkNotAllowed (_newApr != currentApr)
    else
      pure ()
    -- L353-378
    let mut _totBorrowed := 0
    let beforeStop ← _beforeStopEpoch _isRequestingAllFunds
    _totBorrowed := beforeStop
    _skimDonatedAssets()
    if _lossAmount0 != 0 then
      _checkNotAllowed (_interest0 != 0)
      let singleFixedLoss ← _isSingleTrancheFixedRate _strategy
      if singleFixedLoss then
        pure ()
      else
        setStorage expectedEpochInterest _pendingWithdrawFees
    else
      pure ()
    let resolved ← _resolveStopEpochInterest _interest0
    let _interest := resolved
    -- Cap realized yield before APR-zero settlement splits it between active and withdrawing lenders.
    if _isRequestingAllFunds == false && _interest > 1 then
      let _maxApr ← _strategyMaxApr _strategy
      if _maxApr != 0 then
        let contractValue ← getContractValue()
        let apr0Principal ← _strategyApr0TotalPrincipal _strategy
        let capBase ← addPanic contractValue apr0Principal
        let cap ← _calcInterestWithApr capBase _maxApr
        let capWithFees ← addPanic cap _pendingWithdrawFees
        _checkNotAllowed (_interest > capWithFees)
      else
        pure ()
    else
      pure ()
    -- L380-385 (typed two-value call on the bound strategy; a callee revert bubbles)
    let _isProg2 ← getStorage isProgrammableBorrower
    let (prepared, adjustedFees) ← _strategyPrepareStopEpochWithApr0Resolved _strategy _interest (_isProg2 != 0)
    let mut _expectedInterest := prepared
    _pendingWithdrawFees := adjustedFees
    let _pendingWithdraws0 ← _strategyPendingWithdraws _strategy
    let mut _pendingWithdraws := _pendingWithdraws0
    -- L387-398
    let _grossInterest := _expectedInterest
    if _isRequestingAllFunds then
      let _strategyToken ← getStorageAddr strategyToken
      let strategyTokenBalance ← _contractTokenBalance _strategyToken
      let tb ← addPanic _totBorrowed strategyTokenBalance
      _totBorrowed := tb
      let ei ← addPanic _expectedInterest _totBorrowed
      _expectedInterest := ei
    else
      pure ()
    let _isInterestMinted ← getStorage isInterestMinted
    let _mintInterest := _isInterestMinted != 0 && _isRequestingAllFunds == false
    let mut _amountToPullFromBorrower := _expectedInterest
    if _mintInterest then
      _amountToPullFromBorrower := 0
    else
      pure ()
    -- L384
    _accrueManagementFee()
    -- L388-389
    setStorage expectedEpochInterest _grossInterest
    setStorage pendingWithdrawFees _pendingWithdrawFees
    -- L393 (typed two-value view call on the bound strategy; a callee revert bubbles)
    let (pendingToFund, activeLoss) ← _strategyPreviewLossAdjustedWithdrawFunds _strategy _lossAmount0
    _pendingWithdraws := pendingToFund
    let _lossAmount := activeLoss
    -- L395-404
    let _isProgrammableBorrower ← getStorage isProgrammableBorrower
    let mut borrowerDefaulted := 0
    if _isProgrammableBorrower != 0 then
      let b ← _borrower
      let requested ← addPanic _amountToPullFromBorrower _pendingWithdraws
      let ok ← _borrowerOnStopEpoch b requested _isRequestingAllFunds
      if ok then
        pure ()
      else
        -- L401-402: `_handleBorrowerDefault(...); return;` (no `return ()` in the DSL:
        -- the remainder of the function is skipped through `borrowerDefaulted`)
        _handleBorrowerDefault requested
        borrowerDefaulted := 1
    else
      pure ()
    -- L408-505
    let toPull ← addPanic _amountToPullFromBorrower _pendingWithdraws
    if borrowerDefaulted != 0 then
      pure ()
    else
     tryCall (selfCall getFundsFromBorrower(toPull)) then
       (do
         -- L410
         _strategyCollectWithdrawFunds _strategy _pendingWithdraws
         -- L413-415
         if _mintInterest && _isProgrammableBorrower != 0 then
           let b ← _borrower
           _borrowerSettleBorrowerInterest b
         else
           pure ()
         -- L418-420
         if _mintInterest then
           pure ()
         else
           _transferFeeUnderlyings _pendingWithdrawFees
         -- L422-426
         if _isRequestingAllFunds then
           _transferUnderlyings _strategy _totBorrowed
         else
           pure ()
         -- L436-439: charge performance fees on active interest minus epoch management fees
         let _interestForPerf ← subPanic _grossInterest _pendingWithdrawFees
         let _unclaimedForPerf ← getStorage unclaimedFees
         let _openingFees ← getStorage openingUnclaimedFees
         let _epochMgmtFees ← subPanic _unclaimedForPerf _openingFees
         let _perfFees ← _performanceFee _interestForPerf _epochMgmtFees
         let _nextUnclaimedFees ← addPanic _unclaimedForPerf _perfFees
         setStorage unclaimedFees _nextUnclaimedFees
         -- L440-445
         if _mintInterest then
           if _grossInterest != 0 then
             _strategyMintStrategyTokens _strategy _grossInterest
           else
             pure ()
           let _unclaimedFees0 ← getStorage unclaimedFees
           let withFees ← addPanic _unclaimedFees0 _pendingWithdrawFees
           setStorage unclaimedFees withFees
         else
           pure ()
         -- L436
         let _accountingOk2 ← _updateAccounting()
         -- L439-457
         let _fees0 ← getStorage unclaimedFees
         let mut _fees := _fees0
         if _mintInterest then
           if _fees != 0 then
             let feeReceiverAmount ← _feeReceiverAmount _fees
             let _feeReceiver ← getStorageAddr feeReceiver
             let _AATranche ← getStorageAddr AATranche
             if feeReceiverAmount != 0 then
               let _mintedShares ← _mintSharesAtCurrPrice feeReceiverAmount _feeReceiver _AATranche
             else
               pure ()
             let _owner ← owner
             let ownerAmount ← subPanic _fees feeReceiverAmount
             let _mintedShares2 ← _mintSharesAtCurrPrice ownerAmount _owner _AATranche
             let ratio ← _getAARatio true
             _updateSplitRatio ratio
           else
             pure ()
         else
           let mut _availableForFees := 0
           if _grossInterest > _pendingWithdrawFees then
             let a ← subPanic _grossInterest _pendingWithdrawFees
             _availableForFees := a
           else
             _availableForFees := 0
           if _fees > _availableForFees then
             _fees := _availableForFees
           else
             pure ()
           _transferFeeUnderlyings _fees
         -- L459
         let _unclaimedFees1 ← getStorage unclaimedFees
         let remainingFees ← subPanic _unclaimedFees1 _fees
         setStorage unclaimedFees remainingFees
         -- L461-466
         let mut _totalFees := _fees
         if _mintInterest then
           _totalFees := _fees
         else
           let t ← addPanic _fees _pendingWithdrawFees
           _totalFees := t
         let mut netInterest := 0
         if _grossInterest > _totalFees then
           let n ← subPanic _grossInterest _totalFees
           netInterest := n
         else
           netInterest := 0
         setStorage lastEpochInterest netInterest
         if _mintInterest then
           _depositInStrategy 0
         else
           _depositInStrategy netInterest
         -- L469-471
         let unscaled ← _getUnscaledApr _strategy
         setStorage lastEpochApr unscaled
         _setScaledApr _newApr
         -- L474-476
         setStorage isEpochRunning 0
         setStorage expectedEpochInterest 0
         setStorage pendingWithdrawFees 0
         -- L478-483
         let _skipDefaultCheck ← getStorage skipDefaultCheck
         if _skipDefaultCheck == 0 then
           _unpause
           setStorage allowAAWithdrawRequest 1
           setStorage allowBBWithdrawRequest 1
         else
           pure ()
         -- L486
         if _isRequestingAllFunds then
           setStorage allowInstantWithdraw 1
         else
           setStorage allowInstantWithdraw 0
         -- L488-493
         if _isRequestingAllFunds then
           setStorage disableInstantWithdraw 1
           setStorage epochDuration 0
           setStorage epochEndDate 0
           setStorage managementFee 0
         else
           pure ()
         -- L495
         let accrued ← subPanic _expectedInterest _totBorrowed
         emit "AccrueInterest" [accrued, _totalFees]
         -- L502-506
         if _lossAmount != 0 then
           _strategyBurnStrategyTokens _strategy _lossAmount
           _forceUpdateAccounting()
         else
           pure ())
     catch
       (do
         let requested ← addPanic _amountToPullFromBorrower _pendingWithdraws
         _handleBorrowerDefault requested)

  -- L322-324: `stopEpoch(uint256 _newApr, uint256 _interest) public`
  function reentrancy_trusted allow_post_interaction_writes stopEpoch (_newApr : Uint256, _interest : Uint256) : Unit := do
    _stopEpoch _newApr _interest 0

  -- L520-530: `stopEpochWithDuration(uint256 _newApr, uint256 _interest, uint256 _duration, uint256 _lossAmount) public`
  function reentrancy_trusted allow_post_interaction_writes stopEpochWithDuration (_newApr : Uint256, _interest : Uint256, _duration : Uint256, _lossAmount : Uint256) : Unit := do
    _stopEpoch _newApr _interest _lossAmount
    let _defaulted ← getStorage defaulted
    if _interest != 1 && _defaulted == 0 then
      let _bufferPeriod ← getStorage bufferPeriod
      setEpochParams _duration _bufferPeriod
      _setScaledApr _newApr
    else
      pure ()
    _afterStopEpochWithDuration

  -- L558-574: `getInstantWithdrawFunds() external`
  function reentrancy_trusted allow_post_interaction_writes getInstantWithdrawFunds ()
    local_obligations [manual_low_level_refinement := assumed "tryCall/selfCall compilation model is CALL-with-status to self; selector encoding is a documented gap."]
    : Unit := do
    _checkOnlyOwnerOrManager
    let _isProgrammableBorrower ← getStorage isProgrammableBorrower
    let _isEpochRunning ← getStorage isEpochRunning
    let now ← blockTimestamp
    let _instantWithdrawDeadline ← getStorage instantWithdrawDeadline
    _checkNotAllowed (_isProgrammableBorrower != 0 || _isEpochRunning == 0 || now < _instantWithdrawDeadline)
    let _strategy ← getStorageAddr strategy
    let _instantWithdraws ← _pendingInstant
    tryCall (selfCall getFundsFromBorrower(_instantWithdraws)) then
      (do
        _collectInstantWithdrawFunds _instantWithdraws
        setStorage allowInstantWithdraw 1)
    catch
      (do
        _handleBorrowerDefault _instantWithdraws)

  -- ---------------------------------------------------------------------------
  -- User methods (L656-979)
  -- ---------------------------------------------------------------------------

  -- L664-727: `depositDuringEpoch(uint256 _amount, address _tranche) external virtual returns (uint256 _minted)`
  function reentrancy_trusted allow_post_interaction_writes virtual depositDuringEpoch (_amount : Uint256, _tranche : IdleCDOTranche) : Uint256 := do
    -- L666-677
    let _AATranche ← getStorageAddr AATranche
    let _isDepositDuringEpochDisabled ← getStorage isDepositDuringEpochDisabled
    let _skipDefaultCheck ← getStorage skipDefaultCheck
    if _tranche != _AATranche || _isDepositDuringEpochDisabled != 0 || _skipDefaultCheck != 0 then
      revert NotAllowed()
    else
      pure ()
    let _strategy0 ← getStorageAddr strategy
    let singleFixed ← _isSingleTrancheFixedRate _strategy0
    let _isEpochRunning ← getStorage isEpochRunning
    let now ← blockTimestamp
    let _epochEndDate ← getStorage epochEndDate
    _checkNotAllowed (singleFixed == false || _isEpochRunning == 0 || now >= _epochEndDate)
    let sender ← msgSender
    let allowed ← isWalletAllowed sender
    if allowed then
      pure ()
    else
      revert NotAllowed()
    -- L679-681
    if _amount == 0 then
      return 0
    else
      pure ()
    -- L683-685
    let _trancheTotSupply ← _trancheSupply _tranche
    _checkNotAllowed (_trancheTotSupply == 0)
    -- L687-690
    _skimDonatedAssets()
    _guarded _amount
    let _accountingOk3 ← _updateAccounting()
    -- L693
    let self ← contractAddress
    _transferUnderlyingsFrom sender self _amount
    -- L699-705
    let buffer ← getStorage bufferPeriod
    -- L700 re-reads `epochEndDate` from storage (no cached local in the source)
    let _epochEndDate2 ← getStorage epochEndDate
    let remaining ← subPanic _epochEndDate2 now
    let baseInterest ← _calcInterest _amount
    let remainingWithBuffer ← addPanic remaining buffer
    let scaled ← mulPanic baseInterest remainingWithBuffer
    let _epochDuration ← getStorage epochDuration
    let fullPeriod ← addPanic _epochDuration buffer
    let interest ← divPanic scaled fullPeriod
    -- L707-719
    let expectedInt0 ← getStorage expectedEpochInterest
    let pendingFees ← getStorage pendingWithdrawFees
    let mut expectedInt := 0
    if expectedInt0 > pendingFees then
      let netExpected ← subPanic expectedInt0 pendingFees
      expectedInt := netExpected
    else
      expectedInt := 0
    let expectedFinal ← _projectedTrancheNAV expectedInt 0
    let totalExpectedInt ← addPanic expectedInt interest
    let postProjected ← _projectedTrancheNAV totalExpectedInt _amount
    let deltaProjected ← subPanic postProjected expectedFinal
    let numerator ← mulPanic deltaProjected _trancheTotSupply
    let _minted ← divPanic numerator expectedFinal
    _mintShares _tranche sender _minted _amount
    -- L722-726
    let expectedNow ← getStorage expectedEpochInterest
    let expectedNext ← addPanic expectedNow interest
    setStorage expectedEpochInterest expectedNext
    let _strategy ← getStorageAddr strategy
    _strategyMintStrategyTokens _strategy _amount
    let b ← _borrower
    _transferUnderlyings b _amount
    return _minted

  -- L739-791: `requestWithdraw(uint256 _amount, address _tranche) external returns (uint256 _underlyings)`
  function reentrancy_trusted allow_post_interaction_writes requestWithdraw (_amount0 : Uint256, _tranche : IdleCDOTranche) : Uint256 := do
    _checkTranche _tranche
    -- L741-744
    let _AATranche ← getStorageAddr AATranche
    let _allowAAWithdrawRequest ← getStorage allowAAWithdrawRequest
    let _allowBBWithdrawRequest ← getStorage allowBBWithdrawRequest
    if _tranche == _AATranche then
      _checkNotAllowed (_allowAAWithdrawRequest == 0)
    else
      _checkNotAllowed (_allowBBWithdrawRequest == 0)
    let sender ← msgSender
    let allowed ← isWalletAllowed sender
    if allowed then
      pure ()
    else
      revert NotAllowed()
    -- L747-750
    _skimDonatedAssets()
    let _accountingOk4 ← _updateAccounting()
    -- L752-756
    let creditVault ← getStorageAddr strategy
    let mut _amount := _amount0
    if _amount == 0 then
      let bal ← _userTrancheBal sender _tranche
      _amount := bal
    else
      pure ()
    let _underlyings0 ← _trancheToUnderlyings _amount _tranche
    let mut _underlyings := _underlyings0
    -- L761-770
    let instantEnabled ← _isInstantWithdrawEnabled
    if instantEnabled then
      let currentApr ← _getUnscaledApr creditVault
      let _lastEpochApr ← getStorage lastEpochApr
      let _instantWithdrawAprDelta ← getStorage instantWithdrawAprDelta
      let threshold ← addPanic currentApr _instantWithdrawAprDelta
      if _lastEpochApr > threshold then
        _strategyRequestInstantWithdraw creditVault _underlyings sender
        _withdrawOps _amount _underlyings _tranche
        return _underlyings
      else
        pure ()
    else
      pure ()
    -- L772-778
    let principal := _underlyings
    let (interest, diff) ← _calcInterestWithdrawRequest _underlyings _tranche
    let totalFees ← _totalWithdrawFees principal interest
    let gross ← addPanic principal interest
    let net ← subPanic gross totalFees
    _underlyings := net
    let _pendingWithdrawFees ← getStorage pendingWithdrawFees
    let feesNext ← addPanic _pendingWithdrawFees totalFees
    setStorage pendingWithdrawFees feesNext
    -- L784: `interestForOverUnderPerformance += diff` is checked `int256`
    -- addition (G28): the stored word is read as `int256`, so the add panics
    -- exactly when the mathematical sum leaves `[-2^255, 2^255 - 1]`.
    let adjustment ← getStorage interestForOverUnderPerformance
    let adjustmentNext ← addPanic (toInt256 adjustment) diff
    setStorage interestForOverUnderPerformance (toUint256 adjustmentNext)
    -- L788-790
    _strategyRequestWithdraw creditVault _underlyings sender principal
    _withdrawOps _amount principal _tranche
    return _underlyings

  -- L911-918: `maxWithdrawable(address _user, address _tranche) external view returns (uint256 currentUnderlyings)`
  function allow_post_interaction_writes maxWithdrawable (_user : Address, _tranche : IdleCDOTranche) : Uint256 := do
    let bal ← _userTrancheBal _user _tranche
    let currentUnderlyings0 ← _trancheToUnderlyings bal _tranche
    let now ← blockTimestamp
    let _latestHarvestBlock ← getStorage latestHarvestBlock
    let elapsed ← subPanic now _latestHarvestBlock
    let mgmt ← _calculateManagementFee currentUnderlyings0 elapsed
    let currentUnderlyings1 ← subPanic currentUnderlyings0 mgmt
    let (interest, _diff) ← _calcInterestWithdrawRequest currentUnderlyings1 _tranche
    let fees ← _totalWithdrawFees currentUnderlyings1 interest
    let gross ← addPanic currentUnderlyings1 interest
    let currentUnderlyings ← subPanic gross fees
    return currentUnderlyings

  -- L955-984: `writeOffDeposit(uint256 _amount, address _tranche) external`
  function reentrancy_trusted allow_post_interaction_writes writeOffDeposit (_amount : Uint256, _tranche : IdleCDOTranche) : Unit := do
    let b ← _borrower
    let sender ← msgSender
    let _isEpochRunning ← getStorage isEpochRunning
    _checkNotAllowed (b != sender || _isEpochRunning == 0)
    _checkTranche _tranche
    _skimDonatedAssets()
    let _accountingOk5 ← _updateAccounting()
    -- L964-971
    let _underlyings ← _trancheToUnderlyings _amount _tranche
    let expectedInterest ← getStorage expectedEpochInterest
    let feeFloor ← getStorage pendingWithdrawFees
    let mut interest := 0
    if _underlyings == 0 || expectedInterest <= feeFloor then
      interest := 0
    else
      let activeExpected ← subPanic expectedInterest feeFloor
      let prod ← mulPanic _underlyings activeExpected
      let _lastNAVAA ← getStorage lastNAVAA
      let _lastNAVBB ← getStorage lastNAVBB
      let savedSum ← addPanic _lastNAVAA _lastNAVBB
      let _unclaimedFees ← getStorage unclaimedFees
      let withUnclaimed ← addPanic savedSum _unclaimedFees
      let _openingUnclaimedFees ← getStorage openingUnclaimedFees
      let base ← subPanic withUnclaimed _openingUnclaimedFees
      let i ← divPanic prod base
      interest := i
    -- L974-976
    _withdrawOps _amount _underlyings _tranche
    let _strategy ← getStorageAddr strategy
    _strategyBurnStrategyTokens _strategy _underlyings
    -- L979-983
    if expectedInterest <= feeFloor then
      setStorage expectedEpochInterest feeFloor
    else
      let remExpected ← subPanic expectedInterest feeFloor
      if interest >= remExpected then
        setStorage expectedEpochInterest feeFloor
      else
        let expectedNext ← subPanic expectedInterest interest
        setStorage expectedEpochInterest expectedNext

  -- L967-971: `claimWithdrawRequest() external`
  function reentrancy_trusted claimWithdrawRequest () : Unit := do
    let _strategy ← getStorageAddr strategy
    let sender ← msgSender
    let _discarded ← _strategyClaimWithdrawRequest _strategy sender

  -- L975-979: `claimInstantWithdrawRequest() external`
  function allow_post_interaction_writes reentrancy_trusted claimInstantWithdrawRequest () : Unit := do
    let _allowInstantWithdraw ← getStorage allowInstantWithdraw
    _checkNotAllowed (_allowInstantWithdraw == 0)
    let _strategy ← getStorageAddr strategy
    let sender ← msgSender
    _strategyClaimInstantWithdrawRequest _strategy sender

abbrev IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0
    (ctx : Contracts.ExecutableCallContext) (_s : Address) (_interest : Uint256) :
    Verity.Contract (Uint256 × Uint256) :=
  IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx _s _interest false

abbrev IdleCDOEpochVariant._pendingWithdrawals : Verity.Contract Uint256 := do
  let _strategy ← getStorageAddr IdleCDOEpochVariant.strategy
  let p ← IdleCDOEpochVariant._strategyPendingWithdraws _strategy
  return p

abbrev IdleCDOEpochVariant._mintStrategyTokens
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Verity.Contract Unit := do
  let _strategy ← getStorageAddr IdleCDOEpochVariant.strategy
  IdleCDOEpochVariant._strategyMintStrategyTokens ctx _strategy amount

abbrev IdleCDOEpochVariant._burnStrategyTokens
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Verity.Contract Unit := do
  let _strategy ← getStorageAddr IdleCDOEpochVariant.strategy
  IdleCDOEpochVariant._strategyBurnStrategyTokens ctx _strategy amount

end ParetoCreditVault.Audit.Verity.Source.Cdo
