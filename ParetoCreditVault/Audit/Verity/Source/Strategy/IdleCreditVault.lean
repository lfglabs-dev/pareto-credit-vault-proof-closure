import ParetoCreditVault.Audit.Verity.Source.Strategy.Initializable
import ParetoCreditVault.Audit.Verity.Source.Strategy.OwnableUpgradeable
import ParetoCreditVault.Audit.Verity.Source.Strategy.ERC20Upgradeable
import ParetoCreditVault.Audit.Verity.Source.Strategy.ReentrancyGuardUpgradeable
import ParetoCreditVault.Audit.Verity.Source.Tokens.ERC20

/-!
Source: `contracts/strategies/idle/IdleCreditVault.sol` (idle-tranches 440fe50), lines 29-1023.
Solidity: `contract IdleCreditVault is Initializable, OwnableUpgradeable, ERC20Upgradeable,
ReentrancyGuardUpgradeable, IIdleCDOStrategy`. Storage: slots 201..231 (solc
0.8.10 layout). Slot 225 packs `defaultRecoveryFinalized` (offset 0) and
`defaultInstantWithdrawsFinalized` (offset 1, logical slot 1225001).

Conventions are those of `IdleCDOCreditVault.lean`. Additional deviations
(VERITY-GAP, recorded in `audit/source-map.yaml`):
* `mapping(address => mapping(uint256 => uint256))` is declared as the
  nested mapping `Address → Uint256 → Uint256` and accessed with
  `getMappingN` / `setMappingN` and the key list `[user, epoch]`. Since the
  Verity pin `6171e73a` (PR #2459, G2 residual) executable reads and writes
  use the symbolic channel `StorageKey.mapChain p [user, epoch] 0`, whose
  Solidity interpretation is the slot `keccak256(epoch ‖ keccak256(user ‖ p))`
  (`Compiler.Proofs.mappingChainSlotLocation`); distinct keys, struct members
  and scalar slots are separated by constructor injectivity (no keccak
  axiom). From `bfe9fb34` (PR #2432) to that pin they were stored in `.slot`
  at the keccak slot. Before that pin the two
  fields were spelled `MappingStruct2(Address, Uint256, [amount @word 0])`
  because `getMappingN` needed homogeneous keys, and the executable plane
  modelled the struct accessors as `0` / no-op stubs; the physical slot is
  the same in both spellings.
* `struct Apr0UserData` is a `MappingStruct` with the four words in source
  order (`mapChain 219 [user] w`, w = 0..3); `delete apr0Users[u]` zeroes the
  four members.
* The CDO is read through `IIdleCDOEpochVariant` interface wrappers bound as
  `deferred` (Verity PR #2441, pin 3e08b8dc, G15): the CDO is declared after the
  strategy (it imports and binds the strategy, and its `getContractValue`
  reads the strategy's ERC-20 balance), so a named binding would be cyclic.
  Deferred typed calls are answered by the threaded `ExecutableCallContext`;
  the faithful responder (`Source/Links.lean`) runs the CDO's generated
  getters/`getContractValue` in a view hop at the CDO address. Every function
  that reaches a `_cdo*` wrapper takes the context binder; zero-argument calls
  to such helpers are spelled `f()` (VERITY-GAP G20).
* `IERC20Detailed` (underlying token: `balanceOf`/`transfer`/`transferFrom`)
  is bound to the ERC-20 model `Tokens.ERC20` (declared before the strategy):
  every call hops into the ERC-20 body at the underlying address, so
  transfers move that token's own (namespaced, G24) balances and an
  insufficient balance/allowance reverts inside the callee and bubbles. The
  only other target is the owner rescue `transferToken` on an arbitrary
  token, which A4 excludes from the analysed episode.
* `_transfer` overrides the ERC-20 hook and inlines `super._transfer` (no
  `super`); `decimals()` needs a `uint8` narrowing cast that the DSL lacks and
  is not translated; `_concat` (strings, G29) and the array-returning
  `getRewardTokens`/`redeemRewards` stubs are not translated.
* `initialize` now transcribes the numeric/address projection and fresh proxy
  initializer bookkeeping. Its borrowerName argument is retained; the existing
  ERC20 metadata slots are still omitted (G29). It does not set idleCDO:
  deployment must also run the owner-only setWhitelistedCDO entry.
* `transferToken` (owner rescue) is translated; assumption A4 excludes it from
  the analysed episode.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Strategy

open _root_.Verity hiding pure bind
open _root_.Verity.EVM.Uint256
open _root_.Verity.Stdlib.Math
open Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber

verity_contract IdleCreditVault is Initializable, OwnableUpgradeable, ERC20Upgradeable, ReentrancyGuardUpgradeable where
  storage
    token : Address := slot 201
    tokenDecimals : Uint256 := slot 202
    oneToken : Uint256 := slot 203
    underlyingToken : Address := slot 204
    idleCDO : Address := slot 205
    lastApr : Uint256 := slot 206
    borrower : Address := slot 207
    manager : Address := slot 208
    withdrawsRequests : Address → Uint256 := slot 209
    instantWithdrawsRequests : Address → Uint256 := slot 210
    pendingWithdraws : Uint256 := slot 211
    pendingInstantWithdraws : Uint256 := slot 212
    totEpochDeposits : Uint256 := slot 213
    canTransfer : Uint256 := slot 214
    lastWithdrawRequest : Address → Uint256 := slot 215
    epochNumber : Uint256 := slot 216
    unscaledApr : Uint256 := slot 217
    apr0TotalPrincipal : Uint256 := slot 218
    apr0Users : MappingStruct(Address, [principal @word 0, principalEpoch @word 1, settledPrincipal @word 2, settledInterest @word 3]) := slot 219
    apr0RateByEpoch : Uint256 → Uint256 := slot 220
    maxApr : Uint256 := slot 221
    defaultRecoveryReserve : Uint256 := slot 222
    defaultRecoveryPrice : Uint256 := slot 223
    defaultRecoveryEpoch : Uint256 := slot 224
    defaultRecoveryFinalized : Uint256 := slot 225
    defaultInstantWithdrawsFinalized : Uint256 := slot 1225001
    withdrawsRequestsByEpoch : Address → Uint256 → Uint256 := slot 226
    postDefaultRequests : Address → Uint256 := slot 227
    instantWithdrawsRequestsByEpoch : Address → Uint256 → Uint256 := slot 228
    instantWithdrawClaimsByEpoch : Uint256 → Uint256 := slot 229
    lossRecoveryPriceByEpoch : Uint256 → Uint256 := slot 230
    defaultRecoveryInitialized : Uint256 := slot 231

  errors
    error NotAllowed()

  constants
    INITIAL_VERSION : Uint256 := 1
    -- typed zero word for struct-member writes (bare `0` is a Nat in the executable plane)
    ZERO : Uint256 := 0
    YEAR : Uint256 := 31536000
    FULL_ALLOC : Uint256 := 100000
    DEFAULT_MAX_APR : Uint256 := 20000000000000000000
    RECOVERY_FULL : Uint256 := 1000000000000000000

  interfaces
    -- G29: underlying metadata is external; String-returning symbol/name
    -- cannot cross the pinned executable boundary. Decimal values can.
    interface IDeploymentDecimals where
      function decimals() view returns (Uint256)
    end
    interface IIdleCDOEpochVariant where
      function isEpochRunning() view returns (Bool)
      function epochEndDate() view returns (Uint256)
      function expectedEpochInterest() view returns (Uint256)
      function pendingWithdrawFees() view returns (Uint256)
      function fee() view returns (Uint256)
      function isInterestMinted() view returns (Bool)
      function getContractValue() view returns (Uint256)
      function lastNAVAA() view returns (Uint256)
      function lastNAVBB() view returns (Uint256)
      function trancheAPRSplitRatio() view returns (Uint256)
      function defaulted() view returns (Bool)
      function unclaimedFees() view returns (Uint256)
      function openingUnclaimedFees() view returns (Uint256)
    end
    interface IERC20Detailed where
      function balanceOf(Address) view returns (Uint256)
      function transfer(Address, Uint256) returns (Bool)
      function transferFrom(Address, Address, Uint256) returns (Bool)
    end

  -- See the header: the CDO binding is `deferred` (cyclic pair, G15); the
  -- underlying token is the ERC-20 model (A2, standard ERC-20).
  linked_contracts
    deploymentDecimals : IDeploymentDecimals := deferred
    idleCDODeferred : IIdleCDOEpochVariant := deferred
    underlyingERC20 : IERC20Detailed := ParetoCreditVault.Audit.Verity.Source.Tokens.ERC20

  -- ---------------------------------------------------------------------------
  -- VERITY-GAP wrappers: interface calls on storage-held addresses.
  -- ---------------------------------------------------------------------------
  function internal _cdoIsEpochRunning (_c : IIdleCDOEpochVariant) : Bool := do
    let v ← _c.isEpochRunning
    return v

  function internal _cdoEpochEndDate (_c : IIdleCDOEpochVariant) : Uint256 := do
    let v ← _c.epochEndDate
    return v

  function internal _cdoExpectedEpochInterest (_c : IIdleCDOEpochVariant) : Uint256 := do
    let v ← _c.expectedEpochInterest
    return v

  function internal _cdoPendingWithdrawFees (_c : IIdleCDOEpochVariant) : Uint256 := do
    let v ← _c.pendingWithdrawFees
    return v

  function internal _cdoFee (_c : IIdleCDOEpochVariant) : Uint256 := do
    let v ← _c.fee
    return v

  function internal _cdoIsInterestMinted (_c : IIdleCDOEpochVariant) : Bool := do
    let v ← _c.isInterestMinted
    return v

  function internal _cdoGetContractValue (_c : IIdleCDOEpochVariant) : Uint256 := do
    let v ← _c.getContractValue
    return v

  function internal _cdoLastNAVAA (_c : IIdleCDOEpochVariant) : Uint256 := do
    let v ← _c.lastNAVAA
    return v

  function internal _cdoLastNAVBB (_c : IIdleCDOEpochVariant) : Uint256 := do
    let v ← _c.lastNAVBB
    return v

  function internal _cdoTrancheAPRSplitRatio (_c : IIdleCDOEpochVariant) : Uint256 := do
    let v ← _c.trancheAPRSplitRatio
    return v

  function internal _cdoDefaulted (_c : IIdleCDOEpochVariant) : Bool := do
    let v ← _c.defaulted
    return v

  function internal _cdoUnclaimedFees (_c : IIdleCDOEpochVariant) : Uint256 := do
    let v ← _c.unclaimedFees
    return v

  function internal _cdoOpeningUnclaimedFees (_c : IIdleCDOEpochVariant) : Uint256 := do
    let v ← _c.openingUnclaimedFees
    return v

  function internal _erc20BalanceOf (_t : IERC20Detailed, _account : Address) : Uint256 := do
    let v ← _t.balanceOf _account
    return v

  -- SafeERC20Upgradeable.safeTransfer / safeTransferFrom (A2)
  function internal reentrancy_trusted _safeTransfer (_t : IERC20Detailed, _to : Address, _amount : Uint256) : Unit := do
    let ok ← _t.transfer _to _amount
    require ok "SafeERC20: ERC20 operation did not succeed"

  function internal reentrancy_trusted _safeTransferFrom (_t : IERC20Detailed, _from : Address, _to : Address, _amount : Uint256) : Unit := do
    let ok ← _t.transferFrom _from _to _amount
    require ok "SafeERC20: ERC20 operation did not succeed"

  -- ---------------------------------------------------------------------------
  -- Helpers
  -- ---------------------------------------------------------------------------

  -- L968-972: `_onlyIdleCDO() internal view`
  function internal _onlyIdleCDO () : Unit := do
    let sender ← msgSender
    let _idleCDO ← getStorageAddr idleCDO
    if sender != _idleCDO then
      revert NotAllowed()
    else
      pure ()

  -- L939-942: `_transfer(address sender, address recipient, uint256 amount) internal virtual override`
  -- (`super._transfer` inlined: ERC20Upgradeable L226-238)
  function allow_post_interaction_writes internal override _transfer (sender_ : Address, recipient : Address, amount : Uint256) : Unit := do
    let caller ← msgSender
    let _idleCDO ← getStorageAddr idleCDO
    if caller != _idleCDO then
      revert NotAllowed()
    else
      pure ()
    require (sender_ != zeroAddress) "ERC20: transfer from the zero address"
    require (recipient != zeroAddress) "ERC20: transfer to the zero address"
    _beforeTokenTransfer sender_ recipient amount
    let fromBalance ← getMapping _balances sender_
    require (fromBalance >= amount) "ERC20: transfer amount exceeds balance"
    setMapping _balances sender_ (sub fromBalance amount)
    let toBalance ← getMapping _balances recipient
    setMapping _balances recipient (add toBalance amount)
    emit "Transfer" [sender_, recipient, amount]
    _afterTokenTransfer sender_ recipient amount

  -- L168-170: `strategyToken() external view`
  function strategyToken () : Address := do
    let self ← contractAddress
    return self

  -- L174-176: `price() public view virtual`
  function view virtual price () : Uint256 := do
    let v ← getStorage oneToken
    return v

  -- L179-181: `getApr() external view`
  function view getApr () : Uint256 := do
    let v ← getStorage lastApr
    return v

  -- L185-187: `setManager(address _manager) external onlyOwner`
  function allow_post_interaction_writes setManager (_manager : Address) with onlyOwner : Unit := do
    setStorageAddr manager _manager

  -- L191-194: `setBorrower(address _borrower) external onlyOwner`
  function allow_post_interaction_writes setBorrower (_borrower : Address) with onlyOwner : Unit := do
    require (_borrower != zeroAddress) "IS_0"
    setStorageAddr borrower _borrower

  -- L198-200: `setMaxApr(uint256 _maxApr) external onlyOwner`
  function allow_post_interaction_writes setMaxApr (_maxApr : Uint256) with onlyOwner : Unit := do
    setStorage maxApr _maxApr

  -- L224-236: `_setApr(uint256 _apr) internal`
  function allow_post_interaction_writes internal _setApr (_apr : Uint256) : Unit := do
    let _cdo ← getStorageAddr idleCDO
    if _cdo != zeroAddress then
      let sender ← msgSender
      let _manager ← getStorageAddr manager
      if sender != _cdo && sender != _manager then
        revert NotAllowed()
      else
        pure ()
      if sender != _cdo then
        let running ← _cdoIsEpochRunning _cdo
        if running then
          revert NotAllowed()
        else
          pure ()
      else
        pure ()
    else
      pure ()
    -- APR-zero receipts must settle their share of realized interest before switching to a fixed rate.
    let _unscaledApr ← getStorage unscaledApr
    let _apr0TotalPrincipal ← getStorage apr0TotalPrincipal
    if _unscaledApr != 0 && _apr0TotalPrincipal != 0 then
      revert NotAllowed()
    else
      pure ()
    let _maxApr ← getStorage maxApr
    if _maxApr != 0 && _apr > _maxApr then
      revert NotAllowed()
    else
      pure ()
    setStorage lastApr _apr

  -- L206-210: `setAprs(uint256 _unscaledApr, uint256 _apr) external`
  function allow_post_interaction_writes setAprs (_unscaledApr : Uint256, _apr : Uint256) : Unit := do
    setStorage unscaledApr _unscaledApr
    _setApr _apr

  -- L217-220: `setAprsWithBuffer(uint256 _unscaledApr, uint256 _duration, uint256 _buffer) external`
  function allow_post_interaction_writes setAprsWithBuffer (_unscaledApr : Uint256, _duration : Uint256, _buffer : Uint256) : Unit := do
    setStorage unscaledApr _unscaledApr
    if _duration == 0 then
      _setApr _unscaledApr
    else
      let period ← addPanic _duration _buffer
      let prod ← mulPanic _unscaledApr period
      let scaled ← divPanic prod _duration
      _setApr scaled

  -- L886-892: `_hasWithdrawRequest(address _user) internal view`
  function internal _hasWithdrawRequest (_user : Address) : Bool := do
    let normal ← getMapping withdrawsRequests _user
    let principal ← structMember "apr0Users" _user "principal"
    let settledPrincipal ← structMember "apr0Users" _user "settledPrincipal"
    let settledInterest ← structMember "apr0Users" _user "settledInterest"
    -- `!= ZERO`: a struct-member read is polymorphic in its word type and a bare `0`
    -- would default it to `Nat` (no `StorageWord ℕ` instance).
    return (normal != 0 || principal != ZERO || settledPrincipal != ZERO || settledInterest != ZERO)

  -- L924-935: `_ensureDefaultRecoveryInitialized() internal`
  function allow_post_interaction_writes internal _ensureDefaultRecoveryInitialized () : Unit := do
    let initialized ← getStorage defaultRecoveryInitialized
    if initialized != 0 then
      pure ()
    else
      let _pendingInstantWithdraws ← getStorage pendingInstantWithdraws
      if _pendingInstantWithdraws != 0 then
        revert NotAllowed()
      else
        pure ()
      let _pendingWithdraws ← getStorage pendingWithdraws
      if _pendingWithdraws != 0 then
        let cdo ← getStorageAddr idleCDO
        let endDate ← _cdoEpochEndDate cdo
        -- short-circuit order preserved: `cdo.defaulted()` is only read when
        -- `cdo.epochEndDate()` is zero
        if endDate != 0 then
          revert NotAllowed()
        else
          let isDefaulted ← _cdoDefaulted cdo
          if isDefaulted then
            revert NotAllowed()
          else
            pure ()
        setStorage pendingWithdraws 0
        setStorage apr0TotalPrincipal 0
      else
        pure ()
      setStorage defaultRecoveryInitialized 1
      setStorage canTransfer 0

  -- L545-565: `_settleApr0(address _user) internal`
  function internal _settleApr0 (_user : Address) : Unit := do
    let _principal ← structMember "apr0Users" _user "principal"
    if _principal == 0 then
      pure ()
    else
      let _reqEpoch ← structMember "apr0Users" _user "principalEpoch"
      let _epochNumber ← getStorage epochNumber
      if _reqEpoch >= _epochNumber then
        pure ()
      else
        let settledPrincipal ← structMember "apr0Users" _user "settledPrincipal"
        let newSettledPrincipal ← addPanic settledPrincipal _principal
        setStructMember "apr0Users" _user "settledPrincipal" newSettledPrincipal
        let _rate ← getMappingUint apr0RateByEpoch _reqEpoch
        if _rate != 0 then
          let prod ← mulPanic _principal _rate
          let interest ← divPanic prod 1000000000000000000
          let settledInterest ← structMember "apr0Users" _user "settledInterest"
          let newSettledInterest ← addPanic settledInterest interest
          setStructMember "apr0Users" _user "settledInterest" newSettledInterest
        else
          pure ()
        setStructMember "apr0Users" _user "principal" ZERO
        setStructMember "apr0Users" _user "principalEpoch" ZERO

  -- L567-577: `_requestWithdrawApr0(uint256 _amount, address _user) internal`
  function allow_post_interaction_writes internal _requestWithdrawApr0 (_amount : Uint256, _user : Address) : Unit := do
    _settleApr0 _user
    let principal ← structMember "apr0Users" _user "principal"
    if principal == 0 then
      let _epochNumber ← getStorage epochNumber
      setStructMember "apr0Users" _user "principalEpoch" _epochNumber
    else
      pure ()
    let newPrincipal ← addPanic principal _amount
    setStructMember "apr0Users" _user "principal" newPrincipal
    let total ← getStorage apr0TotalPrincipal
    let newTotal ← addPanic total _amount
    setStorage apr0TotalPrincipal newTotal

  -- L897-907: `_transferFundedClaim(address _user, uint256 _amount) internal`
  function allow_post_interaction_writes internal reentrancy_trusted _transferFundedClaim (_user : Address, _amount : Uint256) : Unit := do
    if _amount == 0 then
      pure ()
    else
      let reserve ← getStorage defaultRecoveryReserve
      let _underlyingToken ← getStorageAddr underlyingToken
      if reserve != 0 then
        let self ← contractAddress
        let balance ← _erc20BalanceOf _underlyingToken self
        if balance < reserve then
          revert NotAllowed()
        else
          let free ← subPanic balance reserve
          if free < _amount then
            revert NotAllowed()
          else
            pure ()
      else
        pure ()
      _safeTransfer _underlyingToken _user _amount

  -- L912-917: `_transferDefaultRecovery(address _user, uint256 _amount) internal`
  function internal reentrancy_trusted _transferDefaultRecovery (_user : Address, _amount : Uint256) : Unit := do
    if _amount == 0 then
      pure ()
    else
      let reserve ← getStorage defaultRecoveryReserve
      let newReserve ← subPanic reserve _amount
      setStorage defaultRecoveryReserve newReserve
      let _underlyingToken ← getStorageAddr underlyingToken
      _safeTransfer _underlyingToken _user _amount

  -- L862-881: `_withdrawClaimAmountsForEpoch(address _user, uint256 _claimEpoch) internal view returns (uint256 claimBasis, uint256 burnAmount)`
  function internal _withdrawClaimAmountsForEpoch (_user : Address, _claimEpoch : Uint256) : Tuple [Uint256, Uint256] := do
    let normalAmount ← getMappingN withdrawsRequestsByEpoch [_user, _claimEpoch]
    let mut apr0PrincipalAmount := 0
    let mut apr0InterestAmount := 0
    let principal ← structMember "apr0Users" _user "principal"
    let principalEpoch ← structMember "apr0Users" _user "principalEpoch"
    if principal != 0 && principalEpoch == _claimEpoch then
      apr0PrincipalAmount := principal
      let rate ← getMappingUint apr0RateByEpoch principalEpoch
      if rate != 0 then
        let prod ← mulPanic principal rate
        let interest ← divPanic prod RECOVERY_FULL
        let i ← addPanic apr0InterestAmount interest
        apr0InterestAmount := i
      else
        pure ()
    else
      pure ()
    let partialSum ← addPanic normalAmount apr0PrincipalAmount
    let claimBasis ← addPanic partialSum apr0InterestAmount
    let burnAmount ← addPanic normalAmount apr0PrincipalAmount
    return (claimBasis, burnAmount)

  -- L811-837: `_clearWithdrawClaimForEpoch(address _user, uint256 _claimEpoch, bool _isClearingApr0) internal returns (uint256 claimBasis, uint256 burnAmount)`
  function allow_post_interaction_writes internal _clearWithdrawClaimForEpoch (_user : Address, _claimEpoch : Uint256, _isClearingApr0 : Bool) : Tuple [Uint256, Uint256] := do
    let (claimBasis, burnAmount) ← _withdrawClaimAmountsForEpoch _user _claimEpoch
    if claimBasis == 0 then
      return (claimBasis, burnAmount)
    else
      pure ()
    let normalAmount ← getMappingN withdrawsRequestsByEpoch [_user, _claimEpoch]
    if normalAmount != 0 then
      setMappingN withdrawsRequestsByEpoch [_user, _claimEpoch] ZERO
      let aggregate ← getMapping withdrawsRequests _user
      let remaining ← subPanic aggregate normalAmount
      setMapping withdrawsRequests _user remaining
    else
      pure ()
    let principal ← structMember "apr0Users" _user "principal"
    let principalEpoch ← structMember "apr0Users" _user "principalEpoch"
    if principal != 0 && principalEpoch == _claimEpoch then
      if _isClearingApr0 then
        let totalApr0Principal ← getStorage apr0TotalPrincipal
        if principal >= totalApr0Principal then
          setStorage apr0TotalPrincipal 0
        else
          let rest ← subPanic totalApr0Principal principal
          setStorage apr0TotalPrincipal rest
      else
        pure ()
      setStructMember "apr0Users" _user "principal" ZERO
      setStructMember "apr0Users" _user "principalEpoch" ZERO
    else
      pure ()
    let lastReq ← getMapping lastWithdrawRequest _user
    if lastReq == _claimEpoch then
      setMapping lastWithdrawRequest _user 0
    else
      pure ()
    return (claimBasis, burnAmount)

  -- L760-767: `_claimPostDefaultWithdrawRequest(address _user) internal returns (uint256 amount)`
  function internal reentrancy_trusted allow_post_interaction_writes _claimPostDefaultWithdrawRequest (_user : Address) : Uint256 := do
    let amount ← getMapping postDefaultRequests _user
    if amount == 0 then
      return amount
    else
      pure ()
    setMapping postDefaultRequests _user 0
    _burn _user amount
    _transferDefaultRecovery _user amount
    return amount

  -- L772-784: `_claimDefaultedWithdrawRequest(address _user) internal returns (uint256 amount)`
  function internal reentrancy_trusted allow_post_interaction_writes _claimDefaultedWithdrawRequest (_user : Address) : Uint256 := do
    let defaultEpoch ← getStorage defaultRecoveryEpoch
    let (claimBasis, burnAmount) ← _clearWithdrawClaimForEpoch _user defaultEpoch true
    if claimBasis == 0 then
      return 0
    else
      pure ()
    let _pendingWithdraws ← getStorage pendingWithdraws
    let remaining ← subPanic _pendingWithdraws claimBasis
    setStorage pendingWithdraws remaining
    _burn _user burnAmount
    let price ← getStorage defaultRecoveryPrice
    let prod ← mulPanic claimBasis price
    let amount ← divPanic prod RECOVERY_FULL
    _transferDefaultRecovery _user amount
    return amount

  -- L789-801: `_claimLossAdjustedWithdrawRequest(address _user) internal returns (uint256 amount)`
  function internal reentrancy_trusted allow_post_interaction_writes _claimLossAdjustedWithdrawRequest (_user : Address) : Uint256 := do
    let lossEpoch ← getMapping lastWithdrawRequest _user
    let lossRecoveryPrice ← getMappingUint lossRecoveryPriceByEpoch lossEpoch
    if lossRecoveryPrice == 0 then
      return 0
    else
      pure ()
    let (claimBasis, burnAmount) ← _clearWithdrawClaimForEpoch _user lossEpoch false
    if claimBasis == 0 then
      return 0
    else
      pure ()
    _burn _user burnAmount
    let prod ← mulPanic claimBasis lossRecoveryPrice
    let amount ← divPanic prod RECOVERY_FULL
    _transferFundedClaim _user amount
    return amount

  -- L319-350: `_claimFundedWithdrawRequest(address _user) internal returns (uint256 amount)`
  function internal reentrancy_trusted allow_post_interaction_writes _claimFundedWithdrawRequest (_user : Address) : Uint256 := do
    let cdo ← getStorageAddr idleCDO
    let endDate ← _cdoEpochEndDate cdo
    let _epochNumber ← getStorage epochNumber
    let lastReq ← getMapping lastWithdrawRequest _user
    if endDate != 0 && _epochNumber <= lastReq then
      revert NotAllowed()
    else
      pure ()
    _settleApr0 _user
    let normalAmount ← getMapping withdrawsRequests _user
    let settledPrincipal ← structMember "apr0Users" _user "settledPrincipal"
    let openPrincipal ← structMember "apr0Users" _user "principal"
    let apr0PrincipalAmount ← addPanic settledPrincipal openPrincipal
    let apr0InterestAmount ← structMember "apr0Users" _user "settledInterest"
    let partialSum ← addPanic normalAmount apr0PrincipalAmount
    let amount ← addPanic partialSum apr0InterestAmount
    let burnAmount ← addPanic normalAmount apr0PrincipalAmount
    _burn _user burnAmount
    setMapping withdrawsRequests _user 0
    setMapping lastWithdrawRequest _user 0
    if apr0PrincipalAmount != 0 || apr0InterestAmount != 0 then
      setStructMember "apr0Users" _user "principal" ZERO
      setStructMember "apr0Users" _user "principalEpoch" ZERO
      setStructMember "apr0Users" _user "settledPrincipal" ZERO
      setStructMember "apr0Users" _user "settledInterest" ZERO
    else
      pure ()
    _transferFundedClaim _user amount
    return amount

  -- L842-856: `_claimDefaultedInstantWithdrawRequest(address _user) internal returns (uint256 claimBasis)`
  function internal reentrancy_trusted allow_post_interaction_writes _claimDefaultedInstantWithdrawRequest (_user : Address) : Uint256 := do
    let defaultEpoch ← getStorage defaultRecoveryEpoch
    let claimBasis ← getMappingN instantWithdrawsRequestsByEpoch [_user, defaultEpoch]
    if claimBasis == 0 then
      return claimBasis
    else
      pure ()
    setMappingN instantWithdrawsRequestsByEpoch [_user, defaultEpoch] ZERO
    let aggregate ← getMapping instantWithdrawsRequests _user
    let remainingUser ← subPanic aggregate claimBasis
    setMapping instantWithdrawsRequests _user remainingUser
    let pending ← getStorage pendingInstantWithdraws
    if claimBasis >= pending then
      setStorage pendingInstantWithdraws 0
    else
      let rest ← subPanic pending claimBasis
      setStorage pendingInstantWithdraws rest
    let epochClaims ← getMappingUint instantWithdrawClaimsByEpoch defaultEpoch
    let restClaims ← subPanic epochClaims claimBasis
    setMappingUint instantWithdrawClaimsByEpoch defaultEpoch restClaims
    _burn _user claimBasis
    let price ← getStorage defaultRecoveryPrice
    let prod ← mulPanic claimBasis price
    let paid ← divPanic prod RECOVERY_FULL
    _transferDefaultRecovery _user paid
    return claimBasis

  -- L716-723: `_defaultPrefundedInstantReserve() internal view returns (uint256 prefundedReserve)`
  function internal _defaultPrefundedInstantReserve () : Uint256 := do
    let pendingInstant ← getStorage pendingInstantWithdraws
    if pendingInstant == 0 then
      return 0
    else
      pure ()
    let _epochNumber ← getStorage epochNumber
    let instantBasis ← getMappingUint instantWithdrawClaimsByEpoch _epochNumber
    if instantBasis > pendingInstant then
      let r ← subPanic instantBasis pendingInstant
      return r
    else
      return 0

  -- L728-736: `_defaultActiveInterestBasis(IIdleCDOEpochVariant _cdo) internal view returns (uint256 activeInterest)`
  function allow_post_interaction_writes internal _defaultActiveInterestBasis (_cdo : IIdleCDOEpochVariant) : Uint256 := do
    let expectedInterest ← _cdoExpectedEpochInterest _cdo
    let pendingFees ← _cdoPendingWithdrawFees _cdo
    if expectedInterest <= pendingFees then
      return 0
    else
      pure ()
    let activeInterest0 ← subPanic expectedInterest pendingFees
    let _fee ← _cdoFee _cdo
    let feeProd ← mulPanic activeInterest0 _fee
    let feeAmount ← divPanic feeProd FULL_ALLOC
    let activeInterest ← subPanic activeInterest0 feeAmount
    return activeInterest

  -- L744-755: `_defaultBBBasis(IIdleCDOEpochVariant _cdo, uint256 _activeBalance, uint256 _activeInterest) internal view returns (uint256 bbBasis)`
  function allow_post_interaction_writes internal _defaultBBBasis (_cdo : IIdleCDOEpochVariant, _activeBalance : Uint256, _activeInterest : Uint256) : Uint256 := do
    let savedAA ← _cdoLastNAVAA _cdo
    let savedBB ← _cdoLastNAVBB _cdo
    let activeBasis ← addPanic _activeBalance _activeInterest
    if savedBB == 0 || activeBasis == 0 then
      return 0
    else
      pure ()
    if savedAA == 0 then
      return activeBasis
    else
      pure ()
    let savedNAV ← addPanic savedAA savedBB
    let grossProd ← mulPanic _activeBalance savedBB
    let grossBBBasis ← divPanic grossProd savedNAV
    let split ← _cdoTrancheAPRSplitRatio _cdo
    let bbShare ← subPanic FULL_ALLOC split
    let interestProd ← mulPanic _activeInterest bbShare
    let bbInterest ← divPanic interestProd FULL_ALLOC
    let bbBasis ← addPanic grossBBBasis bbInterest
    return bbBasis

  -- L644-649: `defaultPendingClaimBasis() public view returns (uint256 basis)`
  function defaultPendingClaimBasis () : Uint256 := do
    let basis0 ← getStorage pendingWithdraws
    let _pendingInstantWithdraws ← getStorage pendingInstantWithdraws
    if _pendingInstantWithdraws != 0 then
      let _epochNumber ← getStorage epochNumber
      let instantBasis ← getMappingUint instantWithdrawClaimsByEpoch _epochNumber
      let basis ← addPanic basis0 instantBasis
      return basis
    else
      return basis0

  -- L460-482: `_lossActiveBasis(IIdleCDOEpochVariant _cdo) internal view returns (uint256 activeBasis)`
  function allow_post_interaction_writes internal _lossActiveBasis (_cdo : IIdleCDOEpochVariant) : Uint256 := do
    let minted ← _cdoIsInterestMinted _cdo
    if minted then
      let _idleCDO ← getStorageAddr idleCDO
      let bal ← getMapping _balances _idleCDO
      let expected ← _cdoExpectedEpochInterest _cdo
      let r ← addPanic bal expected
      return r
    else
      pure ()
    let activeBasis0 ← _cdoGetContractValue _cdo
    let mut activeBasis := activeBasis0
    let expectedInterest ← _cdoExpectedEpochInterest _cdo
    let pendingFees ← _cdoPendingWithdrawFees _cdo
    if expectedInterest > pendingFees then
      let activeInterest0 ← subPanic expectedInterest pendingFees
      let mut activeInterest := activeInterest0
      let _unclaimedFees ← _cdoUnclaimedFees _cdo
      let _openingUnclaimedFees ← _cdoOpeningUnclaimedFees _cdo
      let epochFees ← subPanic _unclaimedFees _openingUnclaimedFees
      if activeInterest > epochFees then
        let excess ← subPanic activeInterest epochFees
        let _fee ← _cdoFee _cdo
        let feeProd ← mulPanic excess _fee
        let feeAmount ← divPanic feeProd FULL_ALLOC
        let netActiveInterest ← subPanic activeInterest feeAmount
        activeInterest := netActiveInterest
      else
        pure ()
      let withInterest ← addPanic activeBasis activeInterest
      activeBasis := withInterest
    else
      pure ()
    return activeBasis

  -- ---------------------------------------------------------------------------
  -- External methods
  -- ---------------------------------------------------------------------------

  -- L243-295: `requestWithdraw(uint256 _amount, address _user, uint256 _principal) external`
  -- (early `return;` statements are nested as `if`/`else`: the DSL has no `return ()`)
  function reentrancy_trusted allow_post_interaction_writes requestWithdraw (_amount : Uint256, _user : Address, _principal : Uint256) : Unit := do
    _onlyIdleCDO
    _ensureDefaultRecoveryInitialized()
    if _amount == 0 then
      pure ()
    else
      let sender ← msgSender
      -- L247-258
      let finalized ← getStorage defaultRecoveryFinalized
      if finalized != 0 then
        let hasRequest ← _hasWithdrawRequest _user
        let instantReq ← getMapping instantWithdrawsRequests _user
        let postDefault ← getMapping postDefaultRequests _user
        if hasRequest || instantReq != 0 || postDefault != 0 then
          revert NotAllowed()
        else
          pure ()
        _burn sender _amount
        _mint _user _amount
        setMapping postDefaultRequests _user _amount
      else
        -- L259-271
        let cdo ← getStorageAddr idleCDO
        let endDate ← _cdoEpochEndDate cdo
        let isClosed := endDate == 0
        let currentEpoch ← getStorage epochNumber
        let lossEpoch ← getMapping lastWithdrawRequest _user
        let lossRecoveryPrice ← getMappingUint lossRecoveryPriceByEpoch lossEpoch
        if lossRecoveryPrice != 0 then
          let byEpoch ← getMappingN withdrawsRequestsByEpoch [_user, lossEpoch]
          let principal ← structMember "apr0Users" _user "principal"
          let principalEpoch ← structMember "apr0Users" _user "principalEpoch"
          if byEpoch != ZERO || (principal != ZERO && principalEpoch == lossEpoch) then
            revert NotAllowed()
          else
            pure ()
        else
          pure ()
        -- L273-282
        _burn sender _principal
        _mint _user _amount
        if isClosed then
          pure ()
        else
          let _pendingWithdraws ← getStorage pendingWithdraws
          let next ← addPanic _pendingWithdraws _amount
          setStorage pendingWithdraws next
        setMapping lastWithdrawRequest _user currentEpoch
        -- L285-294
        let _unscaledApr ← getStorage unscaledApr
        if _unscaledApr == 0 && isClosed == false then
          _requestWithdrawApr0 _amount _user
        else
          let aggregate ← getMapping withdrawsRequests _user
          let nextAggregate ← addPanic aggregate _amount
          setMapping withdrawsRequests _user nextAggregate
          let byEpoch ← getMappingN withdrawsRequestsByEpoch [_user, currentEpoch]
          let nextByEpoch ← addPanic byEpoch _amount
          setMappingN withdrawsRequestsByEpoch [_user, currentEpoch] nextByEpoch

  -- L301-314: `claimWithdrawRequest(address _user) external returns (uint256 amount)`
  function reentrancy_trusted allow_post_interaction_writes claimWithdrawRequest (_user : Address) : Uint256 := do
    _onlyIdleCDO
    let mut amount := 0
    let finalized ← getStorage defaultRecoveryFinalized
    if finalized != 0 then
      let postDefault ← _claimPostDefaultWithdrawRequest _user
      amount := postDefault
      if amount != 0 then
        return amount
      else
        pure ()
      let defaulted ← _claimDefaultedWithdrawRequest _user
      amount := defaulted
    else
      pure ()
    let lossAdjusted ← _claimLossAdjustedWithdrawRequest _user
    let withLoss ← addPanic amount lossAdjusted
    amount := withLoss
    let funded ← _claimFundedWithdrawRequest _user
    let total ← addPanic amount funded
    return total

  -- L356-375: `requestInstantWithdraw(uint256 _amount, address _user) external`
  function reentrancy_trusted allow_post_interaction_writes requestInstantWithdraw (_amount : Uint256, _user : Address) : Unit := do
    _onlyIdleCDO
    _ensureDefaultRecoveryInitialized()
    let sender ← msgSender
    _burn sender _amount
    _mint _user _amount
    let aggregate ← getMapping instantWithdrawsRequests _user
    let nextAggregate ← addPanic aggregate _amount
    setMapping instantWithdrawsRequests _user nextAggregate
    let currentEpoch ← getStorage epochNumber
    let byEpoch ← getMappingN instantWithdrawsRequestsByEpoch [_user, currentEpoch]
    let nextByEpoch ← addPanic byEpoch _amount
    setMappingN instantWithdrawsRequestsByEpoch [_user, currentEpoch] nextByEpoch
    let claims ← getMappingUint instantWithdrawClaimsByEpoch currentEpoch
    let nextClaims ← addPanic claims _amount
    setMappingUint instantWithdrawClaimsByEpoch currentEpoch nextClaims
    let pending ← getStorage pendingInstantWithdraws
    let nextPending ← addPanic pending _amount
    setStorage pendingInstantWithdraws nextPending

  -- L380-393: `claimInstantWithdrawRequest(address _user) external`
  function reentrancy_trusted allow_post_interaction_writes claimInstantWithdrawRequest (_user : Address) : Unit := do
    _onlyIdleCDO
    let finalized ← getStorage defaultRecoveryFinalized
    let instantFinalized ← getStorage defaultInstantWithdrawsFinalized
    if finalized != 0 && instantFinalized != 0 then
      let _claimedInstant ← _claimDefaultedInstantWithdrawRequest _user
    else
      pure ()
    let amount ← getMapping instantWithdrawsRequests _user
    _burn _user amount
    setMapping instantWithdrawsRequests _user 0
    _transferFundedClaim _user amount

  -- L398-403: `collectInstantWithdrawFunds(uint256 _amount) external`
  function allow_post_interaction_writes reentrancy_trusted collectInstantWithdrawFunds (_amount : Uint256) : Unit := do
    _onlyIdleCDO
    if _amount == 0 then
      pure ()
    else
      let pending ← getStorage pendingInstantWithdraws
      let next ← subPanic pending _amount
      setStorage pendingInstantWithdraws next
      let _underlyingToken ← getStorageAddr underlyingToken
      let _idleCDO ← getStorageAddr idleCDO
      let self ← contractAddress
      _safeTransferFrom _underlyingToken _idleCDO self _amount

  -- L411-430: `collectWithdrawFunds(uint256 _amount) external`
  function allow_post_interaction_writes reentrancy_trusted collectWithdrawFunds (_amount : Uint256) : Unit := do
    _onlyIdleCDO
    let pendingBasis ← getStorage pendingWithdraws
    if _amount < pendingBasis then
      let initialized ← getStorage defaultRecoveryInitialized
      if initialized == 0 then
        revert NotAllowed()
      else
        pure ()
      let prod ← mulPanic _amount RECOVERY_FULL
      let lossRecoveryPrice ← divPanic prod pendingBasis
      if lossRecoveryPrice == 0 then
        revert NotAllowed()
      else
        pure ()
      setStorage pendingWithdraws 0
      let _epochNumber ← getStorage epochNumber
      setMappingUint lossRecoveryPriceByEpoch _epochNumber lossRecoveryPrice
    else
      let rest ← subPanic pendingBasis _amount
      setStorage pendingWithdraws rest
    if _amount != 0 then
      let _underlyingToken ← getStorageAddr underlyingToken
      let _idleCDO ← getStorageAddr idleCDO
      let self ← contractAddress
      _safeTransferFrom _underlyingToken _idleCDO self _amount
    else
      pure ()

  -- L440-460: `previewLossAdjustedWithdrawFunds(uint256 _lossAmount) external view returns (uint256 pendingToFund, uint256 activeLoss)`
  function previewLossAdjustedWithdrawFunds (_lossAmount : Uint256) : Tuple [Uint256, Uint256] := do
    let pendingBasis ← getStorage pendingWithdraws
    if _lossAmount == 0 then
      return (pendingBasis, _lossAmount)
    else
      pure ()
    let cdo ← getStorageAddr idleCDO
    let activeBasis ← _lossActiveBasis cdo
    if pendingBasis == 0 then
      if _lossAmount > activeBasis then
        revert NotAllowed()
      else
        pure ()
      return (0, _lossAmount)
    else
      pure ()
    let initialized ← getStorage defaultRecoveryInitialized
    if initialized == 0 then
      revert NotAllowed()
    else
      pure ()
    let totalBasis ← addPanic activeBasis pendingBasis
    if _lossAmount >= totalBasis then
      revert NotAllowed()
    else
      pure ()
    let prod ← mulPanic _lossAmount pendingBasis
    let pendingLoss ← divPanic prod totalBasis
    let pendingToFund ← subPanic pendingBasis pendingLoss
    let activeLoss ← subPanic _lossAmount pendingLoss
    return (pendingToFund, activeLoss)

  -- L501-552: `prepareStopEpochWithApr0(uint256 _interest, bool _resolved) public returns (uint256 _expInterest, uint256 _adjPendingWithdrawFees)`
  function reentrancy_trusted allow_post_interaction_writes prepareStopEpochWithApr0Resolved (_interest : Uint256, _resolved : Bool) : Tuple [Uint256, Uint256] := do
    _onlyIdleCDO
    let cdo ← getStorageAddr idleCDO
    let _pendingFees ← _cdoPendingWithdrawFees cdo
    let _tvl ← _cdoGetContractValue cdo
    let mut _expInterest := _interest
    if _resolved || _interest > 1 then
      _expInterest := _interest
    else
      let expected ← _cdoExpectedEpochInterest cdo
      _expInterest := expected
    let mut _adjPendingWithdrawFees := _pendingFees
    let _principal ← getStorage apr0TotalPrincipal
    if _principal == 0 then
      return (_expInterest, _adjPendingWithdrawFees)
    else
      pure ()
    let _unscaledApr ← getStorage unscaledApr
    if _unscaledApr != 0 then
      revert NotAllowed()
    else
      pure ()
    let mut _apr0NetInterest := 0
    if (_resolved || _expInterest > 1) && _expInterest > _pendingFees then
      let _interestNetOfFees ← subPanic _expInterest _pendingFees
      let _totalPrincipalForSplit ← addPanic _tvl _principal
      if _totalPrincipalForSplit != 0 then
        let prod ← mulPanic _interestNetOfFees _principal
        let _apr0InterestGross ← divPanic prod _totalPrincipalForSplit
        if _apr0InterestGross != 0 then
          let _fee ← _cdoFee cdo
          let feeProd ← mulPanic _apr0InterestGross _fee
          let _apr0Fee ← divPanic feeProd FULL_ALLOC
          -- LEAN-GAP (do-notation, lean4 v4.31.0): interleaving `let ← ` binds with
          -- reassignments of these three mutables in this branch makes the
          -- `else pure ()` arms elaborate against `Uint256`; the binds are
          -- hoisted above the reassignments (same values, same order of effects).
          let net ← subPanic _apr0InterestGross _apr0Fee
          let adj ← addPanic _adjPendingWithdrawFees _apr0Fee
          let exp ← subPanic _expInterest net
          _apr0NetInterest := net
          _adjPendingWithdrawFees := adj
          _expInterest := exp
        else
          pure ()
      else
        pure ()
    else
      pure ()
    if _apr0NetInterest != 0 then
      let _pendingWithdraws ← getStorage pendingWithdraws
      let next ← addPanic _pendingWithdraws _apr0NetInterest
      setStorage pendingWithdraws next
      let _epochNumber ← getStorage epochNumber
      let rateProd ← mulPanic _apr0NetInterest 1000000000000000000
      let rate ← divPanic rateProd _principal
      setMappingUint apr0RateByEpoch _epochNumber rate
    else
      pure ()
    setStorage apr0TotalPrincipal 0
    return (_expInterest, _adjPendingWithdrawFees)

  -- L492-494: `prepareStopEpochWithApr0(uint256 _interest) external returns (uint256 _expInterest, uint256 _adjPendingWithdrawFees)`
  function reentrancy_trusted allow_post_interaction_writes prepareStopEpochWithApr0 (_interest : Uint256) : Tuple [Uint256, Uint256] := do
    let (expInterest, adjPendingWithdrawFees) ← prepareStopEpochWithApr0Resolved _interest false
    return (expInterest, adjPendingWithdrawFees)

  -- L581-585: `sendInterestAndDeposits(uint256 _amount) external`
  function allow_post_interaction_writes reentrancy_trusted sendInterestAndDeposits (_amount : Uint256) : Unit := do
    _onlyIdleCDO
    if _amount == 0 then
      pure ()
    else
      let _token ← getStorageAddr token
      let _idleCDO ← getStorageAddr idleCDO
      _safeTransfer _token _idleCDO _amount

  -- L589-592: `burnStrategyTokens(uint256 _amount) external`
  function allow_post_interaction_writes burnStrategyTokens (_amount : Uint256) : Unit := do
    _onlyIdleCDO
    let sender ← msgSender
    _burn sender _amount

  -- L596-617: `deposit(uint256 _amount) external virtual override returns (uint256)`
  function reentrancy_trusted allow_post_interaction_writes virtual deposit (_amount : Uint256) : Uint256 := do
    _onlyIdleCDO
    let sender ← msgSender
    if _amount > 0 then
      let _underlyingToken ← getStorageAddr underlyingToken
      let self ← contractAddress
      _safeTransferFrom _underlyingToken sender self _amount
      _mint sender _amount
    else
      pure ()
    let cdo ← getStorageAddr idleCDO
    let running ← _cdoIsEpochRunning cdo
    if running then
      setStorage totEpochDeposits 0
      let _epochNumber ← getStorage epochNumber
      let next ← addPanic _epochNumber 1
      setStorage epochNumber next
    else
      let _totEpochDeposits ← getStorage totEpochDeposits
      let next ← addPanic _totEpochDeposits _amount
      setStorage totEpochDeposits next
    return _amount

  -- L621-624: `mintStrategyTokens(uint256 _amount) external`
  function allow_post_interaction_writes mintStrategyTokens (_amount : Uint256) : Unit := do
    _onlyIdleCDO
    let sender ← msgSender
    _mint sender _amount

  -- L629-633: `reserveDefaultRecovery(uint256 _amount) external`
  function allow_post_interaction_writes reserveDefaultRecovery (_amount : Uint256) : Unit := do
    _onlyIdleCDO
    let finalized ← getStorage defaultRecoveryFinalized
    if finalized != 0 then
      revert NotAllowed()
    else
      pure ()
    let reserve ← getStorage defaultRecoveryReserve
    let next ← addPanic reserve _amount
    setStorage defaultRecoveryReserve next

  -- L661-710: `finalizeDefaultRecovery(uint256 _recoveredAmount, address _recoverySource) external returns (uint256 defaultBBNav)`
  function reentrancy_trusted allow_post_interaction_writes finalizeDefaultRecovery (_recoveredAmount : Uint256, _recoverySource : Address) : Uint256 := do
    _onlyIdleCDO
    _ensureDefaultRecoveryInitialized()
    let cdo ← getStorageAddr idleCDO
    let finalized ← getStorage defaultRecoveryFinalized
    -- short-circuit order preserved: `cdo.defaulted()` is only read when
    -- `defaultRecoveryFinalized` is false
    if finalized != 0 then
      revert NotAllowed()
    else
      let isDefaulted ← _cdoDefaulted cdo
      if isDefaulted == false then
        revert NotAllowed()
      else
        pure ()
    if _recoveredAmount != 0 && _recoverySource == zeroAddress then
      revert NotAllowed()
    else
      pure ()
    -- L686-693
    let activeBalance0 ← _cdoGetContractValue cdo
    let activeInterest ← _defaultActiveInterestBasis cdo
    let activeBasis ← addPanic activeBalance0 activeInterest
    let defaultBBNav0 ← _defaultBBBasis cdo activeBalance0 activeInterest
    let pendingBasis ← defaultPendingClaimBasis
    let totalBasis ← addPanic activeBasis pendingBasis
    if totalBasis == 0 then
      revert NotAllowed()
    else
      pure ()
    -- L685-688
    let prefundedReserve ← _defaultPrefundedInstantReserve
    let heldReserve ← getStorage defaultRecoveryReserve
    let partialSum ← addPanic _recoveredAmount prefundedReserve
    let reserveAmount ← addPanic partialSum heldReserve
    let priceProd ← mulPanic reserveAmount RECOVERY_FULL
    let recoveryPrice ← divPanic priceProd totalBasis
    -- L690-696
    setStorage defaultRecoveryFinalized 1
    setStorage defaultRecoveryReserve reserveAmount
    setStorage defaultRecoveryPrice recoveryPrice
    let _epochNumber ← getStorage epochNumber
    setStorage defaultRecoveryEpoch _epochNumber
    let pendingInstant ← getStorage pendingInstantWithdraws
    if pendingInstant != 0 then
      setStorage defaultInstantWithdrawsFinalized 1
    else
      setStorage defaultInstantWithdrawsFinalized 0
    -- L712-720
    let activeProd ← mulPanic activeBasis recoveryPrice
    let activeFinalNAV ← divPanic activeProd RECOVERY_FULL
    let bbProd ← mulPanic defaultBBNav0 recoveryPrice
    let defaultBBNav ← divPanic bbProd RECOVERY_FULL
    let activeBalance ← getMapping _balances cdo
    if activeBalance > activeFinalNAV then
      let delta ← subPanic activeBalance activeFinalNAV
      _burn cdo delta
    else
      if activeFinalNAV > activeBalance then
        let delta ← subPanic activeFinalNAV activeBalance
        _mint cdo delta
      else
        pure ()
    -- L706-709
    if _recoveredAmount != 0 then
      let _underlyingToken ← getStorageAddr underlyingToken
      let self ← contractAddress
      _safeTransferFrom _underlyingToken _recoverySource self _recoveredAmount
    else
      pure ()
    return defaultBBNav

  -- L948-951: `setCanTransfer(bool _canTransfer) external`
  function setCanTransfer (_canTransfer : Bool) : Unit := do
    let sender ← msgSender
    let _manager ← getStorageAddr manager
    if sender != _manager || _canTransfer then
      revert NotAllowed()
    else
      pure ()
    setStorage canTransfer 0

  -- L124-158: proxy initialization (fresh-state initializer entry).
  -- G29: borrowerName is retained as an argument; ERC20 metadata slots
  -- 104/105 are omitted by the existing ERC20Upgradeable transcription.
  -- The implementation constructor's token=address(1) is not proxy storage.
  function reentrancy_trusted allow_post_interaction_writes «initialize»
      (_underlyingToken : IDeploymentDecimals, _owner : Address,
       _manager : Address, _borrower : Address, borrowerName : String,
       _apr : Uint256) : Unit := do
    -- Initializable.initializer: fresh proxy entry, then parent init calls.
    let version ← getStorage _initialized
    require (version == 0) "Initializable: contract is already initialized"
    setStorage _initialized 1
    setStorage _initializing 1
    -- L132-133: Ownable.__Ownable_init / ReentrancyGuard.__..._init.
    let sender ← msgSender
    _transferOwnership sender
    setStorage _status 1
    -- L134
    let previousToken ← getStorageAddr token
    require (previousToken == zeroAddress) "Token is already initialized"
    -- L137-140
    setStorageAddr token _underlyingToken
    setStorageAddr underlyingToken _underlyingToken
    let decimals_ ← _underlyingToken.decimals
    setStorage tokenDecimals decimals_
    -- Checked Solidity exponentiation, exact overflow threshold for base 10.
    require (decimals_ < 78) "Panic(0x11)"
    setStorage oneToken (pow 10 decimals_)
    -- L141-147
    setStorageAddr borrower _borrower
    setStorageAddr manager _manager
    setStorage maxApr DEFAULT_MAX_APR
    setStorage lastApr _apr
    setStorage unscaledApr _apr
    setStorage defaultRecoveryInitialized 1
    -- L150-154: name/symbol metadata projection, G29 (no numeric writes).
    -- L157
    transferOwnership _owner
    setStorage _initializing 0
    emit "Initialized" [INITIAL_VERSION]

  -- L972-976: `setWhitelistedCDO(address _cdo) external onlyOwner`
  function allow_post_interaction_writes setWhitelistedCDO (_cdo : Address) with onlyOwner : Unit := do
    let currentCDO ← getStorageAddr idleCDO
    if currentCDO != zeroAddress then
      revert NotAllowed()
    else
      pure ()
    require (_cdo != zeroAddress) "IS_0"
    setStorageAddr idleCDO _cdo

  -- L984-987: `transferToken(address _token, uint256 value, address _to) external onlyOwner`
  function allow_post_interaction_writes reentrancy_trusted transferToken (_token : IERC20Detailed, value : Uint256, _to : Address) with onlyOwner : Unit := do
    let _underlying ← getStorageAddr token
    if _token == _underlying then
      revert NotAllowed()
    else
      pure ()
    _safeTransfer _token _to value

  -- L983-986: `redeem(uint256 _amount)` unused IIdleCDOStrategy stub (returns the default 0)
  function redeem (_amount : Uint256) : Uint256 := do
    return 0

  -- L989-991: `redeemUnderlying(uint256)` unused stub
  function redeemUnderlying (_amount : Uint256) : Uint256 := do
    return 0

  -- L994-998: `pullStkAAVE()` unused stub
  function pure pullStkAAVE () : Uint256 := do
    return 0

end ParetoCreditVault.Audit.Verity.Source.Strategy
