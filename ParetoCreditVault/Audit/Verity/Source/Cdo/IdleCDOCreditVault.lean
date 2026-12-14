import ParetoCreditVault.Audit.Verity.Source.Cdo.PausableUpgradeable
import ParetoCreditVault.Audit.Verity.Source.Cdo.GuardedLaunchUpgradable
import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOStorage
import ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault
import ParetoCreditVault.Audit.Verity.Source.Tokens.IdleCDOTranche

/-!
Source: `contracts/IdleCDOCreditVault.sol` (idle-tranches 440fe50), lines 19-645.
Solidity: `contract IdleCDOCreditVault is PausableUpgradeable, GuardedLaunchUpgradable,
IdleCDOStorage`. Storage: inherited only (see the parents for the slot map).

Translation conventions (every deviation is a VERITY-GAP recorded in
`audit/source-map.yaml`):

* Functions are ordered callee-first because the executable plane rejects
  forward references; the `-- Lnn` comments give the source line of each.
* Solidity `view` markers are dropped wherever the body (transitively) contains
  `require`/`revert` or an external static call: the macro's automatic
  view-frame proof fails on those shapes. The source mutability is kept in the
  comment.
* `if` statements always carry an `else pure ()` (no `if` without `else`).
* Ternaries over `int256` or `bool` values are written as statement-level
  `if`/`else` with a mutable local (pure `if` expressions are word-only).
* Storage `bool`s are 0/1 words; `_getAARatio`'s function pointer becomes two
  explicit branches; `getApr`'s `bool == bool` comparison becomes nested `if`s.
* External calls on addresses read from storage go through thin internal
  wrappers with interface-typed parameters (`_strategyDeposit`, `_erc20BalanceOf`,
  ...): Verity has no interface-typed storage fields and no cast from an address
  local to an interface. Tranche parameters are typed `IdleCDOTranche`.
* Token balance reads (`_contractTokenBalance`, `_erc20BalanceOf`) go through
  the `deferred` `IERC20Upgradeable` binding of `GuardedLaunchUpgradable`
  (Verity PR #2441, pin 3e08b8dc, G15/G25), so `getContractValue`, `_managedContractValue`,
  `_updateAccounting`, `virtualPrice`, ... take the executable call context;
  zero-argument calls to them are spelled `f()` (G20).
* SafeERC20 `safeTransfer`/`safeTransferFrom` are the plain ERC-20 calls whose
  `bool` result must be true (assumption A2).
* Initialization now transcribes the numeric/address projection, including
  fresh proxy initializer bookkeeping. G29 projects out token name/symbol
  storage consistently with the existing ERC-20/tranche model; `_concat`
  cannot be declared with its source String result at this pin. Creation is
  a typed deferred boundary (ITrancheDeployment.deploy), answered by executing
  the generated tranche constructor at fresh addresses. No tranche storage
  writes are inserted into the CDO body. `_emergencyShutdown` and
  `restoreOperations` have empty parent bodies and are overridden by
  `IdleCDOEpochVariant`.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Cdo

open _root_.Verity hiding pure bind
open _root_.Verity.EVM.Uint256
open _root_.Verity.Stdlib.Math
open Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber

verity_contract IdleCDOCreditVault is PausableUpgradeable, GuardedLaunchUpgradable, IdleCDOStorage where
  storage

  errors
    error AlreadyInitialized()
    error Default()
    error AmountTooHigh()

  constants
    INITIAL_VERSION : Uint256 := 1
    DEPLOY_MAX_UINT256 : Uint256 := 115792089237316195423570985008687907853269984665640564039457584007913129639935

  interfaces
    -- G29: creation boundary; the responder executes the generated tranche
    -- constructor at a fresh AA (kind=0) or BB (kind=1) address. Metadata is
    -- projected away consistently with Tokens.IdleCDOTranche.
    interface ITrancheDeployment where
      function deploy(Uint256) returns (Address)
    end
    interface IDeploymentDecimals where
      function decimals() view returns (Uint256)
    end
    -- Distinct interface needed for runtime dispatch to either underlying
    -- ERC20 or strategy ERC20 (the layouts differ).
    interface IDeploymentERC20 where
      function allowance(Address, Address) view returns (Uint256)
      function approve(Address, Uint256) returns (Bool)
    end
    interface IIdleCDOStrategy where
      function epochNumber() view returns (Uint256)
      function setAprsWithBuffer(Uint256, Uint256, Uint256)
      function strategyToken() view returns (Address)
      function getApr() view returns (Uint256)
      function price() view returns (Uint256)
      function deposit(Uint256) returns (Uint256)
    end
    interface IERC20Detailed where
      function balanceOf(Address) view returns (Uint256)
      function transfer(Address, Uint256) returns (Bool)
      function transferFrom(Address, Address, Uint256) returns (Bool)
      function allowance(Address, Address) view returns (Uint256)
      function approve(Address, Uint256) returns (Bool)
    end
    interface IKeyring where
      function checkCredential(Uint256, Address) view returns (Bool)
    end
    interface IdleCDOTranche where
      function totalSupply() view returns (Uint256)
      function balanceOf(Address) view returns (Uint256)
      function mint(Address, Uint256)
      function burn(Address, Uint256)
    end

  -- Bound callee (G1 fix #2430, since pin 6cbcbd51; hop channels namespaced
  -- per contract since the PR #2441 pin, G24): the strategy interface
  -- of the parent is bound to the generated strategy, so `_strategyGetApr` /
  -- `_strategyDeposit` hop into `IdleCreditVault.getApr` / `.deposit`
  -- (`Contract.hopCallView` / `hopCall`). Named `strategyBase` so that it
  -- cannot collide with the child's `strategy : IIdleCreditVault` binding.
  --
  -- Tranches and underlying (Verity PR #2458, runtime-target dispatch, pinned
  -- at the integration commit 6171e73a): `AATranche` and `BBTranche` bind the
  -- one `IdleCDOTranche` interface to the same callee contract, so every typed
  -- call on a `_tranche` parameter (`mint`, `burn`, `totalSupply`) runs the
  -- generated `Tokens.IdleCDOTranche` body in `Contract.hopCall` /
  -- `hopCallView` at the RUNTIME target `_tranche`; storage is namespaced per
  -- target (G24), so the two tranches are two distinct tokens. Declared here
  -- (source: `IdleCDOCreditVault.sol` calls `IdleCDOTranche(_tranche)`), so the
  -- parent's own bodies and the child's re-elaborated copies both dispatch the
  -- real tranche. `token : IERC20Detailed` is the single binding of that
  -- interface: the underlying transfers (target `token`) and `_userTrancheBal`
  -- (target a tranche, whose `balanceOf` is the inherited ERC-20 body) run the
  -- ERC-20 body at the call's runtime target.
  linked_contracts
    trancheDeployment : ITrancheDeployment := deferred
    deploymentDecimals : IDeploymentDecimals := deferred
    deploymentERC20 : IDeploymentERC20 := deferred
    strategyBase : IIdleCDOStrategy := ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault
    AATranche : IdleCDOTranche := ParetoCreditVault.Audit.Verity.Source.Tokens.IdleCDOTranche
    BBTranche : IdleCDOTranche := ParetoCreditVault.Audit.Verity.Source.Tokens.IdleCDOTranche
    token : IERC20Detailed := ParetoCreditVault.Audit.Verity.Source.Tokens.ERC20

  -- ---------------------------------------------------------------------------
  -- VERITY-GAP wrappers: interface calls on storage-held addresses.
  -- (`_erc20BalanceOf` lives in GuardedLaunchUpgradable, see there.)
  -- ---------------------------------------------------------------------------
  -- Hoisted from `IdleCDOEpochVariant` (VERITY-GAP G6, verity#2419): the
  -- child's `_deposit` override is elaborated at this parent's position and
  -- cannot reference the child's helpers, so the keyring wrapper (G5 interface
  -- cast, `IKeyring(keyring).checkCredential(...)`) lives here. Solidity
  -- declares it only in `IdleCDOEpochVariant.sol` L984-987 (`isWalletAllowed`).
  function internal _keyringCheckCredential (_k : IKeyring, _policy : Uint256, _user : Address) : Bool := do
    let ok ← _k.checkCredential _policy _user
    return ok

  -- SafeERC20Upgradeable.safeTransfer (A2: standard ERC-20 returning bool)
  function internal reentrancy_trusted _safeTransfer (_token : IERC20Detailed, _to : Address, _amount : Uint256) : Unit := do
    let ok ← _token.transfer _to _amount
    require ok "SafeERC20: ERC20 operation did not succeed"

  -- SafeERC20Upgradeable.safeTransferFrom (A2)
  function internal reentrancy_trusted _safeTransferFrom (_token : IERC20Detailed, _from : Address, _to : Address, _amount : Uint256) : Unit := do
    let ok ← _token.transferFrom _from _to _amount
    require ok "SafeERC20: ERC20 operation did not succeed"

  -- G6: hoisted initialization call wrapper so the override can use it
  -- when re-elaborated at the parent's extension hook position.
  function internal reentrancy_trusted _initStrategySetAprsWithBuffer
      (_s : IIdleCDOStrategy, _apr : Uint256, _duration : Uint256,
       _buffer : Uint256) : Unit := do
    _s.setAprsWithBuffer _apr _duration _buffer

  function internal _strategyEpochNumber (_strategy : IIdleCDOStrategy) : Uint256 := do
    let ep ← _strategy.epochNumber
    return ep

  function internal _strategyGetApr (_strategy : IIdleCDOStrategy) : Uint256 := do
    let apr ← _strategy.getApr
    return apr

  function internal reentrancy_trusted _strategyDeposit (_strategy : IIdleCDOStrategy, _amount : Uint256) : Uint256 := do
    let minted ← _strategy.deposit _amount
    return minted

  function internal reentrancy_trusted _trancheMint (_tranche : IdleCDOTranche, _to : Address, _shares : Uint256) : Unit := do
    _tranche.mint _to _shares

  function internal reentrancy_trusted _trancheBurn (_tranche : IdleCDOTranche, _account : Address, _amount : Uint256) : Unit := do
    _tranche.burn _account _amount

  -- ---------------------------------------------------------------------------
  -- Helpers (source order: L539-626)
  -- ---------------------------------------------------------------------------

  -- L624-626: `_checkAmountTooHigh(bool _revertCondition) internal pure`
  function internal pure _checkAmountTooHigh (_revertCondition : Bool) : Unit := do
    if _revertCondition then
      revert AmountTooHigh()
    else
      pure ()

  -- L546-548: `_contractTokenBalance(address _token) internal view`
  -- Solidity: `IERC20Detailed(_token).balanceOf(address(this))`. The parameter is
  -- typed with the parent's `IERC20Upgradeable` (same `balanceOf(address)` ABI)
  -- because that interface is a `deferred` binding answered per target
  -- (VERITY-GAP G25): the child binds `IERC20Detailed` to the ERC-20 model, and
  -- a named binding dispatches by interface, not by target, so
  -- `_contractTokenBalance(strategyToken)` would otherwise run the ERC-20
  -- model's `balanceOf` (slot 0) inside the strategy, whose balances live at
  -- slot 101 (ERC20Upgradeable layout).
  function internal _contractTokenBalance (_token : IERC20Upgradeable) : Uint256 := do
    let self ← contractAddress
    let bal ← _token.balanceOf self
    return bal

  -- L566-568: `_userTrancheBal(address _user, address _tranche) internal view`
  function internal _userTrancheBal (_user : Address, _tranche : IERC20Detailed) : Uint256 := do
    let bal ← _tranche.balanceOf _user
    return bal

  -- L580-583: `_transferUnderlyings(address _to, uint256 _amount) internal`
  function internal reentrancy_trusted _transferUnderlyings (_to : Address, _amount : Uint256) : Unit := do
    if _amount == 0 then
      pure ()
    else
      let _token ← getStorageAddr token
      _safeTransfer _token _to _amount

  -- L604-607: `_transferUnderlyingsFrom(address _from, address _to, uint256 _amount) internal`
  function internal reentrancy_trusted _transferUnderlyingsFrom (_from : Address, _to : Address, _amount : Uint256) : Unit := do
    if _amount == 0 then
      pure ()
    else
      let _token ← getStorageAddr token
      _safeTransferFrom _token _from _to _amount

  -- L596-598: `_feeReceiverAmount(uint256 _amount) internal view`
  function internal _feeReceiverAmount (_amount : Uint256) : Uint256 := do
    let _feeSplit ← getStorage feeSplit
    let prod ← mulPanic _amount _feeSplit
    let r ← divPanic prod FULL_ALLOC
    return r

  -- L587-591: `_transferFeeUnderlyings(uint256 _amount) internal`
  function allow_post_interaction_writes internal reentrancy_trusted _transferFeeUnderlyings (_amount : Uint256) : Unit := do
    let feeReceiverAmount ← _feeReceiverAmount _amount
    let _feeReceiver ← getStorageAddr feeReceiver
    _transferUnderlyings _feeReceiver feeReceiverAmount
    let _owner ← owner
    let rest ← subPanic _amount feeReceiverAmount
    _transferUnderlyings _owner rest

  -- L610-612: `_getStrategyApr() internal view`
  function internal _getStrategyApr () : Uint256 := do
    let _strategy ← getStorageAddr strategy
    let apr ← _strategyGetApr _strategy
    return apr

  -- L537-539: `_checkOnlyOwnerOrGuardian() internal view`
  function allow_post_interaction_writes internal _checkOnlyOwnerOrGuardian () : Unit := do
    let sender ← msgSender
    let _guardian ← getStorageAddr guardian
    if sender != _guardian then _checkOnlyOwner else pure ()

  -- ---------------------------------------------------------------------------
  -- Views and accounting (source order: L119-427, L494-501, L552-561)
  -- ---------------------------------------------------------------------------

  -- L268-270: `_trancheSupply(address _tranche) internal view`
  function internal _trancheSupply (_tranche : IdleCDOTranche) : Uint256 := do
    let supply ← _tranche.totalSupply
    return supply

  -- L274-276: `_lastSavedNAV(address _tranche) internal view`
  function internal _lastSavedNAV (_tranche : Address) : Uint256 := do
    let _AATranche ← getStorageAddr AATranche
    if _tranche == _AATranche then
      let nav ← getStorage lastNAVAA
      return nav
    else
      let nav ← getStorage lastNAVBB
      return nav

  -- L422-427: `_tranchePrice(address _tranche) internal view`
  function internal _tranchePrice (_tranche : IdleCDOTranche) : Uint256 := do
    let supply ← _trancheSupply _tranche
    if supply == 0 then
      let _oneToken ← getStorage oneToken
      return _oneToken
    else
      pure ()
    let _AATranche ← getStorageAddr AATranche
    if _tranche == _AATranche then
      let p ← getStorage priceAA
      return p
    else
      let p ← getStorage priceBB
      return p

  -- L119-121: `tranchePrice(address _tranche) external view`
  function tranchePrice (_tranche : IdleCDOTranche) : Uint256 := do
    let p ← _tranchePrice _tranche
    return p

  -- L87-89: `_protectedStrategyToken() internal view override returns (address)`
  function internal override _protectedStrategyToken () : Address := do
    let s ← getStorageAddr strategyToken
    return s

  -- L125-128: `getContractValue() public override view`
  -- `_contractTokenBalance(x)` is spelled through the parent-level wrapper
  -- because override bodies cannot reference child helpers (VERITY-GAP).
  function allow_post_interaction_writes override getContractValue () : Uint256 := do
    let self ← contractAddress
    let _strategyToken ← getStorageAddr strategyToken
    let strategyTokenBalance ← _erc20BalanceOf _strategyToken self
    let _token ← getStorageAddr token
    let tokenBalance ← _erc20BalanceOf _token self
    let _unclaimedFees ← getStorage unclaimedFees
    let gross ← addPanic strategyTokenBalance tokenBalance
    let value ← subPanic gross _unclaimedFees
    return value

  -- L133-137: `_managedContractValue() internal virtual view`
  function internal virtual _managedContractValue () : Uint256 := do
    let _strategyToken ← getStorageAddr strategyToken
    let strategyTokenBalance ← _contractTokenBalance _strategyToken
    let fees ← getStorage unclaimedFees
    if strategyTokenBalance > fees then
      let net ← subPanic strategyTokenBalance fees
      return net
    else
      return 0

  -- L562-566: `_performanceFee(uint256 interest, uint256 managementFees) internal view returns (uint256 fees)`
  function internal _performanceFee (_interest : Uint256, _managementFees : Uint256) : Uint256 := do
    if _managementFees < _interest then
      let diff ← subPanic _interest _managementFees
      let _fee ← getStorage fee
      let prod ← mulPanic diff _fee
      let fees ← divPanic prod FULL_ALLOC
      return fees
    else
      return 0

  -- L575-579: `_calculateManagementFee(uint256 _nav, uint256 _duration) internal view`
  function allow_post_interaction_writes internal _calculateManagementFee (_nav : Uint256, _duration : Uint256) : Uint256 := do
    let _strategy ← getStorageAddr strategy
    let ep ← _strategyEpochNumber _strategy
    if ep == 0 then
      return 0
    else
      pure ()
    let _managementFee ← getStorage managementFee
    let prod1 ← mulPanic _nav _managementFee
    let prod2 ← mulPanic prod1 _duration
    -- 3153600000000 == FULL_ALLOC * 365 days
    let r ← divPanic prod2 3153600000000
    return r

  -- L559-564: `_accrueManagementFee() internal`
  function allow_post_interaction_writes internal _accrueManagementFee () : Unit := do
    let nav ← _managedContractValue()
    let now ← blockTimestamp
    let _latestHarvestBlock ← getStorage latestHarvestBlock
    let elapsed ← subPanic now _latestHarvestBlock
    let accruedFee ← _calculateManagementFee nav elapsed
    let _pendingManagementFees ← getStorage pendingManagementFees
    let newPending ← addPanic _pendingManagementFees accruedFee
    setStorage pendingManagementFees newPending
    let _unclaimedFees ← getStorage unclaimedFees
    let newFees ← addPanic _unclaimedFees accruedFee
    setStorage unclaimedFees newFees
    setStorage latestHarvestBlock now

  -- L289-337: `_virtualPriceAux(...) internal virtual view returns (uint256 _virtualPrice, int256 _totalTrancheGain)`
  -- @param _nav current NAV after performance fees
  function allow_post_interaction_writes internal virtual _virtualPriceAux (_tranche : IdleCDOTranche, _nav : Uint256, _lastNAV : Uint256, _lastTrancheNAV : Uint256, _managementFees : Uint256) : Tuple [Uint256, Int256] := do
    -- L298-300
    let trancheSupply ← _trancheSupply _tranche
    if trancheSupply == 0 then
      let _oneToken ← getStorage oneToken
      return (_oneToken, toInt256 0)
    else
      pure ()
    if _lastTrancheNAV == 0 then
      return (0, toInt256 0)
    else
      pure ()
    -- L308: `int256 totalGain = int256(_nav) - int256(_lastNAV);`
    let totalGain0 ← subPanic (toInt256 _nav) (toInt256 _lastNAV)
    let mut totalGain := totalGain0
    -- L312
    let _skipDefaultCheck ← getStorage skipDefaultCheck
    if totalGain == toInt256 0 && _managementFees == 0 && _skipDefaultCheck == 0 then
      let saved ← _tranchePrice _tranche
      return (saved, toInt256 0)
    else
      pure ()
    -- L315-318
    let withMgmt ← addPanic totalGain (toInt256 _managementFees)
    totalGain := withMgmt
    let _AATranche ← getStorageAddr AATranche
    let _isAATranche := _tranche == _AATranche
    let mut bbNav := _lastTrancheNAV
    if _isAATranche then
      let b ← subPanic _lastNAV _lastTrancheNAV
      bbNav := b
    else
      bbNav := _lastTrancheNAV
    let bbFeeProd ← mulPanic _managementFees bbNav
    let bbFee ← divPanic bbFeeProd _lastNAV
    -- L327-342
    let mut _totalTrancheGain := toInt256 0
    if _lastNAV == _lastTrancheNAV then
      _totalTrancheGain := totalGain
    else
      if totalGain > toInt256 0 then
        -- L331: `int256(uint256(totalGain) * (FULL_ALLOC - trancheAPRSplitRatio) / FULL_ALLOC)`
        let _trancheAPRSplitRatio ← getStorage trancheAPRSplitRatio
        let bbShare ← subPanic FULL_ALLOC _trancheAPRSplitRatio
        let prod ← mulPanic (toUint256 totalGain) bbShare
        let totalBBGainUint ← divPanic prod FULL_ALLOC
        let totalBBGain := toInt256 totalBBGainUint
        if _isAATranche then
          let g := sub totalGain totalBBGain
          _totalTrancheGain := g
        else
          _totalTrancheGain := totalBBGain
      else
        -- L336-339
        let maxBBLoss ← subPanic (toInt256 bbFee) (toInt256 bbNav)
        let mut totalBBLoss := maxBBLoss
        if totalGain > maxBBLoss then
          totalBBLoss := totalGain
        else
          pure ()
        if _isAATranche then
          let g := sub totalGain totalBBLoss
          _totalTrancheGain := g
        else
          _totalTrancheGain := totalBBLoss
    -- L342: `_totalTrancheGain -= int256(_isAATranche ? _managementFees - bbFee : bbFee);`
    let mut trancheFee := bbFee
    if _isAATranche then
      let af ← subPanic _managementFees bbFee
      trancheFee := af
    else
      trancheFee := bbFee
    let afterFee ← subPanic _totalTrancheGain (toInt256 trancheFee)
    _totalTrancheGain := afterFee
    -- L344: `uint256(int256(_lastTrancheNAV) + _totalTrancheGain) * ONE_TRANCHE_TOKEN / trancheSupply`
    let newTrancheNAV ← addPanic (toInt256 _lastTrancheNAV) _totalTrancheGain
    let scaled ← mulPanic (toUint256 newTrancheNAV) ONE_TRANCHE_TOKEN
    let _virtualPrice ← divPanic scaled trancheSupply
    return (_virtualPrice, _totalTrancheGain)

  -- L174-184: `virtualPrice(address _tranche) public virtual view`
  function allow_post_interaction_writes virtual virtualPrice (_tranche : IdleCDOTranche) : Uint256 := do
    let nav ← _managedContractValue()
    let now ← blockTimestamp
    let _latestHarvestBlock ← getStorage latestHarvestBlock
    let elapsed ← subPanic now _latestHarvestBlock
    let elapsedFee ← _calculateManagementFee nav elapsed
    let netNav ← subPanic nav elapsedFee
    let _lastNAVAA ← getStorage lastNAVAA
    let _lastNAVBB ← getStorage lastNAVBB
    let lastNAV ← addPanic _lastNAVAA _lastNAVBB
    let lastTrancheNAV ← _lastSavedNAV _tranche
    let _pendingManagementFees ← getStorage pendingManagementFees
    let totalMgmtFees ← addPanic _pendingManagementFees elapsedFee
    let (_virtualPrice, _gain) ← _virtualPriceAux _tranche netNav lastNAV lastTrancheNAV totalMgmtFees
    return _virtualPrice

  -- L264-266: `_virtualBalance(address _tranche, bool _instant) internal view`
  function allow_post_interaction_writes internal _virtualBalance (_tranche : IdleCDOTranche, _instant : Bool) : Uint256 := do
    let supply ← _trancheSupply _tranche
    let mut price := 0
    if _instant then
      let p ← _tranchePrice _tranche
      price := p
    else
      let p ← virtualPrice _tranche
      price := p
    let prod ← mulPanic supply price
    let r ← divPanic prod ONE_TRANCHE_TOKEN
    return r

  -- L417-425: `_getAARatio(bool _instant) internal view`
  function allow_post_interaction_writes internal _getAARatio (_instant : Bool) : Uint256 := do
    let _AATranche ← getStorageAddr AATranche
    let _BBTranche ← getStorageAddr BBTranche
    let AABal ← _virtualBalance _AATranche _instant
    let BBBal ← _virtualBalance _BBTranche _instant
    let contractVal ← addPanic AABal BBBal
    if contractVal == 0 then
      return 0
    else
      pure ()
    let prod ← mulPanic AABal FULL_ALLOC
    let r ← divPanic prod contractVal
    return r

  -- L141-157: `getApr(address _tranche) external view`
  function allow_post_interaction_writes getApr (_tranche : Address) : Uint256 := do
    let _AATrancheSplitRatio ← _getAARatio false
    let stratApr ← _getStrategyApr
    let _AATranche ← getStorageAddr AATranche
    if _AATrancheSplitRatio == 0 || _AATrancheSplitRatio == FULL_ALLOC then
      -- L146: `(_tranche == AATranche) == (_AATrancheSplitRatio == 0) ? 0 : stratApr`
      if _tranche == _AATranche then
        if _AATrancheSplitRatio == 0 then
          return 0
        else
          return stratApr
      else
        if _AATrancheSplitRatio == 0 then
          return stratApr
        else
          return 0
    else
      pure ()
    let _trancheAPRSplitRatio ← getStorage trancheAPRSplitRatio
    if _tranche != _AATranche then
      -- L153
      let bbAprShare ← subPanic FULL_ALLOC _trancheAPRSplitRatio
      let bbRatio ← subPanic FULL_ALLOC _AATrancheSplitRatio
      let prod ← mulPanic stratApr bbAprShare
      let r ← divPanic prod bbRatio
      return r
    else
      pure ()
    -- L156
    let prod ← mulPanic stratApr _trancheAPRSplitRatio
    let r ← divPanic prod _AATrancheSplitRatio
    return r

  -- L164-166: `getCurrentAARatio() external view`
  function getCurrentAARatio () : Uint256 := do
    let r ← _getAARatio false
    return r

  -- L386-401: `_updateSplitRatio(uint256 tvlAARatio) internal virtual`
  function internal virtual _updateSplitRatio (tvlAARatio : Uint256) : Unit := do
    let _minSplit0 ← getStorage minAprSplitAYS
    let mut _minSplit := _minSplit0
    if _minSplit == 0 then
      _minSplit := AA_RATIO_LIM_DOWN
    else
      pure ()
    let _isAYSActive ← getStorage isAYSActive
    if _isAYSActive != 0 then
      let mut aux := 0
      if tvlAARatio >= AA_RATIO_LIM_UP then
        if tvlAARatio == FULL_ALLOC then
          aux := FULL_ALLOC
        else
          aux := AA_RATIO_LIM_UP
      else
        if tvlAARatio > _minSplit then
          aux := tvlAARatio
        else
          aux := _minSplit
      let prod ← mulPanic aux tvlAARatio
      let ratio ← divPanic prod FULL_ALLOC
      setStorage trancheAPRSplitRatio ratio
    else
      pure ()

  -- L355-363: `_mintShares(address _tranche, address _to, uint256 _shares, uint256 _underlyings) internal`
  function internal reentrancy_trusted allow_post_interaction_writes _mintShares (_tranche : IdleCDOTranche, _to : Address, _shares : Uint256, _underlyings : Uint256) : Unit := do
    _trancheMint _tranche _to _shares
    let _AATranche ← getStorageAddr AATranche
    if _tranche == _AATranche then
      let nav ← getStorage lastNAVAA
      let next ← addPanic nav _underlyings
      setStorage lastNAVAA next
    else
      let nav ← getStorage lastNAVBB
      let next ← addPanic nav _underlyings
      setStorage lastNAVBB next

  -- L352-357: `_mintSharesAtCurrPrice(uint256 _amount, address _to, address _tranche) internal virtual`
  function internal reentrancy_trusted allow_post_interaction_writes virtual _mintSharesAtCurrPrice (_amount : Uint256, _to : Address, _tranche : IdleCDOTranche) : Uint256 := do
    let supply ← _trancheSupply _tranche
    let mut _minted := 0
    if supply == 0 then
      let _oneToken ← getStorage oneToken
      let scaled ← mulPanic _amount ONE_TRANCHE_TOKEN
      let m ← divPanic scaled _oneToken
      _minted := m
    else
      let savedNav ← _lastSavedNAV _tranche
      let prod ← mulPanic _amount supply
      let m ← divPanic prod savedNav
      _minted := m
    _mintShares _tranche _to _minted _amount
    return _minted

  -- L369-382: `_withdrawOps(uint256 _amount, uint256 _underlyings, address _tranche) internal`
  function internal reentrancy_trusted allow_post_interaction_writes _withdrawOps (_amount : Uint256, _underlyings : Uint256, _tranche : IdleCDOTranche) : Unit := do
    let sender ← msgSender
    _trancheBurn _tranche sender _amount
    let _AATranche ← getStorageAddr AATranche
    if _tranche == _AATranche then
      let nav ← getStorage lastNAVAA
      let next ← subPanic nav _underlyings
      setStorage lastNAVAA next
    else
      let nav ← getStorage lastNAVBB
      let next ← subPanic nav _underlyings
      setStorage lastNAVBB next
    let ratio ← _getAARatio true
    _updateSplitRatio ratio

  -- L510: `_emergencyShutdown(bool) internal virtual {}`
  function internal virtual _emergencyShutdown (isAAWithdrawAllowed : Bool) : Unit := do
    pure ()

  -- L227-255: `_updateAccounting() internal virtual returns (bool shutdown)`
  function internal reentrancy_trusted allow_post_interaction_writes virtual _updateAccounting () : Bool := do
    _accrueManagementFee()
    let _lastNAVAA ← getStorage lastNAVAA
    let _lastNAVBB ← getStorage lastNAVBB
    let _lastNAV ← addPanic _lastNAVAA _lastNAVBB
    -- Checkpoints accrue management fees; stopEpoch books the performance fee separately.
    -- getContractValue already excludes both through unclaimedFees.
    let nav ← getContractValue()
    -- L235-241
    let _pendingManagementFees ← getStorage pendingManagementFees
    let _AATranche ← getStorageAddr AATranche
    let _BBTranche ← getStorageAddr BBTranche
    let (_priceAA0, _totalAAGain) ← _virtualPriceAux _AATranche nav _lastNAV _lastNAVAA _pendingManagementFees
    let (_priceBB, _totalBBGain) ← _virtualPriceAux _BBTranche nav _lastNAV _lastNAVBB _pendingManagementFees
    let mut _priceAA := _priceAA0
    let newNAVAA ← addPanic (toInt256 _lastNAVAA) _totalAAGain
    let nextNAVAA := toUint256 newNAVAA
    setStorage lastNAVAA nextNAVAA
    let newNAVBB ← addPanic (toInt256 _lastNAVBB) _totalBBGain
    let nextNAVBB := toUint256 newNAVBB
    setStorage lastNAVBB nextNAVBB
    setStorage pendingManagementFees 0
    -- L249: `(_lastNAVBB != 0 && lastNAVBB == 0) || (_lastNAV != 0 && nav == 0)`
    let mut shutdown := 0
    if (_lastNAVBB != 0 && nextNAVBB == 0) || (_lastNAV != 0 && nav == 0) then
      shutdown := 1
    else
      pure ()
    if shutdown != 0 then
      -- L251-254
      let _skipDefaultCheck ← getStorage skipDefaultCheck
      if _skipDefaultCheck == 0 then
        revert Default()
      else
        pure ()
      if nav == 0 then
        _priceAA := 0
      else
        _updateSplitRatio FULL_ALLOC
      _emergencyShutdown true
    else
      pure ()
    setStorage priceAA _priceAA
    setStorage priceBB _priceBB
    return (shutdown != 0)

  -- L494-501: `_forceUpdateAccounting() internal`
  function internal reentrancy_trusted allow_post_interaction_writes _forceUpdateAccounting () : Unit := do
    let wasSkippingDefaultCheck ← getStorage skipDefaultCheck
    setStorage skipDefaultCheck 1
    let shutdown ← _updateAccounting()
    if shutdown then
      pure ()
    else
      setStorage skipDefaultCheck wasSkippingDefaultCheck

  -- ---------------------------------------------------------------------------
  -- Public methods (source order: L99-110, L191-212)
  -- ---------------------------------------------------------------------------

  -- L224-226: `_depositInStrategy(uint256 _amount) internal`
  function internal reentrancy_trusted _depositInStrategy (_amount : Uint256) : Unit := do
    let _strategy ← getStorageAddr strategy
    let _depositedShares ← _strategyDeposit _strategy _amount

  -- L191-212: `_deposit(uint256 _amount, address _tranche) internal virtual whenNotPaused returns (uint256 _minted)`
  function internal reentrancy_trusted allow_post_interaction_writes virtual _deposit (_amount : Uint256, _tranche : IdleCDOTranche) with whenNotPaused : Uint256 := do
    if _amount == 0 then
      return 0
    else
      pure ()
    _guarded _amount
    let _accountingOk ← _updateAccounting()
    let _token ← getStorageAddr token
    let _preBal ← _contractTokenBalance _token
    let sender ← msgSender
    let self ← contractAddress
    _transferUnderlyingsFrom sender self _amount
    let _postBal ← _contractTokenBalance _token
    let received ← subPanic _postBal _preBal
    let _minted ← _mintSharesAtCurrPrice received sender _tranche
    let ratio ← _getAARatio true
    _updateSplitRatio ratio
    _depositInStrategy _amount
    return _minted

  -- L99-101: `depositAA(uint256 _amount) external`
  function reentrancy_trusted allow_post_interaction_writes depositAA (_amount : Uint256) : Uint256 := do
    let _AATranche ← getStorageAddr AATranche
    let minted ← _deposit _amount _AATranche
    return minted

  -- L107-110: `depositBB(uint256 _amount) external`
  function reentrancy_trusted allow_post_interaction_writes depositBB (_amount : Uint256) : Uint256 := do
    let _isBBDepositEnabled ← getStorage isBBDepositEnabled
    _checkNotAuthorized (_isBBDepositEnabled == 0)
    let _BBTranche ← getStorageAddr BBTranche
    let minted ← _deposit _amount _BBTranche
    return minted

  -- ---------------------------------------------------------------------------
  -- onlyOwner / guardian methods (source order: L444-532)
  -- ---------------------------------------------------------------------------

  -- L444-447: `setBBDepositEnabled(bool _enabled) external`
  function allow_post_interaction_writes setBBDepositEnabled (_enabled : Bool) : Unit := do
    _checkOnlyOwner
    if _enabled then
      setStorage isBBDepositEnabled 1
    else
      setStorage isBBDepositEnabled 0

  -- L450-453: `setIsAYSActive(bool _active) external virtual`
  function allow_post_interaction_writes virtual setIsAYSActive (_active : Bool) : Unit := do
    _checkOnlyOwner
    if _active then
      setStorage isAYSActive 1
    else
      setStorage isAYSActive 0

  -- L461-470: `setFeeParams(address _feeReceiver, uint256 _fee, uint256 _feeSplit, uint256 _managementFee) external`
  function reentrancy_trusted allow_post_interaction_writes setFeeParams (_feeReceiver : Address, _fee : Uint256, _feeSplit : Uint256, _managementFee : Uint256) : Unit := do
    _checkOnlyOwner
    let maxManagementFee ← divPanic MAX_FEE 10
    _checkAmountTooHigh (_fee > MAX_FEE || _feeSplit > FULL_ALLOC || _managementFee > maxManagementFee)
    setStorageAddr feeReceiver _feeReceiver
    _checkIs0 (_feeReceiver == zeroAddress)
    _accrueManagementFee()
    setStorage fee _fee
    setStorage feeSplit _feeSplit
    setStorage managementFee _managementFee

  -- L473-476: `setGuardian(address _guardian) external`
  function allow_post_interaction_writes setGuardian (_guardian : Address) : Unit := do
    _checkOnlyOwner
    setStorageAddr guardian _guardian
    _checkIs0 (_guardian == zeroAddress)

  -- L479-482: `setMinAprSplitAYS(uint256 _aprSplit) external virtual`
  function allow_post_interaction_writes virtual setMinAprSplitAYS (_aprSplit : Uint256) : Unit := do
    _checkOnlyOwner
    setStorage minAprSplitAYS _aprSplit
    _checkAmountTooHigh (_aprSplit > FULL_ALLOC)

  -- L488-491: `updateAccounting() external virtual`
  function reentrancy_trusted allow_post_interaction_writes virtual updateAccounting () : Unit := do
    _checkOnlyOwnerOrGuardian
    _forceUpdateAccounting()

  -- L505-508: `emergencyShutdown() external`
  function allow_post_interaction_writes emergencyShutdown () : Unit := do
    _checkOnlyOwnerOrGuardian
    _emergencyShutdown false

  -- L514: `restoreOperations() external virtual {}`
  function virtual restoreOperations () : Unit := do
    pure ()

  -- L532: `_beforeUnpause() internal view virtual {}`
  function internal virtual _beforeUnpause () : Unit := do
    pure ()

  -- L518-521: `pause() external`
  function allow_post_interaction_writes pause () : Unit := do
    _checkOnlyOwnerOrGuardian
    _pause

  -- L525-529: `unpause() external`
  function allow_post_interaction_writes unpause () : Unit := do
    _checkOnlyOwnerOrGuardian
    _beforeUnpause
    _unpause

  -- L434-435: new IdleCDOTranche at the G29 deferred creation boundary.
  -- kind selects the source AA/BB name prefixes; string metadata (including
  -- _concat at L618-619) is outside the existing token storage projection.
  function internal reentrancy_trusted _deployTranche
      (_deployment : ITrancheDeployment, kind : Uint256) : Address := do
    let deployed ← _deployment.deploy kind
    return deployed

  -- L573-575: SafeERC20.safeIncreaseAllowance(spender, type(uint256).max).
  -- SafeERC20Upgradeable L60-65: checked sum of current allowance + value,
  -- approve, then require the boolean result (standard ERC20, A2).
  function internal reentrancy_trusted allow_post_interaction_writes _allowUnlimitedSpend
      (_token : IDeploymentERC20, _spender : Address) : Unit := do
    let self ← contractAddress
    let current ← _token.allowance self _spender
    let increased ← addPanic current DEPLOY_MAX_UINT256
    let ok ← _token.approve _spender increased
    require ok "SafeERC20: ERC20 operation did not succeed"

  -- L89: initialization extension hook; the epoch variant overrides it.
  function internal virtual _additionalInit () : Unit := do
    pure ()

  -- L44-86: fresh proxy initializer. Parent initialization bodies are
  -- inlined in source order because they were previously omitted.
  function reentrancy_trusted allow_post_interaction_writes virtual «initialize»
      (_limit : Uint256, _guardedToken : IDeploymentDecimals,
       _governanceFund : Address, _owner : Address, unused_ : Address,
       _strategy : IIdleCDOStrategy, _trancheAPRSplitRatio : Uint256) : Unit := do
    let version ← getStorage _initialized
    require (version == 0) "Initializable: contract is already initialized"
    setStorage _initialized 1
    setStorage _initializing 1
    -- L53-55
    let previousToken ← getStorageAddr token
    if previousToken != zeroAddress then
      revert AlreadyInitialized()
    else
      pure ()
    _checkIs0 (_strategy == zeroAddress || _guardedToken == zeroAddress)
    _checkAmountTooHigh (_trancheAPRSplitRatio > FULL_ALLOC)
    -- L57-59: Pausable / GuardedLaunch parent init.
    setStorage _paused 0
    _checkIs0 (_governanceFund == zeroAddress || _owner == zeroAddress)
    let sender ← msgSender
    _transferOwnership sender
    setStorage _status 1
    setStorage limit _limit
    setStorageAddr governanceRecoveryFund _governanceFund
    transferOwnership _owner
    -- L61-67: strategy token and fresh tranches; G29 metadata projection.
    let shareToken ← _strategy.strategyToken
    let self ← contractAddress
    let aa ← _deployTranche self 0
    setStorageAddr AATranche aa
    let bb ← _deployTranche self 1
    setStorageAddr BBTranche bb
    -- L69-76
    setStorageAddr token _guardedToken
    setStorageAddr strategy _strategy
    setStorageAddr strategyToken shareToken
    setStorage trancheAPRSplitRatio _trancheAPRSplitRatio
    let decimals_ ← _guardedToken.decimals
    require (decimals_ < 78) "Panic(0x11)"
    let unit := pow 10 decimals_
    setStorage oneToken unit
    setStorage priceAA unit
    setStorage priceBB unit
    -- L79-85
    _allowUnlimitedSpend _guardedToken _strategy
    _allowUnlimitedSpend shareToken _strategy
    setStorageAddr guardian _owner
    setStorage isAYSActive 1
    setStorage minAprSplitAYS AA_RATIO_LIM_DOWN
    let now ← blockTimestamp
    setStorage latestHarvestBlock now
    -- L86: dispatches the epoch-variant override in the generated child.
    _additionalInit()
    setStorage _initializing 0
    emit "Initialized" [INITIAL_VERSION]

end ParetoCreditVault.Audit.Verity.Source.Cdo
