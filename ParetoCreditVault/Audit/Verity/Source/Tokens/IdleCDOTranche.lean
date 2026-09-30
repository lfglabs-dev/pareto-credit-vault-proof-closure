import ParetoCreditVault.Audit.Verity.Source.Tokens.ERC20

/-!
Source: `contracts/IdleCDOTranche.sol` (idle-tranches 54502d1), lines 7-41.
Solidity: `contract IdleCDOTranche is ERC20`. Layout: ERC-20 slots 0..4, then
`address minter` at slot 5. The constructor takes the token name and symbol
(strings, not representable) and records `minter = msg.sender`; it is
translated without the string parameters.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Tokens

open _root_.Verity hiding pure bind
open _root_.Verity.EVM.Uint256
open _root_.Verity.Stdlib.Math
open Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber

verity_contract IdleCDOTranche is ERC20 where
  storage
    minter : Address := slot 5

  constants
    MIN_LIQUIDITY : Uint256 := 1000
    -- `address(1)`, the sink of the burned first-deposit liquidity
    LIQUIDITY_SINK : Address := 1

  -- L16-22: constructor delegates to its extracted generated body.
  constructor () := do
    _constructor()

  -- L16-22: extracted constructor body (name/symbol strings omitted).
  -- G29: the pin does not emit an executable constructor def for an ordinary
  -- verity_contract. This DSL helper exposes the same generated body for
  -- the deferred creation responder; it is not an on-chain public method.
  function internal _constructor () : Unit := do
    let sender ← msgSender
    setStorageAddr minter sender

  -- L26-34: `mint(address account, uint256 amount) external`
  function allow_post_interaction_writes mint (account : Address, amount : Uint256) : Unit := do
    let sender ← msgSender
    let _minter ← getStorageAddr minter
    require (sender == _minter) "6"
    let supply ← getStorage _totalSupply
    let mut amount_ := amount
    if supply == 0 then
      _mint LIQUIDITY_SINK MIN_LIQUIDITY
      let rest ← subPanic amount_ MIN_LIQUIDITY
      amount_ := rest
    else
      pure ()
    _mint account amount_

  -- L38-41: `burn(address account, uint256 amount) external`
  function burn (account : Address, amount : Uint256) : Unit := do
    let sender ← msgSender
    let _minter ← getStorageAddr minter
    require (sender == _minter) "6"
    _burn account amount

end ParetoCreditVault.Audit.Verity.Source.Tokens
