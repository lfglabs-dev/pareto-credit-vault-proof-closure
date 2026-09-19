import ParetoCreditVault.Audit.Verity.Source.Strategy.ContextUpgradeable

/-!
Source: `@openzeppelin/contracts-upgradeable/token/ERC20/ERC20Upgradeable.sol` (4.9.6).
Strategy chain layout (`IdleCreditVault`): `_balances` slot 101, `_allowances`
slot 102, `_totalSupply` slot 103, `_name` slot 104, `_symbol` slot 105,
`uint256[45] __gap` slots 106..150.

Deviations recorded in `audit/source-map.yaml`:
* `string _name` / `_symbol` and the `name()` / `symbol()` getters are omitted:
  Verity has no string storage fields. Slots 104/105 stay unused.
* Solidity parameter names `from` / `to` are Lean/Verity keywords and are
  spelled `sender_` / `recipient` (same positions and meaning).
* `unchecked` blocks use the wrapping `add` / `sub` word operations; checked
  statements use `addPanic` / `subPanic`.
* `decimals()` returns `uint8`; `IdleCreditVault` overrides it.
* Internal uses of `allowance(owner, spender)` are inlined as the mapping read
  because Verity reserves `allowance`/`balanceOf`/`totalSupply` as ERC-20
  helper forms (VERITY-GAP).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Strategy

open _root_.Verity hiding pure bind
open _root_.Verity.EVM.Uint256
open _root_.Verity.Stdlib.Math
open Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber

verity_contract ERC20Upgradeable is ContextUpgradeable where
  storage
    _balances : Address → Uint256 := slot 101
    _allowances : Address → Address → Uint256 := slot 102
    _totalSupply : Uint256 := slot 103

  event_defs
    event Transfer(@indexed sender_ : Address, @indexed recipient : Address, value : Uint256)
    event Approval(@indexed owner_ : Address, @indexed spender : Address, value : Uint256)

  constants
    -- `type(uint256).max`
    MAX_UINT256 : Uint256 := 115792089237316195423570985008687907853269984665640564039457584007913129639935

  function internal virtual _beforeTokenTransfer (sender_ : Address, recipient : Address, amount : Uint256) : Unit := do
    pure ()

  function internal virtual _afterTokenTransfer (sender_ : Address, recipient : Address, amount : Uint256) : Unit := do
    pure ()

  -- L?? `decimals() public view virtual override returns (uint8)`
  function internal virtual _approve (owner_ : Address, spender : Address, amount : Uint256) : Unit := do
    require (owner_ != zeroAddress) "ERC20: approve from the zero address"
    require (spender != zeroAddress) "ERC20: approve to the zero address"
    setMapping2 _allowances owner_ spender amount
    emit "Approval" [owner_, spender, amount]

  function internal virtual _spendAllowance (owner_ : Address, spender : Address, amount : Uint256) : Unit := do
    -- Solidity: `allowance(owner, spender)`; inlined mapping read because the
    -- DSL reserves `allowance`/`balanceOf`/`totalSupply` as ERC-20 helper forms
    -- for external tokens (VERITY-GAP: cannot call own `allowance()`).
    let currentAllowance ← getMapping2 _allowances owner_ spender
    if currentAllowance != MAX_UINT256 then
      require (currentAllowance >= amount) "ERC20: insufficient allowance"
      _approve owner_ spender (sub currentAllowance amount)
    else
      pure ()

  function allow_post_interaction_writes internal virtual _transfer (sender_ : Address, recipient : Address, amount : Uint256) : Unit := do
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

  function allow_post_interaction_writes internal virtual _mint (account : Address, amount : Uint256) : Unit := do
    require (account != zeroAddress) "ERC20: mint to the zero address"
    _beforeTokenTransfer zeroAddress account amount
    let supply ← getStorage _totalSupply
    let newSupply ← addPanic supply amount
    setStorage _totalSupply newSupply
    let bal ← getMapping _balances account
    setMapping _balances account (add bal amount)
    emit "Transfer" [zeroAddress, account, amount]
    _afterTokenTransfer zeroAddress account amount

  function allow_post_interaction_writes internal virtual _burn (account : Address, amount : Uint256) : Unit := do
    require (account != zeroAddress) "ERC20: burn from the zero address"
    _beforeTokenTransfer account zeroAddress amount
    let accountBalance ← getMapping _balances account
    require (accountBalance >= amount) "ERC20: burn amount exceeds balance"
    setMapping _balances account (sub accountBalance amount)
    let supply ← getStorage _totalSupply
    setStorage _totalSupply (sub supply amount)
    emit "Transfer" [account, zeroAddress, amount]
    _afterTokenTransfer account zeroAddress amount

  function view virtual decimals () : Uint8 := do
    return 18

  function view totalSupply () : Uint256 := do
    let s ← getStorage _totalSupply
    return s

  function view balanceOf (account : Address) : Uint256 := do
    let b ← getMapping _balances account
    return b

  function view allowance (owner_ : Address, spender : Address) : Uint256 := do
    let a ← getMapping2 _allowances owner_ spender
    return a

  function allow_post_interaction_writes transfer (recipient : Address, amount : Uint256) : Bool := do
    let owner_ ← _msgSender
    _transfer owner_ recipient amount
    return true

  function allow_post_interaction_writes approve (spender : Address, amount : Uint256) : Bool := do
    let owner_ ← _msgSender
    _approve owner_ spender amount
    return true

  function allow_post_interaction_writes transferFrom (sender_ : Address, recipient : Address, amount : Uint256) : Bool := do
    let spender ← _msgSender
    _spendAllowance sender_ spender amount
    _transfer sender_ recipient amount
    return true

  function allow_post_interaction_writes increaseAllowance (spender : Address, addedValue : Uint256) : Bool := do
    let owner_ ← _msgSender
    let current ← getMapping2 _allowances owner_ spender
    let next ← addPanic current addedValue
    _approve owner_ spender next
    return true

  function allow_post_interaction_writes decreaseAllowance (spender : Address, subtractedValue : Uint256) : Bool := do
    let owner_ ← _msgSender
    let currentAllowance ← getMapping2 _allowances owner_ spender
    require (currentAllowance >= subtractedValue) "ERC20: decreased allowance below zero"
    _approve owner_ spender (sub currentAllowance subtractedValue)
    return true

end ParetoCreditVault.Audit.Verity.Source.Strategy
