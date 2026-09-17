import ParetoCreditVault.Audit.Verity.World

/-!
In-world ERC-20 summaries for underlying, strategy, and tranche tokens.
Balances, allowances, supplies and Transfer/Approval logs live in the same
`ContractState` as CDO/strategy storage. Failed transfers restore the world
because they revert the Contract monad.
-/
namespace ParetoCreditVault.Audit.Verity.Tokens
open _root_.Verity
open ParetoCreditVault.Audit.Common
open ParetoCreditVault.Audit.Verity.World
open ParetoCreditVault.Audit.Common.Arithmetic

def balanceOf (token : TokenId) (account : Address) : Contract Uint256 :=
  getMapping ⟨tokenBalanceSlot token⟩ account

def totalSupply (token : TokenId) : Contract Uint256 :=
  getStorage ⟨tokenSupplySlot token⟩

def allowance (token : TokenId) (owner spender : Address) : Contract Uint256 :=
  getMapping2 ⟨tokenAllowanceSlot token⟩ owner spender

def emitTransfer (fromAddr toAddr : Address) (amount : Uint256) : Contract Unit :=
  emitEvent "Transfer" [amount] [addressToWord fromAddr, addressToWord toAddr]

def emitApproval (owner spender : Address) (amount : Uint256) : Contract Unit :=
  emitEvent "Approval" [amount] [addressToWord owner, addressToWord spender]

def _approve (token : TokenId) (owner spender : Address) (amount : Uint256) : Contract Unit := do
  require (owner ≠ zeroAddress) erc20ApproveFromZero
  require (spender ≠ zeroAddress) erc20ApproveToZero
  setMapping2 ⟨tokenAllowanceSlot token⟩ owner spender amount
  emitApproval owner spender amount

def _spendAllowance (token : TokenId) (owner spender : Address) (amount : Uint256) : Contract Unit := do
  let current ← allowance token owner spender
  if current ≠ uint256Max then do
    require (amount.val ≤ current.val) erc20InsufficientAllowance
    let remaining ← sub current amount
    _approve token owner spender remaining

def _transfer (token : TokenId) (fromAddr toAddr : Address) (amount : Uint256) : Contract Unit := do
  require (fromAddr ≠ zeroAddress) erc20FromZero
  require (toAddr ≠ zeroAddress) erc20ToZero
  let fromBal ← balanceOf token fromAddr
  require (amount.val ≤ fromBal.val) erc20ExceedsBalance
  let newFrom ← sub fromBal amount
  setMapping ⟨tokenBalanceSlot token⟩ fromAddr newFrom
  let toBal ← balanceOf token toAddr
  let newTo ← add toBal amount
  setMapping ⟨tokenBalanceSlot token⟩ toAddr newTo
  emitTransfer fromAddr toAddr amount

def _mint (token : TokenId) (account : Address) (amount : Uint256) : Contract Unit := do
  require (account ≠ zeroAddress) erc20MintZero
  let supply ← totalSupply token
  let newSupply ← add supply amount
  setStorage ⟨tokenSupplySlot token⟩ newSupply
  let bal ← balanceOf token account
  let newBal ← add bal amount
  setMapping ⟨tokenBalanceSlot token⟩ account newBal
  emitTransfer zeroAddress account amount

def _burn (token : TokenId) (account : Address) (amount : Uint256) : Contract Unit := do
  require (account ≠ zeroAddress) erc20BurnZero
  let bal ← balanceOf token account
  require (amount.val ≤ bal.val) erc20BurnExceeds
  let newBal ← sub bal amount
  setMapping ⟨tokenBalanceSlot token⟩ account newBal
  let supply ← totalSupply token
  let newSupply ← sub supply amount
  setStorage ⟨tokenSupplySlot token⟩ newSupply
  emitTransfer account zeroAddress amount

def transfer (token : TokenId) (toAddr : Address) (amount : Uint256) : Contract Bool := do
  let owner ← msgSender
  _transfer token owner toAddr amount
  Pure.pure true

def transferFrom (token : TokenId) (fromAddr toAddr : Address) (amount : Uint256) : Contract Bool := do
  let spender ← msgSender
  _spendAllowance token fromAddr spender amount
  _transfer token fromAddr toAddr amount
  Pure.pure true

def approve (token : TokenId) (spender : Address) (amount : Uint256) : Contract Bool := do
  let owner ← msgSender
  _approve token owner spender amount
  Pure.pure true

/-- `safeTransfer` moves the calling contract's balance, not `msg.sender`'s. -/
def safeTransfer (token : TokenId) (toAddr : Address) (amount : Uint256) : Contract Unit := do
  let this ← contractAddress
  _transfer token this toAddr amount

/-- `safeTransferFrom` spends allowance granted to the calling contract. -/
def safeTransferFrom (token : TokenId) (fromAddr toAddr : Address) (amount : Uint256) : Contract Unit := do
  let this ← contractAddress
  _spendAllowance token fromAddr this amount
  _transfer token fromAddr toAddr amount

end ParetoCreditVault.Audit.Verity.Tokens
