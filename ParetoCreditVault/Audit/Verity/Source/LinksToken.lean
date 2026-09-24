import ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault
import ParetoCreditVault.Audit.Verity.Source.Tokens.ERC20

/-!
ERC-20 half of the faithful link responder (`Source/Links.lean`), split out
so that CDO-side witnesses (`Price1`) do not depend on the epoch-variant
module: `IERC20Upgradeable.balanceOf` at the underlying `token` runs the
ERC-20 model, at the strategy token the strategy's own
`ERC20Upgradeable.balanceOf`, each in a view hop at the call-site target
(G24 namespaced storage). See `Source/Links.lean` for the full table.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Links

open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Verity.Source

/-- The type of a link table (`AdversaryModel.withViewLinks`). -/
abbrev LinkTable := String → Address → Option (List Uint256 → Contract (List Uint256))

/-- A single-`address`-argument view body as a link: ABI-decode the one
calldata word as an address (the executable encoding of an `Address` argument
is `[a.toNat]`), run the body, return its word. Malformed calldata reverts, as
ABI decoding does. -/
def addrArgLink (body : Address → Contract Uint256) : List Uint256 → Contract (List Uint256)
  | [w] => viewLinkWord (body (Verity.Core.Address.ofNat w.val)) [w]
  | _ => fun s => ContractResult.revert "abi decode" s

/-- A `bool` public getter over a 0/1 storage word (G4): the ABI return word is
`1` for `true` and `0` for `false`. -/
def boolFieldLink (field : StorageSlot Uint256) : List Uint256 → Contract (List Uint256) :=
  viewLinkWord (Verity.bind (getStorage field) fun w =>
    Verity.pure (if w != 0 then (1 : Uint256) else 0))

/-- A `uint256` public getter: the typed storage read of the field. -/
def wordFieldLink (field : StorageSlot Uint256) : List Uint256 → Contract (List Uint256) :=
  viewLinkWord (getStorage field)

/-- ERC-20 rows: `IERC20Upgradeable.balanceOf` at the underlying `token` runs
the ERC-20 model, at `strategy` (the strategy token) the strategy's own
`ERC20Upgradeable.balanceOf`. -/
def tokenLinks (strategy token : Address) : LinkTable
  | "IERC20Upgradeable.balanceOf", t =>
      if t = token then some (addrArgLink Tokens.ERC20.balanceOf)
      else if t = strategy then some (addrArgLink Strategy.IdleCreditVault.balanceOf)
      else none
  | _, _ => none

/-- The ERC-20-only context used to instantiate the CDO's context-taking
`getContractValue` inside the CDO rows. -/
def paretoTokenCtx (strategy token : Address) : ExecutableCallContext :=
  ExecutableCallContext.stub.withViewLinks (tokenLinks strategy token)

/-- Write one storage word at an arbitrary key. Concrete states use it for the
namespaced channels of contracts that are not executing
(`.scoped c (.addr n)`, `.scoped c (.map n k)`; scalar slots of other
contracts use `ContractState.writeContractSlot`). -/
def writeKey (s : ContractState) (k : StorageKey) (v : Uint256) : ContractState :=
  s.withStorageWords fun key => if key = k then v else s.storageWords key

/-- An address stored in another contract's namespaced address slot. -/
def writeScopedAddr (s : ContractState) (c : Address) (n : Nat) (a : Address) : ContractState :=
  writeKey s (.scoped c.toNat (.addr n)) (addressToWord a)

end ParetoCreditVault.Audit.Verity.Source.Links
