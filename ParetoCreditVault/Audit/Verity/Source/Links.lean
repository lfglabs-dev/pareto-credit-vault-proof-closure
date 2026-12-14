import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant
import ParetoCreditVault.Audit.Verity.Source.LinksToken

/-!
Faithful link responder for the Pareto deployment (Verity PR #2441 G15
`deferred` bindings; mutable links `withLinks` of Verity PR #2458, pinned at
the integration commit 6171e73a).

Two bindings of the source model are `deferred`, i.e. answered by the
`ExecutableCallContext` threaded through the generated bodies instead of a
fixed callee:

* the strategy's `idleCDODeferred : IIdleCDOEpochVariant := deferred`
  (`Strategy/IdleCreditVault.lean`): the strategy reads the CDO, which itself
  binds the strategy (cyclic pair);
* `GuardedLaunchUpgradable`'s `erc20Deferred : IERC20Upgradeable := deferred`
  (`Cdo/GuardedLaunchUpgradable.lean`): `_erc20BalanceOf` /
  `_contractTokenBalance` are called both on the underlying `token` and on
  `strategyToken` (the strategy's own ERC-20), so the callee depends on the
  target address (VERITY-GAP G25: a named binding dispatches by interface).

`paretoLinks cdo strategy token` answers every call site of those two
interfaces by running the REAL generated body of the target
(`AdversaryModel.withLinks`): static sites in a view hop
(`Contract.hopCallView` at the call-site target, so the callee reads its own
namespaced storage, G24), state-changing sites in a committing hop
(`Contract.hopCall`; a reverting body makes the typed call revert and rolls
the caller back):

| call site name                       | target     | answered by |
|--------------------------------------|------------|-------------|
| `IIdleCDOEpochVariant.<field>` (12)   | `cdo`      | the CDO's typed storage read of that public field (`getStorage IdleCDOEpochVariant.<field>`); the three `bool` fields (`isEpochRunning`, `isInterestMinted`, `defaulted`, 0/1 words, G4) are ABI-encoded as `1`/`0` |
| `IIdleCDOEpochVariant.getContractValue` | `cdo`    | the generated `IdleCDOEpochVariant.getContractValue`, itself run with `paretoTokenCtx` (below) |
| `IERC20Upgradeable.balanceOf(a)`      | `token`    | `Tokens.ERC20.balanceOf a` (underlying, standard ERC-20, A2) |
| `IERC20Upgradeable.balanceOf(a)`      | `strategy` | `Strategy.IdleCreditVault.balanceOf a` (strategy token = the strategy, `ERC20Upgradeable` layout) |
| `IERC20Upgradeable.transfer(to, v)`   | `token`    | `Tokens.ERC20.transfer to v` (mutable hop) |
| `IERC20Upgradeable.transfer(to, v)`   | `strategy` | `Strategy.IdleCreditVault.transfer to v` (mutable hop) |

These rows cover every deferred call site of the source model: the strategy
calls only the thirteen CDO views, the CDO chain calls `balanceOf` (contract
value) and `transfer` (owner rescue `transferToken`, A4) on
`IERC20Upgradeable`. A site outside the table (another name, or a target that
is none of the three deployment addresses, e.g. `transferToken` on an
arbitrary token) falls back to `AdversaryModel.stub`: that is the adversary
for unknown contracts, not a stub of a modeled one.

Two-level definition. `getContractValue` takes the call context (its two
balance reads are deferred `IERC20Upgradeable.balanceOf` sites). It is
instantiated with `paretoTokenCtx strategy token`, the responder restricted to
the two ERC-20 rows. That is not a truncation: the balance reads inside
`getContractValue` target `strategyToken` / `token`, which never call back into
the CDO, and on the name `"IERC20Upgradeable.balanceOf"` the two responders
coincide (`paretoLinks_erc20`, by `rfl`), so the nested call observes exactly
what `paretoCtx` would answer.

Deployment hypotheses used by the fidelity lemmas: the three addresses are
pairwise distinct (`token ≠ strategy` for the dispatch; the executing contract
differs from the hop target, the `hopCallView_of_ne` case).

Tranche calls through `_tranche` parameters (`IdleCDOTranche.mint` / `burn` /
`totalSupply`) are no longer a residual: since Verity PR #2458 they are bound
calls dispatched at the runtime target (`Contract.hopCall _tranche
(Tokens.IdleCDOTranche.mint ..)`, see `Source/Fidelity.lean`), so they need no
responder.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Links

open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Verity.Source

/-- The CDO rows: every `IIdleCDOEpochVariant` method the strategy calls. -/
def cdoLinks (cdo strategy token : Address) : LinkTable
  | "IIdleCDOEpochVariant.isEpochRunning", t =>
      if t = cdo then some (boolFieldLink Cdo.IdleCDOEpochVariant.isEpochRunning) else none
  | "IIdleCDOEpochVariant.epochEndDate", t =>
      if t = cdo then some (wordFieldLink Cdo.IdleCDOEpochVariant.epochEndDate) else none
  | "IIdleCDOEpochVariant.expectedEpochInterest", t =>
      if t = cdo then some (wordFieldLink Cdo.IdleCDOEpochVariant.expectedEpochInterest) else none
  | "IIdleCDOEpochVariant.pendingWithdrawFees", t =>
      if t = cdo then some (wordFieldLink Cdo.IdleCDOEpochVariant.pendingWithdrawFees) else none
  | "IIdleCDOEpochVariant.fee", t =>
      if t = cdo then some (wordFieldLink Cdo.IdleCDOEpochVariant.fee) else none
  | "IIdleCDOEpochVariant.isInterestMinted", t =>
      if t = cdo then some (boolFieldLink Cdo.IdleCDOEpochVariant.isInterestMinted) else none
  | "IIdleCDOEpochVariant.getContractValue", t =>
      if t = cdo then
        some (viewLinkWord
          (Cdo.IdleCDOEpochVariant.getContractValue (paretoTokenCtx strategy token)))
      else none
  | "IIdleCDOEpochVariant.lastNAVAA", t =>
      if t = cdo then some (wordFieldLink Cdo.IdleCDOEpochVariant.lastNAVAA) else none
  | "IIdleCDOEpochVariant.lastNAVBB", t =>
      if t = cdo then some (wordFieldLink Cdo.IdleCDOEpochVariant.lastNAVBB) else none
  | "IIdleCDOEpochVariant.trancheAPRSplitRatio", t =>
      if t = cdo then some (wordFieldLink Cdo.IdleCDOEpochVariant.trancheAPRSplitRatio) else none
  | "IIdleCDOEpochVariant.defaulted", t =>
      if t = cdo then some (boolFieldLink Cdo.IdleCDOEpochVariant.defaulted) else none
  | "IIdleCDOEpochVariant.unclaimedFees", t =>
      if t = cdo then some (wordFieldLink Cdo.IdleCDOEpochVariant.unclaimedFees) else none
  | "IIdleCDOEpochVariant.openingUnclaimedFees", t =>
      if t = cdo then some (wordFieldLink Cdo.IdleCDOEpochVariant.openingUnclaimedFees) else none
  | _, _ => none

/-- The full Pareto responder: CDO rows, then ERC-20 rows. -/
def paretoLinks (cdo strategy token : Address) : LinkTable := fun name t =>
  match cdoLinks cdo strategy token name t with
  | some body => some body
  | none => tokenLinks strategy token name t

/-- The faithful executable call context of the Pareto deployment. -/
def paretoCtx (cdo strategy token : Address) : ExecutableCallContext :=
  ExecutableCallContext.stub.withLinks (paretoLinks cdo strategy token)

/-- `paretoCtx` for a state in which the CDO executes: the CDO is
`thisAddress`, the strategy token and the underlying are read from the CDO's
own `strategyToken` (213) and `token` (207) address slots. -/
def paretoCtxAtCdo (s : ContractState) : ExecutableCallContext :=
  paretoCtx s.thisAddress (s.readAddrSlot Cdo.IdleCDOEpochVariant.strategyToken.slot)
    (s.readAddrSlot Cdo.IdleCDOEpochVariant.token.slot)

/-- `paretoCtx` for a state in which the strategy executes: the CDO is read
from the strategy's `idleCDO` (205) slot, the strategy is `thisAddress`, the
underlying from its `token` (201) slot. -/
def paretoCtxAtStrategy (s : ContractState) : ExecutableCallContext :=
  paretoCtx (s.readAddrSlot Strategy.IdleCreditVault.idleCDO.slot) s.thisAddress
    (s.readAddrSlot Strategy.IdleCreditVault.token.slot)

/-! ### Responder facts -/

/-- On the ERC-20 balance name the full responder is the ERC-20 responder,
so the nested `getContractValue` (run with `paretoTokenCtx`) sees exactly the
answers `paretoCtx` gives. -/
theorem paretoLinks_erc20 (cdo strategy token t : Address) :
    paretoLinks cdo strategy token "IERC20Upgradeable.balanceOf" t =
      tokenLinks strategy token "IERC20Upgradeable.balanceOf" t := rfl

theorem paretoLinks_isEpochRunning (cdo strategy token : Address) :
    paretoLinks cdo strategy token "IIdleCDOEpochVariant.isEpochRunning" cdo =
      some (boolFieldLink Cdo.IdleCDOEpochVariant.isEpochRunning) := by
  simp [paretoLinks, cdoLinks]

theorem paretoLinks_expectedEpochInterest (cdo strategy token : Address) :
    paretoLinks cdo strategy token "IIdleCDOEpochVariant.expectedEpochInterest" cdo =
      some (wordFieldLink Cdo.IdleCDOEpochVariant.expectedEpochInterest) := by
  simp [paretoLinks, cdoLinks]

theorem paretoLinks_unclaimedFees (cdo strategy token : Address) :
    paretoLinks cdo strategy token "IIdleCDOEpochVariant.unclaimedFees" cdo =
      some (wordFieldLink Cdo.IdleCDOEpochVariant.unclaimedFees) := by
  simp [paretoLinks, cdoLinks]

theorem paretoLinks_openingUnclaimedFees (cdo strategy token : Address) :
    paretoLinks cdo strategy token "IIdleCDOEpochVariant.openingUnclaimedFees" cdo =
      some (wordFieldLink Cdo.IdleCDOEpochVariant.openingUnclaimedFees) := by
  simp [paretoLinks, cdoLinks]

theorem paretoLinks_getContractValue (cdo strategy token : Address) :
    paretoLinks cdo strategy token "IIdleCDOEpochVariant.getContractValue" cdo =
      some (viewLinkWord
        (Cdo.IdleCDOEpochVariant.getContractValue (paretoTokenCtx strategy token))) := by
  simp [paretoLinks, cdoLinks]

theorem paretoLinks_balanceOf_token (cdo strategy token : Address) :
    paretoLinks cdo strategy token "IERC20Upgradeable.balanceOf" token =
      some (addrArgLink Tokens.ERC20.balanceOf) := by
  simp [paretoLinks, cdoLinks, tokenLinks]

theorem paretoLinks_balanceOf_strategy (cdo strategy token : Address) (h : strategy ≠ token) :
    paretoLinks cdo strategy token "IERC20Upgradeable.balanceOf" strategy =
      some (addrArgLink Strategy.IdleCreditVault.balanceOf) := by
  simp [paretoLinks, cdoLinks, tokenLinks, h]

theorem paretoLinks_transfer_token (cdo strategy token : Address) :
    paretoLinks cdo strategy token "IERC20Upgradeable.transfer" token =
      some (addrWordBoolLink Tokens.ERC20.transfer) := by
  simp [paretoLinks, cdoLinks, tokenLinks]

theorem paretoLinks_transfer_strategy (cdo strategy token : Address) (h : strategy ≠ token) :
    paretoLinks cdo strategy token "IERC20Upgradeable.transfer" strategy =
      some (addrWordBoolLink Strategy.IdleCreditVault.transfer) := by
  simp [paretoLinks, cdoLinks, tokenLinks, h]

end ParetoCreditVault.Audit.Verity.Source.Links
