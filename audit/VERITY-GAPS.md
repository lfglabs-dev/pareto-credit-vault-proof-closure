# Verity gaps exposed by the Pareto `verity_contract` translation

Review of Verity PR #2413 (merged as `c907fef0`) and #2414 by use: every place
where the pinned Pareto sources could not be expressed cleanly. Each row is
either a small fix PR (`PR`) or an issue with a minimal repro (`ISSUE`). Sources
under `ParetoCreditVault/Audit/Verity/Source/` mark the workaround with
`VERITY-GAP` comments that name the gap id.

Legend: **blocking** = the translation cannot build without a workaround;
**fidelity** = builds, but the model deviates from the Solidity text or layout;
**proof** = builds and is faithful, but the generated definitions are
proof-hostile.

| id | kind | severity | gap | workaround in the closure sources | Verity action |
|----|------|----------|-----|-----------------------------------|---------------|
| G1 | executable semantics | proof (central) | `linked_contracts` bindings are parsed and validated but never consumed: a bound call still elaborates to the adversary-oracle `externalStaticCallContractWordsTo`/`externalCallEffectWordsTo` stub (`#print ModeledCaller.record`). The callee body is never executed; `hopContract` exists but no generated code uses it. Feature 2 of `docs/PARETO_MODEL_SUPPORT.md` is not realized in the executable plane. | none possible inside `verity_contract`; the hand-written combined-world model stays for cross-contract lemmas | ISSUE (design-level: executable multi-contract world) |
| G2 | executable semantics | proof | `getMappingN`/`setMappingN`/`structMember`/`setStructMember`/`structMember2`/`setStructMember2` are `pure 0` / `pure ()` stubs in `Contracts/Common.lean`: nested mappings and struct mappings have no executable state (`apr0Users`, `withdrawsRequestsByEpoch`, `instantWithdrawsRequestsByEpoch`). | declarations kept faithful; claim paths are executable no-ops for those fields | ISSUE (executable semantics for hashed storage shapes) |
| G3 | syntax | blocking | `selfCall f` takes no arguments and cannot hop into a function with external calls (`Contract.selfCall f` is ill-typed when `f` takes the call context), so `try this.sendFundsToBorrower(x)` is not expressible. | `tryCall (selfCall f(x))` from the fix PR | PR `fix/pareto-selfcall-args` |
| G4 | storage | fidelity | `Bool` storage fields are rejected ("use Uint256 (0/1) encoding") and only narrow `UintN`/`Uint16` fields pack; `Uint8` is rejected for storage. Packed `bool`/`address` slots (0, 211, 225, 232, 286, 296, 301) cannot be declared at their byte offsets. | 0/1 words; offset-0 member keeps the physical slot, other members use logical slot `1000000 + slot*1000 + offset` | ISSUE (bool/uint8 packing) |
| G5 | storage | fidelity | Interface-typed storage fields (`strategy : IStrategy := slot n`) are rejected although the design note says a binding name "may also match an interface-typed storage field"; there is no cast from an address local to an interface, so a method can only be called on interface-typed *parameters*. | thin internal wrappers with interface-typed parameters (`_strategyGetApr`, ...) | ISSUE + candidate PR |
| G6 | inheritance | fidelity | An `override` body is elaborated at the parent's position, so it cannot reference helpers declared by the child (`getContractValue`, `_deposit`, `updateAccounting`). There is no `super`. | child helpers and `super._deposit` inlined into the overrides; `_erc20BalanceOf` hoisted to `GuardedLaunchUpgradable` | ISSUE |
| G7 | inheritance | fidelity | Parent storage slots are absolute, so one `OwnableUpgradeable` cannot serve both chains (`_owner` is slot 101 in the CDO chain, 51 in the strategy chain); Solidity diamonds (`Initializable`/`ContextUpgradeable` reached twice) are rejected. | duplicated OZ parents per chain in `Source/Cdo` and `Source/Strategy`; `ContextUpgradeable` attached to one parent per chain | ISSUE |
| G8 | statements | fidelity | `if` without `else` is rejected ("unsupported do element"). | `else pure ()` everywhere | PR candidate (desugar) |
| G9 | expressions | fidelity | Pure `if` expressions (ternaries) only support word comparisons on `Uint256`; `Int256` branches/comparisons, `Bool` locals, `&&`/`\|\|` in the condition and `!b` / `b == false` on `Bool` values are rejected. | statement-level `if`/`else` with `let mut`; word comparisons | ISSUE |
| G10 | statements | fidelity | `let mut x ← e` and `x ← e` (monadic rebind of a mutable) are rejected; `let mut x : T := v` is rejected. | `let t ← e; x := t`; `let mut x := toInt256 0` | PR candidate |
| G11 | proof automation | fidelity | The auto-generated `_view_frame` theorem fails ("unsolved goals") whenever a `view` body transitively contains `require`/`revert` or an external static call, so the `view` marker cannot be kept on most Solidity views. | `view` dropped (kept in comments) | PR candidate (`split` on `require`/`if`, static-call frame lemma) |
| G12 | statements | fidelity | `emit` and typed interface calls in the executable plane need `open Contracts`, which makes `Int256`, `toInt256`, `toUint256`, `contractAddress`, `blockTimestamp`, `blockNumber` ambiguous with `Verity.*`. | `open Contracts hiding ...` in every source file | ISSUE (namespace hygiene) |
| G13 | functions | fidelity | Forward references between functions are rejected in the executable plane (Lean `def` order), so functions must be ordered callee-first. | reordered; `-- Lnn` comments keep the source line | ISSUE |
| G14 | interfaces | fidelity | Typed interface calls support one return value; `prepareStopEpochWithApr0` and `previewLossAdjustedWithdrawFunds` return two. | `linked_externals` name-keyed calls with tuple binding | ISSUE |
| G15 | interfaces | fidelity | `linked_contracts` bindings cannot be cyclic (callee must be declared first), so the strategy cannot bind the CDO while the CDO binds the strategy. | CDO binds the strategy/tokens; strategy uses unbound interfaces | ISSUE (same design as G1) |
| G16 | naming | fidelity | `from`, `to`, `this`, `partial` (Lean keywords / anonymous `have`) cannot be parameter or local names; `allowance`/`balanceOf`/`totalSupply` are reserved ERC-20 helper forms and cannot be called as own functions. | renamed (`sender_`, `recipient`, `self`), reads inlined | ISSUE (diagnostics) |
| G17 | storage | fidelity | `FixedArray Uint256 n` storage (OZ `__gap`), `Bytes32` storage, string storage and `Uint8` storage are unsupported. | gaps undeclared, `_lastCallerBlock` as word, `_name`/`_symbol` omitted | ISSUE |
| G18 | functions | fidelity | Modifiers cannot call internal helpers (frame proof fails) and have no postludes (`nonReentrant`); abstract (body-less) functions do not exist. | modifiers inlined; `getContractValue` parent body reverts | documented out of scope; ISSUE for the helper-call proof |

Status of the Verity actions is tracked in the closure PR checklist.
