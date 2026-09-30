# MI initialization: proved components and remaining obligations

The source and Verity pins remain `54502d1` and `600014d5`.
`mi/initialize` merges M4's reviewed `Invariant.DeployState`, including
`origin/m4/invariant-3` head `2956cc0` (including its CDO withdrawal deployment-preservation proofs).

The generated numeric/address projection includes the strategy initializer,
CDO initializer, `_deployTranche`, `_allowUnlimitedSpend`, both initialization
hooks and fresh-proxy initializer bookkeeping. The strategy's owner installs
its CDO gate in a separate generated `setWhitelistedCDO` transaction.

Creation uses `linked_contracts ... := deferred`. `Links.initializationCtx`
resolves the four exact new deferred sites. Its creation responder executes
`Tokens.IdleCDOTranche._constructor` through contract hops at two fresh
addresses supplied by the environment. The DSL constructor delegates to this
same generated helper. Token approvals execute the generated ERC20 bodies.
No responder writes storage itself. String reads/concatenation/storage and
CREATE address derivation remain the explicit G29 boundary.

Proved on generated bodies:

- `Initialization.strategy_initialize_recovery`: every successful strategy
  initialization sets `defaultRecoveryInitialized` to one.
- `Initialization.strategy_setup_recovery_and_gate`: successful strategy
  initialization plus its owner configuration call installs the recovery flag
  and CDO gate in the parked strategy world.
- `Deployment.run_tokenConsistency`: from globally fresh storage, every
  successful complete generated deployment in `Links.initializationCtx`
  establishes both `Invariant.TokenConsistency` components in the CDO world.
  Both sums range over the entire `Fin (2^160)` address domain. The mapping
  frame proves preservation through approvals, both generated tranche
  constructors, the epoch hook and every initialization responder branch.
- `Deployment.run_receipts`: every successful fresh generated deployment
  establishes zero receipt channels and no-orphan receipts.
- `Deployment.run_recovery_flag`: the strategy recovery word is one after
  the complete successful generated deployment and CDO-world observation.
  The driver and owner differ from the strategy. No fresh-storage hypothesis
  is needed for this flag; the frame preserves arbitrary existing values.
- `Deployment.run_initialFields`: every successful fresh generated deployment
  establishes the AA/BB empty-or-checkpoint cases, fee bound and recovery-reserve
  bound. The protected scalar frame covers every world and every responder.
- `Deployment.run_apr0_total_zero`: fresh successful deployment leaves the
  supplied strategy's APR0 principal total zero. Its world differs from the
  CDO, driver and owner; CDO slot 218 may hold the split ratio.
- `Deployment.run_initialInv'_given_strategy`: all initial `Inv'` fields
  compose, conditional on identifying final `strategyOf` with the supplied
  strategy address. This wiring identification is still open.
- `Deployment.Witness.succeeds_true`: the complete generated deployment
  succeeds on a concrete globally fresh state with distinct addresses.
  `after_deployState` proves the resulting state satisfies the full reviewed
  `DeployState`. `after_inv`, `after_inv'` and `after_InvD` establish the
  full initial invariant predicates. Receipt and APR0 sums cover their full
  finite domains; no requester or epoch domain is truncated.

`audit/assumptions.yaml` discharges only the two token-consistency components
for general fresh successful deployment. The concrete witness is identified
as concrete evidence, not a universal establishment theorem.

Remaining exact goals:

1. Faithful `_concat` and initialization metadata transcription. The fixed
   DSL rejects String-returning internal helpers, String storage, and direct
   contract creation. G29 and Verity issue
   <https://github.com/lfglabs-dev/verity/issues/2465> contain minimal repros.
   This item has remained blocked since 2026-09-30 13:39 UTC, over two hours.
2. Generalize full wiring and allowances across
   CDO initialization to obtain, for every fresh globally zero state and
   distinct deployment addresses, successful generated deployment implies
   `Invariant.DeployState` in the final CDO world. The token conjuncts are
   proved, as is preservation of the supplied strategy address's recovery
   flag through the complete generated deployment. Connecting that address
   to `strategyOf` belongs to the remaining wiring proof; the full universal
   conjunction remains open.
3. Generalize the full initial `Inv` / `Inv'` establishment theorem to all
   fresh globally zero states and distinct deployment addresses. The complete
   concrete generated-state predicates are proved; universal zero receipt
   channels, no-orphan receipts, AA/BB empty-or-checkpoint, fee and reserve
   fields are also proved. APR0-total zero is proved at the supplied strategy
   address. `run_initialInv'_given_strategy` composes the full initial predicate
   once the remaining strategy-address identification is supplied.

Existing operational bodies are unchanged. Build fixes consist of the two
source-order CEI annotations, updating the APR writer inventory to include
initialize and its internal twin, and changing the generated deferred-call
site IDs in `_cdoDefaulted_value` (10 -> 11) and `apr0CdoTvl_value` (6 -> 7).
No theorem statement was weakened, no pin was changed, and all MI theorems
have `#print axioms` entries in `Source/AxiomsTrack/Inv.lean`.

The PR is a draft under the common mission rule for an obligation blocked
for more than two hours. The full build receipt and axiom transcript are
committed in `audit/receipts/`.
