# MI initialization: proved components and remaining obligations

The source and Verity pins remain `54502d1` and `600014d5`.
`mi/initialize` is rebased onto `main` head `0c980d6` after M4 PR #17
merged. This includes the reviewed `Invariant.DeployState` at M4 head
`3f293c2`, full CDO stop preservation and the newer main missions.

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
  strategy address. `run_strategy_field` now establishes this fact, and
  `run_initialInv'` removes the conditional helper's wiring hypothesis.
- `Deployment.run_initialInv'`: the full reviewed initial `Inv'` predicate
  follows from every fresh successful generated deployment with distinct
  owner/strategy/CDO addresses. No post-state wiring hypothesis remains.
- `Deployment.run_recoveryInitialized`: full deployment establishes the
  recovery flag in the strategy world selected by the final CDO field.
- `Deployment.run_receiptAccounting`: every normal/instant/APR0 receipt
  identity holds on its full address and epoch domain after fresh deployment.
- `Deployment.run_driver_owner` and `run_strategy_field`: both environment
  identifications follow from generated calls. The successful owner gate
  transaction forces driver = owner; CDO initialization assigns the strategy.
- `Deployment.run_cdoWired`: the complete `Steps.CdoWired` predicate follows
  from generated deployment success and distinct owner/strategy/CDO/token/tranche
  addresses. This includes the final CDO strategy, share, token and AA/BB fields,
  all CDO address distinctions, and the parked strategy underlying/CDO gate.
- `Deployment.run_strategy_config`: both strategy token/underlying fields and
  its CDO caller gate survive all generated deployment callbacks and the hook.
- `Deployment.run_programmable_zero`: every fresh successful generated deployment
  leaves the programmable-borrower mode zero.
- `InitializationWiring.deployTranche_value` and `initialize_aa_field` /
  `initialize_bb_field`: the kind 0/1 deferred creation responses become the
  final AA/BB address fields. The generated constructor and link are total for
  those two kinds; return-value decoding uses Verity's `withLinks` fidelity lemma.
- `Deployment.Witness.succeeds_true`: the complete generated deployment
  succeeds on a concrete globally fresh state with distinct addresses.
  `after_deployState` proves the resulting state satisfies the full reviewed
  `DeployState`. `after_inv`, `after_inv'` and `after_InvD` establish the
  full initial invariant predicates. Receipt and APR0 sums cover their full
  finite domains; no requester or epoch domain is truncated.

`audit/assumptions.yaml` discharges both token-consistency components and
`RecoveryInitialized` for general successful deployment, and records full
fresh initial `Inv'` and receipt-accounting establishment. The concrete witness is identified
as concrete evidence, not a universal establishment theorem.

Remaining exact goals:

1. Faithful `_concat` and initialization metadata transcription. The fixed
   DSL rejects String-returning internal helpers, String storage, and direct
   contract creation. G29 and Verity issue
   <https://github.com/lfglabs-dev/verity/issues/2465> contain minimal repros.
   This item has remained blocked since 2026-09-30 13:39 UTC, over two hours.
2. Complete the two remaining `DeploymentWiring` fields, `aa_minter` and
   `bb_minter`, and all three `DeploymentAllowances` fields, then compose the
   universal full `DeployState` theorem. The complete `CdoWired` component,
   strategy token configuration, borrower mode, token consistency and actual
   final-world `RecoveryInitialized` are proved universally.
3. Compose `Inv` and `InvD` once tranche minters and deployment allowances are proved.
   The full universal `Inv'` and `ReceiptAccounting` establishment theorems
   are proved; the concrete generated `Inv`, `Inv'` and `InvD` remain proved.

Existing operational bodies are unchanged. Build fixes consist of the two
source-order CEI annotations, updating the APR writer inventory to include
initialize and its internal twin, and changing the generated deferred-call
site IDs in `_cdoDefaulted_value` (10 -> 11) and `apr0CdoTvl_value` (6 -> 7).
No theorem statement was weakened, no pin was changed, and all MI theorems
have `#print axioms` entries in `Source/AxiomsTrack/Inv.lean`.

The PR is a draft under the common mission rule for an obligation blocked
for more than two hours. The full build receipt and axiom transcript are
committed in `audit/receipts/`.

Latest validation: source commit `15a582580a3723fcfdf032387318113e0796189d`,
`lake exe cache get && lake build ParetoCreditVault` exit 0, 1,467 jobs
on the Spark. The unchanged Lean source also completed the preceding
638-second build at `4db03e3`. All 195 MI theorems and all 668 axiom-track
entries contain only the permitted axioms or no axioms. Current receipt:
`audit/receipts/mission-MI-15a5825-build.json`; standalone axiom transcript:
`audit/receipts/mission-MI-15a5825-axioms.txt`.
