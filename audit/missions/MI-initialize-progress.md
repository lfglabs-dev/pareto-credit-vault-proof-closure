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
- `InitializationMinterFrame.initialize_aa_minter` / `initialize_bb_minter`:
  both actual generated constructors install the CDO as minter and the entire
  generated CDO initializer preserves those decoded parked address words.
  The root frame covers every responder, ordinary storage write, approval and
  APR hook. The typed callback proof uses the generated ABI decoder.
- `Deployment.run_aa_minter` / `run_bb_minter`: the two minters survive the
  complete generated deployment and the final CDO-world observation.
- `Deployment.run_deploymentWiring`: all reviewed `DeploymentWiring` fields
  follow universally from fresh global storage and successful generated
  deployment with distinct owner/strategy/CDO/token/tranche addresses.
- `Deployment.run_initialInv`: the full reviewed initial `Inv` predicate
  follows from those same fresh-storage and address-distinctness hypotheses.
- `Deployment.Witness.after_wiring_from_run` / `after_inv_from_run`: the
  universal wiring and initial Inv theorems apply to the concrete generated
  kernel success witness through the result-state observer.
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
2. Prove all three `DeploymentAllowances` fields (`underlying_to_strategy`,
   `shares_to_strategy`, `no_reverse_underlying`) and compose the universal
   full `DeployState` theorem. Every `DeploymentWiring` field, including both
   generated constructor minters, is now proved universally.
3. Compose `InvD` once deployment allowances are proved. Full universal initial
   `Inv`, `Inv'` and `ReceiptAccounting` are proved, as are the concrete generated
   `DeployState` and `InvD` witnesses.

Existing operational bodies are unchanged. Build fixes consist of the two
source-order CEI annotations, updating the APR writer inventory to include
initialize and its internal twin, and changing the generated deferred-call
site IDs in `_cdoDefaulted_value` (10 -> 11) and `apr0CdoTvl_value` (6 -> 7).
No theorem statement was weakened, no pin was changed, and all MI theorems
have `#print axioms` entries in `Source/AxiomsTrack/Inv.lean`.

The PR is a draft under the common mission rule for an obligation blocked
for more than two hours. The full build receipt and axiom transcript are
committed in `audit/receipts/`.

Latest validation: source commit `cd67e4967df3f11339703f79067e2533cd1178ff`,
`lake exe cache get && lake build ParetoCreditVault` exit 0, 1,468 jobs
on the Spark (11 seconds with the existing build cache). All 242 MI theorems
and all 715 axiom-track entries contain only permitted axioms or no axioms.
Current receipt: `audit/receipts/mission-MI-cd67e49-build.json`; standalone
axiom transcript: `audit/receipts/mission-MI-cd67e49-axioms.txt`.
