# MI initialization: full deployment establishment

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

All reviewed deployment and initial invariant components are now proved universally:

- `InitializationAllowanceFrame.initialize_underlying_row` and
  `initialize_shares_row`: the generated checked allowance increase and approval
  establish MAX_UINT256 in the actual standard/upgradeable ERC20 layouts, and
  the remaining generated initializer and epoch hook preserve those rows.
- `initialize_reverse_profile`: neither generated approval changes the reverse
  underlying row. Strategy setup preserves the complete allowance profile;
  globally fresh storage establishes its zero value.
- `Deployment.run_deploymentAllowances`: all three reviewed allowance fields
  survive the complete transaction sequence and final CDO-world observation.
- `Deployment.run_DeployState`: the entire reviewed A-DEPLOY-1 is established.
- `Deployment.run_initialInvD`: full initial DeployState and Inv' compose.
- `Deployment.run_fresh_distinct`: fresh global storage, pairwise-distinct
  `[cdo,strategy,token,aa,bb,owner,zeroAddress]`, and successful generated
  deployment imply complete `DeployState`, `Inv`, and `InvD`. The list includes
  zeroAddress to express nonzero contract scopes. Driver = owner and final
  wiring identities are derived; no allowance, post-state wiring, or invariant
  hypothesis is assumed.
- `Deployment.Witness.after_deployState_from_run` and `after_invD_from_run`:
  the universal theorems apply to the actual kernel-checked generated success.

`audit/assumptions.yaml` marks A-DEPLOY-1 discharged by these universal theorems
within the documented generated numeric/address projection. Receipt identities
and both token sums cover their full address/epoch domains.

The only remaining transcription boundary is G29: faithful `_concat` and
String initialization metadata (including direct CREATE address derivation)
are unsupported at the unchanged Verity pin. Three minimal repros are in
`audit/repros/MI/`; upstream issue
<https://github.com/lfglabs-dev/verity/issues/2465> is open. This exact item has
been blocked since 2026-09-30 13:39 UTC, over two hours. All requested proof
obligations on the deferred-constructor numeric/address model are discharged.

Existing operational bodies are unchanged. Build fixes consist of the two
source-order CEI annotations, updating the APR writer inventory to include
initialize and its internal twin, and changing the generated deferred-call
site IDs in `_cdoDefaulted_value` (10 -> 11) and `apr0CdoTvl_value` (6 -> 7).
No theorem statement was weakened, no pin was changed, and all MI theorems
have `#print axioms` entries in `Source/AxiomsTrack/Inv.lean`.

The PR is a draft under the common mission rule for an obligation blocked
for more than two hours. The full build receipt and axiom transcript are
committed in `audit/receipts/`.

Latest validation: source commit `7ba673058aa18d305bb43cfd24256facb36080a3`,
`lake exe cache get && lake build ParetoCreditVault` exit 0 on the Spark,
1,469 jobs in 10 seconds using its existing independent build cache. The
419-file tracked non-cache source manifest was verified. No errors or sorry
warnings. All 300 MI theorems and all 773 standalone axiom-track reports use
only `propext`, `Classical.choice`, `Quot.sound`, or no axioms.
Receipt: `audit/receipts/mission-MI-7ba6730-build.json`; full axiom transcript:
`audit/receipts/mission-MI-7ba6730-axioms.txt`.
