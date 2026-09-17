# Gate 1: APR and finalize/claim rollback slices

Gate 1 is OPEN. Shared model APIs are not frozen. All seven properties remain
OPEN. Independent spec predicates in `ParetoCreditVault/Audit/Spec` still import
only units; no theorem claims any named clause.

## Implemented on this branch

Executable Verity bodies for the two required vertical slices live under
`ParetoCreditVault/Audit/Verity/`:

- APR setters/live readers: strategy `setApr`/`setAprs`/`setAprsWithBuffer`/
  `setMaxApr`/`getApr`, CDO `_getStrategyApr`/`getApr`/`_calcInterest*`, epoch
  `_setScaledApr` as an external `setAprsWithBuffer` call. There is no
  running-epoch guard on the setters. Internal `setApr` keeps the original
  caller. Cap/auth failure after writing `unscaledApr` rolls back the whole
  transaction because both writes share one `Contract` world.
- Combined finalizeDefault/claim: CDO `finalizeDefault` skims donated
  underlying then executes `finalizeDefaultRecovery` in the same evolving
  world. The late `safeTransferFrom` of recovered funds, if it fails, restores
  CDO skim, strategy flags/reserve/price, and token mint/burn via
  `Contract.run`. Claim buckets (post-default, defaulted normal/APR0, loss,
  funded, defaulted instant) live in the same world; failed late payments
  restore earlier clear/burn/payment. `(user, epoch)` receipts use injective
  `contractSlot` keys (no epoch→address truncation).
- Caught self-call boundary: `trySendFundsToBorrower` catches only failure of
  the external `sendFundsToBorrower` self-call. The catch starts from the
  pre-call snapshot. Failure in a try success body is not caught.

Infrastructure lemmas in `ParetoCreditVault/Audit/Verity/Gate1.lean` prove
rollback of those bodies. They are not PRICE-1/APR-1/INTEREST-1/APR0-1/LOSS-1/
RECOVERY-1/CLAIM-1 theorems.

## Spark build

Gate 0 remains Fable CLEAN at `6293be49e66c278435d1edfa785ef995791171fb`: job
`1212a583-d3c1-48f8-9edb-5a2bb31c17d2` compiled spec/infrastructure modules at
`ae04814`, exit 0. That receipt is not a Gate-1 model build.

Gate-1 Spark job `c47f7fbd-6c7e-459e-8dc3-9afb9715deac` on node `dgx-spark`
compiled SHA `57fbdc9ac16ad0b6d9df4d8aefa0b22a5b339741` with command
`lake build ParetoCreditVault.Audit.Verity.Gate1 ParetoCreditVault.Audit.Verity.Strategy ParetoCreditVault.Audit.Verity.CreditVault`
and exit 1 (failed). World.lean opened `Verity` inside
`ParetoCreditVault.Audit.Verity`, so `Core.Address`/`getStorage`/`ContractResult`
did not resolve. Receipt:
`audit/receipts/dgx-gate1-verity-modules-build-57fbdc9-failed.json`. A later
commit must recompile after the namespace fix; do not treat this failed job as
a successful Gate-1 compile.

## Remaining Gate-1 obligations

Independent source harness / actual-source Forge build, source-model
differentials, and API freeze remain outstanding. This file records slice
implementation, not gate acceptance.
