# Gate 1: APR and finalize/claim rollback slices

> Superseded (2026-09-20): the hand-written Verity world and `Gate1.lean`
> described below were deleted after all 16 lemmas were re-proved on the
> `verity_contract`-generated model (`ParetoCreditVault/Audit/Verity/Source/`,
> brief `audit/briefs/closure-gate1-parity.md`). This file is kept as the
> record of the hand-written slice and its Spark receipts.

Gate 1 has advanced on the APR setter/live-reader and finalizeDefault/claim
rollback slices. Shared model APIs are not frozen. All seven properties remain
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

Succeeded Gate-1 compile (live PR head at job time equalled this SHA; not
stale): job `17d90751-d4c5-40d3-b837-46470de03b8b` on `dgx-spark`, compiled
SHA `d7b0cdcf0ff79aae2ed378fec048ca892cd8768a`, command
`lake build ParetoCreditVault.Audit.Verity.Gate1 ParetoCreditVault.Audit.Verity.Strategy ParetoCreditVault.Audit.Verity.CreditVault`,
exit 0. Receipt:
`audit/receipts/dgx-gate1-verity-modules-build.json`. It certifies those
modules (and EpochVariant/World/Tokens as deps) under Lean 4.31.0. It is not
a proof of any of the seven properties. The commit that stores this receipt
is a later SHA and is not the compiled identity.

Earlier failed Gate-1 jobs (not compile success):

- job `c47f7fbd-6c7e-459e-8dc3-9afb9715deac` on `dgx-spark`, SHA
  `57fbdc9ac16ad0b6d9df4d8aefa0b22a5b339741`, command
  `lake build ParetoCreditVault.Audit.Verity.Gate1 ParetoCreditVault.Audit.Verity.Strategy ParetoCreditVault.Audit.Verity.CreditVault`,
  exit 1. World.lean opened `Verity` inside `ParetoCreditVault.Audit.Verity`.
  Receipt: `audit/receipts/dgx-gate1-verity-modules-build-57fbdc9-failed.json`.
- job `7cca6a20-f1c8-47c4-b71f-3785a6227d57` on `dgx-spark`, SHA
  `ea867d2f1a9fd3d50bd8ffe770d4825aebbba25e`, same command, exit 1.
  `HPow Uint256 Nat` failed for `10 ^ 18 : Uint256`; `pure` was ambiguous.
  Receipt: `audit/receipts/dgx-gate1-verity-modules-build-ea867d2-failed.json`.
- job `e2aaf17b-f54b-4ad1-bf0a-eaf2919f17bf` on `dgx-spark`, SHA
  `45a5778f9421fe7d7d8dde548ea82438c8659e05`, same command, exit 1.
  World/Tokens/Strategy compiled; CreditVault rejected `let (mut priceA, _)`.
  Receipt: `audit/receipts/dgx-gate1-verity-modules-build-45a5778-failed.json`.
- job `3104ae80-8c55-4477-b3d7-23a5cb729ac4` on `dgx-spark`, SHA
  `54d8b2bb8266835f99e17da69c48856101b8f05e`, same command, exit 1.
  World through EpochVariant compiled; Gate1 lemmas failed to `simp`
  `bind`/`readAddrSlot` after a word-slot write. Receipt:
  `audit/receipts/dgx-gate1-verity-modules-build-54d8b2b-failed.json`.
- job `ecf964a7-6314-430f-8e44-b75bed7bf64e` on `dgx-spark`, SHA
  `9086119bdbcda01323308d5315a0fdf3174c2135`, same command, exit 1.
  Live PR head equalled that SHA (not stale). Bodies compiled; Gate1 lemmas
  failed unfolding `Monad.bind`/`setStorage` and `Uint256.val`. Receipt:
  `audit/receipts/dgx-gate1-verity-modules-build-9086119-failed.json`.
- job `1b236b91-b28b-441b-9484-359818370109` on `dgx-spark`, SHA
  `e8e851119513323cac2021bce4d1bd1527f15707`, same command, exit 1.
  Live PR head equalled that SHA (not stale). `writeSlot_readSlot_ne` left
  the `beq` equality case unsolved. Receipt:
  `audit/receipts/dgx-gate1-verity-modules-build-e8e8511-failed.json`.
- job `895c097d-00e8-4357-8294-9e8b8c8beeee` on `dgx-spark`, SHA
  `7a3931692d84f11cae3c931265c6efbc7e4b01f3`, same command, exit 1.
  Live PR head equalled that SHA (not stale). `setApr_rejected_caller` did
  not split the `cdo = 0` branch; `writeSlot_readSlot_ne` was applied with
  metavariable slots. Receipt:
  `audit/receipts/dgx-gate1-verity-modules-build-7a39316-failed.json`.
- job `46deb78b-3e80-484c-bdbf-6a6ca42fe301` on `dgx-spark`, SHA
  `6cafc8f6eacf91cc5ee39d6e74bacf9c99189d33`, same command, exit 1.
  Live PR head equalled that SHA (not stale). `split` failed on `have`-bound
  `if`; `writeSlot_readSlot_ne` still took `Uint256` as `ContractState`.
  Receipt: `audit/receipts/dgx-gate1-verity-modules-build-6cafc8f-failed.json`.

Do not treat a failed job as a successful Gate-1 compile. The succeeded
receipt above is bound to SHA `d7b0cdc`, not to a later receipt-recording
commit.

## Remaining Gate-1 obligations

Independent source harness / actual-source Forge build, source-model
differentials, and API freeze remain outstanding. This file records slice
implementation, not gate acceptance.
