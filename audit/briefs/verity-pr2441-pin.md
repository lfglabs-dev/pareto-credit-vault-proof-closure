# Verity PR #2441 pin (`220fefea`) — closure migration

Pin: Verity PR [#2441](https://github.com/lfglabs-dev/verity/pull/2441) head
`220fefeae799a0de7c41bedb3d89a0b539ba21e0` (Lean tree identical to `b51e5b72`; the later commit only regenerates a Solidity property-test artifact) (branch `fix/pareto-hop-fidelity`,
base `main` 87aa8904). Pin-policy exception authorised by the owner on
2026-09-23 (`audit/artifacts.lock.json`). If the PR merges with another SHA the
closure must be re-pinned to the merge commit and rebuilt.

Fixed gaps used by the closure (see `audit/VERITY-GAPS.md`): G24 (hops
namespace every storage channel), G23 (public getters as hop targets), G15
(`deferred` bindings + `withViewLinks`), G26 (call-context forwarding,
including destructuring binds, `b51e5b72`), G14 residual (typed tuple calls on
state-changing methods). G25 is a documented dispatch rule.

Source migration: strategy getters bound (the `IIdleCreditVaultState` oracle
is gone), the strategy binds the CDO as `deferred`, `IERC20Upgradeable` is
`deferred` in `GuardedLaunchUpgradable`, typed two-value calls for
`prepareStopEpochWithApr0` / `previewLossAdjustedWithdrawFunds`. Faithful
responder: `Source/LinksToken.lean` (ERC-20 rows) and `Source/Links.lean` (CDO
rows). Existing witnesses now pass the responder instead of
`ExecutableCallContext.stub`; new cross-contract witnesses in
`Source/HopWitness.lean`.

Residuals:
- tranche calls through `_tranche` parameters (`IdleCDOTranche.totalSupply`,
  `_trancheSupply`) are lowered with the fixed `AdversaryModel.stub`, not the
  threaded context, so no responder reaches them (PRICE-1 general theorem);
- `storageArray` channels stay global across hops (unused by the sources);
- a `deferred` call is only as faithful as the responder instantiated
  (TRUST_ASSUMPTIONS §6b of Verity); the responder answers view sites only,
  mutable sites fall back to the stub.

Build: Spark, exit 0, receipt `audit/receipts/spark-pr2441-b51e5b72-build.json`.
