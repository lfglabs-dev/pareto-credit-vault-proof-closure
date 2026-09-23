# Verity PR #2441 pin (`3e08b8dc`, main merge) — closure migration

Pin: Verity `main` merge commit of PR
[#2441](https://github.com/lfglabs-dev/verity/pull/2441),
`3e08b8dc4a65c2c422922e1d69f8b0d8b0b36d76` (squash, merged
2026-09-23T23:01:37Z). Its tree `fa2fefa1` is identical to the last PR head
`220fefea` (Lean tree of `b51e5b72`) that the closure pinned on 2026-09-23
under the owner-authorised PR-head exception; with the merge the pin policy is
main-only again (`audit/artifacts.lock.json`, `pin_kind: MAIN_MERGE`).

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

Builds: Spark at the PR head, exit 0, receipt `audit/receipts/spark-pr2441-b51e5b72-build.json`; Spark clean-clone build at the merge pin (`decf48a`, exit 0, 2088 s), receipt `audit/receipts/spark-main-3e08b8dc-build.json`.

Verity PR #2441 MERGED 2026-09-23T23:01:37Z (squash by Th0rgal) as main commit 3e08b8dc; the merged PR head is 220fefea (tree fa2fefa1, identical to 3e08b8dc), reported CLEAN by the controller's review of that exact head (relayed 2026-09-24). The GitHub OpenCodeReview bot review on 220fefea is scout triage only (no findings; 'not a full review', Lean packet budget exceeded).
