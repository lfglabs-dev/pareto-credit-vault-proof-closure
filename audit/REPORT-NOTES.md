# Report notes — deployment assumptions, trust points, client questions

Single place for items that must appear in the final report but are not
counterexamples (those live in `FINDINGS.md`). Each entry: what it is, why it
matters, what is machine-checked, what remains trust, and the open client
question if any. Missions that add an assumption or a client question must
update this file in the same PR.

## RN-1 — A-DEPLOY-1: deployment state (fresh deployments vs upgraded proxies)

- **What.** The default-loss guarantees (RECOVERY-1, LOSS-1, CLAIM-1) and the
  inductive invariant InvD are stated over states satisfying
  `Invariant.DeployState` (A-DEPLOY-1): wiring, token consistency (A-TOK-1),
  `defaultRecoveryInitialized != 0`, deployment allowances.
- **Machine-checked.** Preservation by every merged entry point (PR #17).
  Establishment by any successful fresh generated deployment
  (`Deployment.run_fresh_distinct`, PR #21), modulo Verity gap G29
  (tranche metadata strings / CREATE address derivation, verity#2465).
- **Upgrade scope.** Fresh establishment does not cover upgraded legacy
  proxies. Client answer 3: all live vaults
  except Bastion are upgraded to the audited code, so this is the main live
  case. Legacy strategies start with `defaultRecoveryInitialized = false`; the
  lazy migration `_ensureDefaultRecoveryInitialized` (IdleCreditVault L924-935)
  runs on the first `requestWithdraw` / `requestInstantWithdraw` /
  `finalizeDefaultRecovery`:
  - reverts while `pendingInstantWithdraws != 0`;
  - if `pendingWithdraws != 0`: reverts unless the vault is closed
    (`epochEndDate == 0`) and not defaulted, then zeroes `pendingWithdraws`
    and `apr0TotalPrincipal` while per-user receipts / APR0 principal stay
    recorded (`Invariant.LegacyReset` witness);
  - sets `canTransfer = false`.
  Legacy pending receipts have no per-epoch ownership data, so partial
  funding (`collectWithdrawFunds` L416) and loss allocation (L453) revert
  until migration.
- **On-chain snapshot (FalconX USDC, 2026-10-01 ~09:20 UTC).** Strategy
  `0x17e9…eef3` runs the legacy implementation (`defaultRecoveryInitialized()`
  reverts); epoch 14 running, `epochEndDate` = 2026-10-01 08:18 UTC;
  `pendingWithdraws` = 31,107,063.8 USDC; `pendingInstantWithdraws` = 0;
  `apr0TotalPrincipal` = 0; not defaulted, not programmable, AYS off.
- **Upgrade layout boundary.** Upstream Idle-Labs/idle-tranches history shows
  append-only storage in the legacy range `33420548..03b99a01`. FalconX strategy
  `0x17e9ab2992dfecbe779a06a92a6cdb9fe6aeeef3` answers `apr0RateByEpoch`,
  `apr0TotalPrincipal` and `maxApr`, but reverts on `defaultRecoveryReserve`,
  `withdrawsRequestsByEpoch`, `postDefaultRequests`, `lossRecoveryPriceByEpoch` and
  `defaultRecoveryInitialized`. The live implementation therefore lies between those
  upstream revisions. APR0 rate slot 220 exists since `14752f63`; it is retained. The
  zeroed fields (222–225, 1225001, 226–231) first appear at `03b99a01` or later.
  **A-UPG-LAYOUT** remains only for live-bytecode identity (CQ-3), rather than missing
  upstream layout history.
  Upgrade.LegacyUpgradeState does not assume receipt backing or Inv'.
- **Operational risk.** Legacy-default trap: once defaulted with pendingWithdraws != 0,
  migration reverts forever: no path clears pendingWithdraws without a running epoch, so
  finalizeDefaultRecovery can never succeed. In the reviewed FalconX snapshot (epoch
  running, 31.1M pending), borrower default after upgrade and before full funding
  permanently blocks default recovery.
  Partial funding and positive-loss allocation reject uninitialized pending legacy
  receipts. Aggregate reset preserves APR0 principal/shares but supplies no cash.
- **Storage-only artifact (e′).** Scenario (e′) is a storage-only artifact, unreachable
  from known upstream legacy code. The harness `markApr0FundedWithoutEpochAdvance`
  creates a current-stamp APR0 receipt after zeroing pending/APR0 aggregates. In legacy
  code, pendingWithdraws decreases only through collectWithdrawFunds in a successful
  stopEpoch, whose deposit advances epochNumber; the default catch path clears
  apr0TotalPrincipal but leaves pendingWithdraws >= principal. The generated witness
  still proves finalization followed by claim underflow despite backing, but does not
  establish a reachable protocol finding.
- **Precondition to client.** Execute the funded legacy `stopEpoch` and `upgradeTo` in a
  single multisig batch, asserting `pendingWithdraws()==0 &&
  pendingInstantWithdraws()==0` at the swap. Validate cash/share backing of retained
  receipts and verify a successful authorized migrating call with
  defaultRecoveryInitialized = true and canTransfer = false before resuming. A closed
  flag alone does not certify funding. Do not use the closed reset to resolve an
  unfunded default.
- **Machine-checked upgrade result.** MU proves successful_migration_deployState and the
  three first_*_deployState entry theorems from the generated legacy boundary, plus a
  nonzero migrating-request witness. The closed reset's current Inv' failure is an
  invariant artifact; e′ is a storage-only artifact. All 48 track theorems have #print
  axioms. The single MU [full-build receipt](receipts/mission-MU-6b14335-build.json) and
  [axiom transcript](receipts/mission-MU-6b14335-axioms.txt) record validation; eight
  Solidity replays cover the scenario fixtures.
- **Remaining trust/checkpoint.** Live-bytecode identity only for A-UPG-LAYOUT (CQ-3);
  full post-upgrade Inv' establishment and historical interest reconstruction remain
  open. Adapt closed_reset_not_inv' when PR #22 renames Inv' and adds its closed-pool
  clause. See [upgrade-path brief](briefs/upgrade-path.md).


## RN-2 — Keyring credential gate

- **What.** `isWalletAllowed` gates `_deposit`, `depositDuringEpoch` and
  `requestWithdraw` (CDO L645, L668, L743) through
  `IKeyring.checkCredential(policyId, user)` (a `view` call, hence STATICCALL).
- **On-chain.** FalconX: `keyring()` = KeyringIdleWhitelist `0x6a6a…50e3`
  (verified, immutable; admin whitelist OR delegate to KeyringCore
  `0xb0B5…e666`, a UUPS proxy with credential expiry and blacklist);
  `keyringPolicyId()` = 18.
- **Machine-checked today (KR / KR2).** A-M3a-1 is RETIRED for the named downstream safety/accounting closure. Under A-KEYRING-STATIC, the generated oracle-aware entries satisfy the original return and accounting post-state summaries on the original input state, modulo `Jrnl`. Six public-entry `KeyringBridge.*_transfer` theorems transport journal-stable summary consumers; `KeyringBridgeFrame` proves all three keyring configuration fields unchanged. Arbitrary-oracle corollaries cover fee, receipts, recovery initialization, the complete existing non-price Phase4InvD deposit result, both CDO request receipt results, all 23 affected Projections lemmas and the interest trace/settlement compositions. Seven nonzero-amount, nonzero-keyring summary witnesses, two live-keyring Phase4InvD witnesses and a live-keyring CE-4 counterexample are kernel checked. Historical zero-keyring declarations remain compatibility results. This is a summary-level bridge and rebase, not equality of the executable call journal, returndata or events; no raw-state erasure simulation or additional invariant closure is claimed. See [keyring brief](briefs/keyring.md).
- **Trust / liveness.** An expired or blacklisted credential, or a KeyringCore
  upgrade, can block `requestWithdraw` for an existing lender. The storage
  flag `keyringAllowWithdraw` (L56) is declared but never read in the audited
  source, so it provides no withdrawal escape hatch. Client question CQ-2.

## RN-3 — FalconX implementation upgrade of 2026-06-19

The FalconX vault proxy points to implementation `0xDD59…A18D` (upgrade at
block 25350941). Not yet matched against the audited source
(Idle-Labs/idle-tranches `54502d1`). Client question CQ-3.

## RN-4 — Verity fidelity gaps relevant to scope

- G28: `int256 +=` in `requestWithdraw` transcribed as unsigned checked add.
- G29: deployment metadata strings and CREATE address derivation
  (verity#2465); tranche deployment modelled through linked contracts.
See `VERITY-GAPS.md` for the full list.

## RN-5 — Named assumptions to restate in the report

A-M5-1 (no overflow on the stated domain), A-M3b2-* (borrower pull ready),
A-CDO-SELF-1 (the CDO never calls its own `requestWithdraw`; justified from
source), A-KEYRING-STATIC (arbitrary read-only keyring oracle; A-M3a-1 retired by KR for entry summaries; downstream residual open). See
`assumptions.yaml` for statements.

## Client questions

- **CQ-1 (upgrade state).** See RN-1. For each vault to be upgraded, will the
  funded legacy `stopEpoch` and `upgradeTo` execute in one multisig batch
  asserting `pendingWithdraws()==0 && pendingInstantWithdraws()==0`?
  Are all retained receipts cash/share backed, and will a successful
  lazy-migration call be verified before resuming?
- **CQ-2 (keyring).** Is the withdrawal-blocking behaviour of expired or
  revoked credentials intended? Is `keyringAllowWithdraw` meant to be used?
- **CQ-3 (deployed bytecode).** Which source commit is implementation
  `0xDD59…A18D`, and which commits will the other upgrades use?

M4-8 integration: A-M3a-1 is **PARTIALLY RETIRED** for strengthened InvD. Remaining sites: Invariant.epoch_depositAA_preserves_ledger, epoch_depositBB_preserves_ledger, epoch_depositAA_preserves_reserve, epoch_depositBB_preserves_reserve, epoch_depositAA_preserves_nonprice, epoch_depositBB_preserves_nonprice, and their legacy strengthened/ledger/nonprice existential witnesses. Eight new arbitrary-oracle counterparts in InvariantRunningKeyring cover not_running, runningPaused, distinctTranches and epochNumber for AA/BB. The legacy universal declarations remain compatibility results; the six listed obligations have no strengthened arbitrary-oracle counterpart yet.
