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
- **Upgrade layout boundary.** The previous implementation is not vendored;
  A-UPG-LAYOUT conditionally preserves legacy storage and zeroes assumed
  new recovery/epoch-ownership fields. It is not a bytecode/layout proof.
  `Upgrade.LegacyUpgradeState` does not assume receipt cash backing or Inv'.
- **Operational risk.** With nonzero pending normal receipts, positive-loss
  allocation and partial normal funding reject uninitialized legacy state.
  A defaulted pending state also blocks migration/default finalization. Full
  funding is the available escape route; borrower solvency is not proved.
  Aggregate reset preserves APR0 user principal and shares but cannot supply
  missing cash. Zero pending counters also do not classify a retained
  current-stamp APR0 receipt as old funded data: a default finalization can
  succeed then block that receipt's claim with aggregate underflow despite
  cash backing (conditional storage witness; old-history reachability open).
  See [upgrade-path brief](briefs/upgrade-path.md).
- **Precondition to client.** Stop under the old implementation and fully
  fund normal and instant requests before upgrading; require both pending
  totals zero and validate all retained receipt cash/share backing. Verify a
  successful migrating call and its initialized flag before resuming; also
  check APR0 epoch classification and the closed-pool current-principal sum.
  A closed-vault flag alone does not certify funding.
- **Machine-checked upgrade result.** MU proves full DeployState establishment
  after successful generated migration and after each successful generated
  requestWithdraw, requestInstantWithdraw and finalizeDefaultRecovery from
  Upgrade.LegacyUpgradeState. Both closed APR0 and funded default APR0
  counter-scenarios satisfy A-TOK-1 over the full address domain. The former
  disproves current Inv' after reset; the latter finalizes but cannot claim
  despite cash backing. All 47 new theorems have an axiom track; the single
  MU [full-build receipt](receipts/mission-MU-c1df8f9-build.json) records
  1472 jobs, exit 0 and no errors/sorry warnings. Eight Solidity replays pass.
- **Remaining trust/checkpoint.** Historical source/layout and live-bytecode
  identity are unverified. The funded default witness has conditional old
  history. PR #22's stamp-range, phase-split APR0, closed-pool and
  collected-instant-reserve backing clauses require the explicit checks in
  the brief; no blanket upgrade Inv' establishment is claimed. CQ-1.

## RN-2 — Keyring credential gate

- **What.** `isWalletAllowed` gates `_deposit`, `depositDuringEpoch` and
  `requestWithdraw` (CDO L645, L668, L743) through
  `IKeyring.checkCredential(policyId, user)` (a `view` call, hence STATICCALL).
- **On-chain.** FalconX: `keyring()` = KeyringIdleWhitelist `0x6a6a…50e3`
  (verified, immutable; admin whitelist OR delegate to KeyringCore
  `0xb0B5…e666`, a UUPS proxy with credential expiry and blacklist);
  `keyringPolicyId()` = 18.
- **Machine-checked today (KR).** A-M3a-1 is retired *for the entry summaries and deployment wiring only* (about 35 downstream results — fee/receipt/recovery-flag preservation, Projections lemmas, Interest1Stop, InvD deposit theorems — remain stated on the legacy keyring = 0 model; a bridge lemma is open) in favour of
  A-KEYRING-STATIC (EIP-214). The generated inherited
  `IdleCDOEpochVariantKeyring` model registers the credential STATICCALL,
  answered by an arbitrary Boolean oracle plus arbitrary revert decisions.
  `Keyring.epochDeposit*_success`, `depositDuringEpoch_success` and
  `cdo_requestWithdraw_success` derive `keyring = 0 ∨ allowed policyId
  msg.sender = true` from success and keep the old accounting conclusions
  and storage frames. Six kernel witnesses have a nonzero keyring and policy
  18: true answers succeed; false answers revert with full rollback. Legacy
  generated declarations and zero-keyring corollaries remain available;
  `Source/Invariant.lean` is unchanged. See `audit/briefs/keyring.md`.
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

- **CQ-1 (upgrade state).** See RN-1. For each vault to be upgraded: at the
  moment of the upgrade transaction, are `pendingWithdraws` and
  `pendingInstantWithdraws` zero (all requests of the last epoch funded),
  is the epoch stopped without unresolved default/loss, are all retained
  receipts cash/share backed, do APR0 stamps classify funded receipts into
  prior epochs with no nondefaulted closed current-principal bucket, and
  will a successful lazy-migration call be verified before resuming?
- **CQ-2 (keyring).** Is the withdrawal-blocking behaviour of expired or
  revoked credentials intended? Is `keyringAllowWithdraw` meant to be used?
- **CQ-3 (deployed bytecode).** Which source commit is implementation
  `0xDD59…A18D`, and which commits will the other upgrades use?
