# MU-2: controller review of PR #25 (head 1a14c0d), fixes required before merge

Verdict: MERGE-AFTER-SMALL-FIXES. Hygiene, main theorem (`successful_migration_deployState`,
`first_*_deployState`) and 8/8 Solidity tests confirmed.

## Blocking
1. `Source/Upgrade.lean:27` zeroes slot 220 (`apr0RateByEpoch`) in `NewWordsZero`, but it is NOT new:
   it exists upstream (Idle-Labs/idle-tranches) since 14752f63 (Feb 2026), and FalconX's live legacy
   strategy `0x17e9ab2992dfecbe779a06a92a6cdb9fe6aeeef3` answers `apr0RateByEpoch`, `apr0TotalPrincipal`,
   `maxApr` but reverts on `defaultRecoveryReserve`, `withdrawsRequestsByEpoch`, `postDefaultRequests`,
   `lossRecoveryPriceByEpoch`, `defaultRecoveryInitialized` => live implementation lies between upstream
   33420548 and 03b99a01. All other zeroed fields (222-225, 1225001, 226-231) first appear at 03b99a01 or
   later. Drop 220 from `NewWordsZero`, rebuild (main theorems only use 231).
2. Docs say the old implementation is unavailable (`briefs/upgrade-path.md:11`, `assumptions.yaml:18-20`,
   `REPORT-NOTES.md:40`, `FINDINGS.md:332`). Replace with: upstream history shows append-only layout; cite
   the upstream range 33420548..03b99a01 and the on-chain fingerprint above; A-UPG-LAYOUT stays only for
   live-bytecode identity (CQ-3).
3. `FINDINGS.md:353` ("legacy state can retain APR0 principal with principalEpoch = epochNumber after
   pending and APR0 aggregates are zero"): unreachable from upstream legacy code (pendingWithdraws only
   decreases via collectWithdrawFunds inside a successful stopEpoch, which bumps epochNumber via deposit;
   the default catch path zeroes apr0TotalPrincipal but leaves pendingWithdraws >= principal). The Solidity
   test builds it only via the `markApr0FundedWithoutEpochAdvance` harness. Reword as a storage-only
   artifact, unreachable from known legacy code (scenario e').

## Non-blocking (do them)
4. Add one migrating-request witness with a nonzero amount (`Upgrade.lean:344-352` use amount 0).
5. Add a FINDINGS / REPORT-NOTES line for the legacy-default trap: once defaulted with pendingWithdraws != 0
   the migration reverts forever, no path clears pendingWithdraws without a running epoch, so
   finalizeDefaultRecovery can never succeed. FalconX today (epoch running, 31.1M pending): a borrower
   default after upgrade and before full funding permanently blocks default recovery.
6. Tighten the client precondition in RN-1: do the funded legacy `stopEpoch` and the `upgradeTo` in one
   multisig batch asserting `pendingWithdraws()==0 && pendingInstantWithdraws()==0`; drop the APR0
   classification check that only served e'.
7. Merge origin/main (contains PR #24 keyring files) and rebuild; note that `closed_reset_not_inv'` will
   need adapting when PR #22 (renames Inv') lands.

Scenario table to keep in the brief: (a) proved; (b) operational precondition (high); (c) reachable, the
"breaks Inv'" result is an artifact of current Inv' (needs #22 closed-pool clause); (d) operational
precondition; (e) operational precondition, finding-level if a live vault is already defaulted; (e')
artifact.
