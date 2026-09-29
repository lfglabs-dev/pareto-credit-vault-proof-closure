# M1: Forge fuzz covers depositDuringEpoch (CE-4)

Track: Findings. Branch `m1/forge-ce4-fuzz`. No Lean changes.

## Context
`tests/solidity/PriceInvariants.t.sol` fuzzes A-P1 (checkpoint coherence
`priceAA * supply <= lastNAVAA * 1e18`, also BB), A-P2, A-P3 with a handler
that never calls `depositDuringEpoch` (IdleCDOEpochVariant L656-733). CE-4
(`tests/solidity/Price1DepositDuringEpoch.t.sol`) shows a mid-epoch deposit
breaks A-P1 and a later forced `updateAccounting` lowers `priceAA`.
Stalled-mission draft to reuse: `tests/solidity/Price1MidEpochDilution.t.sol`
on branch `salvage/be655506-price` (unreviewed).

## Deliverable
1. Handler action `depositDuringEpoch(seed, amt, bb)`: only while
   `isEpochRunning`, amounts in [1e18, 1e24], AA and BB, respecting
   `isDepositDuringEpochDisabled`. Keep all existing actions and invariants.
2. The existing A-P1 invariant now FAILS under fuzzing. Do not weaken it.
   Split into: `invariant_AP1_withoutMidEpochDeposit` (handler variant with
   the action disabled; must pass) and
   `test_CE4_fuzzFindsAP1Break` (a fuzz test that runs deposit ->
   depositDuringEpoch -> forced updateAccounting and asserts the A-P1 break
   and the `priceAA` drop exist for some input; use `vm.assume`/bounded
   inputs, not a hard-coded witness only).
3. Non-vacuity: a test proving the handler actually executes
   `depositDuringEpoch` at least once per run (call counter).
4. Merge the salvage dilution test if it is correct and not redundant;
   otherwise explain in the PR why it was dropped.
5. Run `forge test --root . --match-path 'tests/solidity/*.t.sol' -vvv`;
   commit the output to `tests/solidity/forge-test-run.log`.
6. Update `audit/briefs/guarantee-price-1.md` (short "Fuzz coverage" note).
