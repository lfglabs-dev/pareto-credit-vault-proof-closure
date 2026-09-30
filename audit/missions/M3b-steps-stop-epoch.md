# M3b: Step summaries for stopEpoch

Track: Steps. Branch `m3b/steps-stop`. New module
`ParetoCreditVault/Audit/Verity/Source/Steps/StopEpoch.lean`.

## Deliverable
Success characterisation + frame (same shape as M3a) for the generated
`stopEpoch` / `_stopEpoch` (EpochVariant L322-L519) and `stopEpochWithDuration`
(L520), on each path separately:
1. normal stop (no loss, no override): interest settlement, fees split
   (cash vs minted interest, `isInterestMinted`), `lastEpochInterest`,
   `netInterest`, pending withdraw funding, next-epoch APR write;
2. override path (`_interest > 1`, `_interest >= pendingWithdrawFees`,
   next `_newApr == 0`; source L330-349, L371-374) - this is CE-INTEREST-2;
3. registered-loss path (`collectWithdrawFunds`, strategy L411;
   `_lossActiveBasis` L468; `burnStrategyTokens` L589;
   `_forceUpdateAccounting`);
4. close-pool sentinel;
5. `prepareStopEpochWithApr0` (strategy L490) and `_settleApr0` (L545) with
   and without APR0 principal (extend `StepsLinks.prepareStop_noApr0`).
Explicit post-values of every accounting slot read by INTEREST-1, LOSS-1,
APR0-1, PRICE-1. Name convention `Steps.stopEpoch_<path>_success`.
