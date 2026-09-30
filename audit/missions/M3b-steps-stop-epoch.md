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


## M3b-2 composed closure

The generated `_stopEpoch` is factored by `stopEpoch_segments` into literal
continuation-passing segments `stopS0` through `stopS7`. The factor equality is
reflexive; the generated bodies and Verity pin are unchanged. Segment frames
compose into `Steps.stopEpoch_frame` and `Steps.stopEpochWithDuration_frame`,
including the borrower-default catch branch.

Whole successful-execution storage summaries (up to the event/call/returndata
journal) are:

| Path | Theorem | Selection |
| --- | --- | --- |
| Normal cash | `stopEpoch_normal_cash_success` | interest=0, loss=0, APR0 principal=0, cash mode |
| Normal minted | `stopEpoch_normal_minted_success` | interest=0, loss=0, APR0 principal=0, minted mode |
| Close pool | `stopEpoch_close_success` | interest=1, loss=0, APR0 principal=0; generated cash mode |
| Override cash | `stopEpoch_override_cash_success` | interest>1, new APR=0, loss=0, APR0 principal=0, cash mode |
| Override minted | `stopEpoch_override_minted_success` | same override selection, minted mode |
| APR0 cash | `stopEpoch_apr0_cash_success` | interest=0, loss=0, nonzero APR0 principal, cash mode |
| APR0 minted | `stopEpoch_apr0_minted_success` | same APR0 selection, minted mode |
| Registered loss cash | `stopEpoch_loss_cash_success` | interest=0, arbitrary loss, APR0 principal=0, cash mode |
| Registered loss minted | `stopEpoch_loss_minted_success` | same loss selection, minted mode |

Each conclusion is `Jrnl` of an explicit pure output-state function: all storage
is specified, while journals retain their actual generated values. Helpers
prove generated preparation, accrual, successful pull, pending collection,
settlement, finish, and loss burn/forced accounting. Collection covers both
partial recovery funding (with the generated recovery-rate rounding) and full
funding. Loss preview computes pending and active loss from the generated cash
or minted active basis; those values are derived rather than assumed.

Hypotheses are `RefinesPareto` linking executable calls to the generated CDO,
strategy and token implementations; `StopInv` (including the excluded
programmable-borrower scope); named strategy/CDO/token wiring; the path
selections above; and successful execution. Whole value summaries additionally
select a successful borrower pull through named `*PullReady` predicates over
all journal overrides of the proved prefix state. These predicates are
registered as A-M3b2-1 through A-M3b2-5 and A-M3b2-7 through A-M3b2-10.
A-M3b2-6 records the nested CDO total-value view used by APR0 preparation.
Arithmetic checks, recovery initialization checks, APR capping and accounting
branches are obtained from generated execution, not substituted hypotheses.

Explicit slot formulas are in `StopFinishValues` (last net interest, cash fee
cap and residual unclaimed fees, fee split, unscaled and scaled strategy APR),
`StopApr0Values` (cleared principal, updated pending amount and epoch rate),
`StopLossFundingValues` (pending funding and recovery rate), `StopLossPrices`
(forced AA/BB price, NAV and unclaimed fees), and the existing accounting
`Projections`. They accompany the complete output states of each path.
`StopWitness.stopState_normal_run` proves one concrete generated normal cash
execution end to end using kernel-checked stage evaluations.

Remaining scope: value summaries for the borrower-default catch and combinations
of nonzero APR0 principal with override, close, or registered loss are not
claimed by these selections. The composed frame covers those branches.
The full build receipt and axiom transcript are committed under
`audit/receipts/mission-M3b2-<commit>-build.json` and its companion transcript.
