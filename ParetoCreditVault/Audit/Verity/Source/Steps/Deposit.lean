import ParetoCreditVault.Audit.Verity.Source.Steps.RequestLinks
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochDepositEntry

/-!
M3a step-summary entry module.

Strategy entry points (part 1, PR #6):

* `Steps.requestInstantWithdraw_success` / `Steps.requestInstantWithdraw_frame`;
* `Steps.strategy_requestWithdraw_success` / `Steps.strategy_requestWithdraw_frame`.

CDO entry points (part 2), all on the generated model, for every pre-state satisfying the deployment
wiring `Steps.CdoWired` and every call context refining `Links.paretoCtx` (`Steps.RefinesPareto`):

* shared accounting: `Steps.updateAccounting_success` / `Steps.epochUpdateAccounting_success`
  (explicit `Steps.updateAccountingState`), with the value functions `Steps.uaNav`, `Steps.uaAA`,
  `Steps.uaBB`, `Steps.uaNewNavAA` / `uaNewNavBB`, `Steps.uaShutdown`, `Steps.uaUnclaimedFees`,
  `Steps.accruedManagementFees` and `Steps.virtualPriceValue`;
* CreditVault `depositAA` / `depositBB`: `Steps.depositAA_success` / `_frame`,
  `Steps.depositBB_success` / `_frame`;
* deployed `depositAA` / `depositBB` over the epoch `_deposit`: `Steps.epochDepositAA_success` / `_frame`,
  `Steps.epochDepositBB_success` / `_frame` (keyring unset, `A-M3a-1`);
* `IdleCDOEpochVariant.requestWithdraw`: `Steps.cdo_requestWithdraw_success` / `_frame`, transporting
  `Steps.strategy_requestWithdraw_success` and `Steps.requestInstantWithdraw_success` through the
  CDO-to-strategy hop;
* `IdleCDOEpochVariant.depositDuringEpoch`: `Steps.depositDuringEpoch_success` / `_frame`.

Every success theorem gives the explicit post-state up to events, call journal and returndata
(`Steps.Jrnl`); every frame theorem lists the storage keys that may change. `Steps.Projections`
reads single channels (saved NAVs, prices, unclaimed fees, expected epoch interest, the signed
adjustment, pending withdraw fees, tranche supplies, strategy `pendingWithdraws`) with named slot
constants, `Steps.Witness` gives a concrete state on which each success theorem's hypotheses hold and
the generated body succeeds, and `Steps.Witness.requestWithdraw_adjustment_wrap_finding` records that
the generated `requestWithdraw` adds the signed adjustment with a checked *unsigned* add.
-/
