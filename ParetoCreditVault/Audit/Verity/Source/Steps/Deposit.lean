import ParetoCreditVault.Audit.Verity.Source.Steps.RequestLinks

/-!
M3a step-summary entry module.

The generated strategy entry points currently covered are:

* `Steps.requestInstantWithdraw_success` / `Steps.requestInstantWithdraw_frame`;
* `Steps.strategy_requestWithdraw_success` / `Steps.strategy_requestWithdraw_frame`.

The success statements give a complete explicit post-state, abstracting
only events, call journals, and returndata. The frame statements identify
all potentially changed storage keys. Lazy initialization, finalized
recovery, APR-zero settlement, and recipient/sender aliasing are included.
The normal request theorem uses `Steps.RefinesPareto`, agreement with the
faithful responder at registered links, and the strategy-to-CDO wiring.

Remaining M3a obligations: CreditVault `depositAA` / `depositBB`, EpochVariant
`depositDuringEpoch`, and EpochVariant `requestWithdraw`. Their complete
accounting summaries require further generated-body value lemmas for
management-fee accrual, virtual pricing, tranche mint/burn, and committing
contract hops. The existing frame infrastructure does not supply these
values. No successful-execution hypothesis for these helpers is treated as
a substitute for a pre-state accounting formula here.
-/
