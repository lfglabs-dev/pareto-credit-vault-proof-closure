# Mission brief: APR0-1 on the generated model

Goal: prove or falsify APR0-1 on the `verity_contract`-generated model
(`ParetoCreditVault/Audit/Verity/Source/`, Verity pin `6cbcbd51`), with one
Spark build of the full `ParetoCreditVault` library (PID/log/exit receipt) and
no `sorry`/`admit`/`native_decide`/project axiom. Predecessors: PRICE-1,
APR-1, INTEREST-1; the generated model is unchanged since `d8789c1`.

## Owner statement (`audit/guarantees.yaml`, APR0-1)

> Request retains principal once, receives only request epoch's
> realized-interest share. Repeated settlement/later requests/later epochs
> cannot credit twice. Rounded individual interest sums <= bucket allocation;
> identify residue. Separate request epochs, open/settled principal, stored
> rate and per-user rounding. APR0 can have positive realized interest. Claim
> basis distinct from receipt burn when interest never minted as receipts.

Independent predicates (`Audit/Spec/Predicates.lean`):

- `Spec.Apr0PrincipalInterestOnce principalRequested principalCredited
  interestCredited requestEpochRealizedShare` :=
  `principalCredited = principalRequested ∧
   interestCredited ≤ requestEpochRealizedShare`
- `Spec.Apr0StoredRate netInterest principal` :=
  `none` if `principal = 0`, else `some (netInterest * 1e18 / principal)`
- `Spec.Apr0RoundedSumWithinBucket roundedInterests bucketAllocation` :=
  `roundedInterests.sum ≤ bucketAllocation`

## APR0 surface in the pinned source (idle-tranches `54502d16`, `IdleCreditVault.sol`)

| item | where | generated model (`Strategy/IdleCreditVault.lean`) |
|---|---|---|
| open principal | `apr0Users[user].principal` / `principalEpoch` (struct mapping slot 219, words 0/1) | `structMember "apr0Users" user "principal"` / `"principalEpoch"` → `Contracts.structMemberAt 219 {0,1}` |
| settled buckets | `settledPrincipal` / `settledInterest` (words 2/3) | `structMemberAt 219 {2,3}` |
| epoch bucket | `apr0TotalPrincipal` (slot 218) | `getStorage apr0TotalPrincipal` |
| stored rate | `apr0RateByEpoch[epoch]` (slot 220, `Uint256 → Uint256`) | `getMappingUint apr0RateByEpoch` (symbolic `storageMapUint` channel, G2 note) |
| request | `_requestWithdrawApr0` L567-577: settle first, then `principal += amount`, `apr0TotalPrincipal += amount`; stamp `principalEpoch = epochNumber` only when open principal was 0 | `_requestWithdrawApr0` |
| gate | `requestWithdraw` L285: APR0 path iff `unscaledApr == 0 && !isClosed` | same |
| stop split | `prepareStopEpochWithApr0` L490-541: if bucket empty, return; if `unscaledApr ≠ 0`, revert; else if `_expInterest > 1` and `> pendingFees`, `gross = netFees * P / (TVL+P)`, `fee = gross * fee / FULL_ALLOC`, `net = gross - fee`, `pendingWithdraws += net`, `apr0RateByEpoch[epochNumber] = net * 1e18 / P`; **always** `apr0TotalPrincipal = 0` | `prepareStopEpochWithApr0` (CDO reads through unbound `IIdleCDOEpochVariant`, G23 stub) |
| settle | `_settleApr0` L545-565: no-op if `principal == 0` or `principalEpoch >= epochNumber`; else `settledPrincipal += principal`, `settledInterest += principal * rate / 1e18` if rate ≠ 0, then clear open principal/epoch | `_settleApr0` |
| funded claim | `_claimFundedWithdrawRequest` L319-350: settle, pay `normal + settledPrincipal + openPrincipal + settledInterest`, **burn** `normal + settledPrincipal + openPrincipal` (interest has no receipt) | `_claimFundedWithdrawRequest` |
| default/loss claim amounts | `_withdrawClaimAmountsForEpoch` L862-881: `claimBasis = normal + apr0Principal + floor(principal * rate / 1e18)`, `burnAmount = normal + apr0Principal` | `_withdrawClaimAmountsForEpoch` |

Replaying the owner clauses on the pin: `_settleApr0` moves principal from the
open word to `settledPrincipal` (same amount, not duplicated) and credits
interest from `apr0RateByEpoch[principalEpoch]` only; a second call is a no-op
because `principal == 0`. `prepareStopEpochWithApr0` closes the epoch bucket
(`apr0TotalPrincipal = 0`) so a later stop cannot store a second rate against
the same principal. Per-user interest is `floor(principal * storedRate / 1e18)`
with `storedRate = floor(net * 1e18 / P)`. APR0 interest can be positive
whenever `net > 0`. Claim basis includes interest; the receipt burn does not
(L343 / L405).

## Result 1: independent-domain arithmetic (`Spec/Apr0Arithmetic.lean`)

| name | statement |
|---|---|
| `storedRate_of_positive_principal` | `Apr0StoredRate I P = some (I * 1e18 / P)` for `P ≠ 0` |
| `storedRate_zero_principal` | `Apr0StoredRate I 0 = none` (source reverts on `P = 0` at the rate write) |
| `per_user_interest` | `floor(p * floor(I * 1e18 / P) / 1e18)` |
| `rounded_sum_le_bucket` | for any finite list of principals summing to `P > 0`, the sum of per-user rounded interests is `≤ I`; residue `I - sum` is identified |
| `apr0_once_of_rate` | `Apr0PrincipalInterestOnce p p (p * R / 1e18) (p * R / 1e18)` |
| `claim_basis_ne_burn_of_positive_interest` | when realized interest `i > 0`, claim `p + i` differs from receipt burn `p` |
| `positive_realized_interest` | witness `I = 100, P = 1000` gives per-user interest 10 on `p = 100` (`R = 1e17`) |
| `residue_witness` | three equal principals of 1, `I = 100`: each gets 33, sum 99, residue 1 |

No theorem here claims APR0-1 of the generated model.

## Result 2: generated-model helpers (`Source/Apr0.lean`)

Kernel evaluations of the generated `_settleApr0` and
`_withdrawClaimAmountsForEpoch` (no CDO hop; no `startEpoch`/`stopEpoch`
`decide`):

| name | statement |
|---|---|
| `settle_credits_principal_once` | concrete user with open principal 1000 at epoch 1, `epochNumber = 2`, rate `5e16`: `_settleApr0` succeeds and yields settledPrincipal 1000, open principal 0, settledInterest 50 |
| `settle_second_call_is_noop` | a second `_settleApr0` on that post-state leaves the four words unchanged (cannot credit twice) |
| `claim_amounts_interest_not_burned` | `_withdrawClaimAmountsForEpoch` on the pre-settle state with that rate returns `claimBasis = 1050`, `burnAmount = 1000` |
| `apr0_once_generated` | `Spec.Apr0PrincipalInterestOnce 1000 1000 50 50` from those readings |
| `apr0_positive_realized` | settled interest 50 > 0 |

Symbolic unfolding of `_settleApr0` / `prepareStopEpochWithApr0` across
hashed struct slots is not in this slice (G2: rate lives on the symbolic
`storageMapUint` channel; struct members on keccak `.slot`). Full
`prepareStopEpochWithApr0` (CDO interface stubs, G23) and the funded-claim
ERC-20 hop are OPEN.

## Not covered (OPEN obligations)

- Kernel/`simp` evaluation of generated `prepareStopEpochWithApr0` (unbound CDO
  views, G23) and of `_claimFundedWithdrawRequest` (ERC-20 `_safeTransfer`)
- Multi-user generated-model ghost sum tied to `apr0Users` (needs
  `solidityMappingSlot_injective` if distinct-key separation is used; G2)
- Later-epoch `_requestWithdrawApr0` after a still-open previous epoch
  (`principalEpoch` is not restamped while open principal ≠ 0 — source L571-573)
- Loss-adjusted / defaulted / post-default APR0 claim buckets (CLAIM-1 / LOSS-1)
- Interaction with A7 (manager `setAprs` mid-epoch can make `unscaledApr ≠ 0`
  and cause `prepareStopEpochWithApr0` to revert while the bucket is open)

## Status

APR0-1: OPEN, start fragment machine-checked: independent-domain stored
rate / per-user rounding / residue / principal-once / claim-vs-burn lemmas
plus generated-model kernel witnesses of `_settleApr0` (once, and idempotent)
and `_withdrawClaimAmountsForEpoch` (claim basis includes interest, burn does
not). Spark build 18 at `<LEAN-SHA>` (job `<JOB>`, exit 0, receipt
`audit/receipts/dgx-source-lib-build-<LEAN-SHA>.json`).

## Build table

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| 18 | `ParetoCreditVault` (full library incl. `Spec/Apr0Arithmetic`, `Source/Apr0`) | *(pending)* | | | |
