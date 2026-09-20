# Mission brief: PRICE-1 on the generated model

Goal: a machine-checked PRICE-1 result on the `verity_contract`-generated
model under `ParetoCreditVault/Audit/Verity/Source/` (Verity pin `6cbcbd51`),
delivered as a theorem, a labeled counterexample, or a named-assumption
theorem, with one Spark build (PID/log/exit receipt) and no
`sorry`/`admit`/`native_decide`/project axiom. Predecessors:
`closure-gate1-parity.md` (16 Gate-1 lemmas on the generated model, hand-written
world deleted at `a18c942`), `closure-source-model-builds.md` (build route).

## Owner statement (`audit/guarantees.yaml`, PRICE-1)

> For initialized nonempty tranches, included epoch/accounting transitions do
> not reduce tranche prices except manager-registered loss or hard-default
> finalization. NAV updates, saved prices and virtual observations follow
> share/NAV and rounding policy. Distinguish saved/virtual, empty/wiped,
> ordinary/forced accounting, supply changes. Include relevant
> fees/deposits/write-offs. Derive coherent checkpoint relationship rather than
> unjustified exact NAV/price equality. Prove useful non-loss lemmas on
> independent domain, but if other reductions exist reproduce them and retain
> primary counterexample; weaker lemmas do not establish original exception
> restriction.

Independent predicate: `Spec.PricePreservation` (`Audit/Spec/Predicates.lean`),
parametric in the step relation, the "initialized nonempty" observation, the
price observation and the two permitted-reduction relations.

## Where prices move in the pinned source (idle-tranches `54502d1`)

Saved prices `priceAA`/`priceBB` (IdleCDOStorage slots 220/221) are written
only by `IdleCDOCreditVault._updateAccounting` (L222-249). Tranche NAVs
`lastNAVAA`/`lastNAVBB` (slots 222/223) are written by `_updateAccounting`,
`_mintShares` (L355-363), `_withdrawOps` (L369-382) and
`IdleCDOEpochVariant.finalizeDefault` (L209-210). The recomputation is
`_virtualPriceAux` (L287-337), whose L336 formula is
`uint256(int256(_lastTrancheNAV) + _totalTrancheGain) * ONE_TRANCHE_TOKEN / trancheSupply`.

| entry point (epoch variant) | accounting call | ordinary / forced | exception in the owner statement |
|---|---|---|---|
| `_deposit` (L644-650, parent L191-212) | `_updateAccounting` | ordinary | none |
| `depositDuringEpoch` (L654-720) | `_updateAccounting` | ordinary | none |
| `requestWithdraw` (L724-...) | `_updateAccounting` | ordinary | none |
| `startEpoch` (L233-304) | `_updateAccounting` | ordinary | none |
| `_stopEpoch` success path (L436) | `_updateAccounting` | ordinary | none |
| `_stopEpoch` with `_lossAmount != 0` (L496-500) | `burnStrategyTokens` then `_forceUpdateAccounting` | forced | manager-registered loss |
| `finalizeDefault` (L194-224) | NAV rewrite then `_forceUpdateAccounting` | forced | hard-default finalization |
| `updateAccounting()` (L157-161, owner/guardian) | `_forceUpdateAccounting` | forced | none |

Inside `_updateAccounting` the order is: `_accrueManagementFee()` (L552-555:
`unclaimedFees += _managedContractValue() * managementFee * (block.timestamp - latestHarvestBlock) / 3153600000000`),
then `nav = getContractValue()` (L125-128: strategy-token balance + token
balance `- unclaimedFees`), then the two `_virtualPriceAux` calls. So the
management fee accrued since the last harvest is subtracted from `nav`
before the gain `nav - lastNAV` is computed. On an AA-only vault
(`lastNAVBB = 0`, hence `_lastNAV == _lastTrancheNAV` for AA, L321-322) the
whole signed gain goes to AA, and a negative gain lowers `priceAA`.

## Result: primary counterexample (management-fee accrual)

CE-1: an ordinary accounting step reduces the saved AA price with no
manager-registered loss and no default finalization. On the generated model,
`Source/Price1.lean` builds a concrete pre-state `preState` (AA-only vault:
`trancheAPRSplitRatio = FULL_ALLOC`, `lastNAVBB = 0`; `managementFee = 2000`
= 2%/year, the maximum allowed by `setFeeParams`; `skipDefaultCheck = 0`;
`latestHarvestBlock = 0`; `block.timestamp = 365 days`; `lastNAVAA` equal to
the model's own `getContractValue` reading, so the vault is at a zero-delta
checkpoint before the fee; `priceAA` equal to the floor NAV per share of that
checkpoint) and runs the generated `IdleCDOCreditVault._updateAccounting`.
The witnesses (kernel evaluation by `decide`, the pattern already used by
`Source/MutationWitness.lean`) establish:

- `ce1_step_succeeds_without_shutdown`: the step returns `success false`
  (no `Default()` revert, `shutdown = false`);
- `management_fee_reduces_priceAA`: the post-state `priceAA` is strictly
  below the pre-state `priceAA`;
- `ce1_exists_reduction`: the same fact as an existential over the post-state;
- `price1_exception_restriction_refuted`: `¬ Spec.PricePreservation step
  initializedNonemptyAA priceAAOf noLossInStep noDefaultInStep`, where `step`
  is the generated `_updateAccounting` transition, `initializedNonemptyAA` is
  "saved AA price nonzero" (the tranche supply read by the model is nonzero),
  the price observation is the `priceAA` word, and the two exception relations
  are `False` because a bare `_updateAccounting` step neither burns strategy
  tokens (the manager-registered loss path, `_stopEpoch` L496-500) nor runs
  `finalizeDefault`.

The pinned Solidity has the same order of operations (L222-236, L552-555,
L125-128), so the counterexample transfers to the source: any
`requestWithdraw`, `depositDuringEpoch`, `_deposit` or `updateAccounting()`
after time has elapsed since `latestHarvestBlock` on a vault with a nonzero
`managementFee` lowers `priceAA` by the accrued fee. This is a fee, not a
loss or a default, so the exception restriction as stated does not hold.
Per the owner statement it is retained as the primary counterexample; the
refined restriction (reductions only by registered loss, default
finalization, or management-fee accrual) is the target of a future theorem.

Domain remarks: the AA-only path is the primary domain (client answer 3).
The tranche supply and the token balances come from the executable adversary
stub (`AdversaryModel.stub`: response word = linked name length + calldata
words); with `thisAddress = 10^12` the stub balances are about 10^12
underlying units and the stub supply is 26, which keeps the arithmetic in
range. The counterexample does not depend on those values: `preState` is
built from the model's own readings, and the reduction is the floor of
`(lastNAVAA - accrued) * 1e18 / supply` against the floor of
`lastNAVAA * 1e18 / supply` with `accrued * 1e18 ≥ supply`
(`Spec.PriceArithmetic.virtualPrice_lt_saved_of_loss`).

## Non-loss lemmas on the independent domain (`Audit/Spec/PriceArithmetic.lean`)

Imports only `Audit/Spec/Units`; no implementation body is mentioned.

| lemma | statement |
|---|---|
| `virtualPrice_ge_saved_of_nonneg_gain` | from a coherent checkpoint `saved * supply ≤ lastTrancheNAV * 1e18` and `0 < supply`, `saved ≤ (lastTrancheNAV + gain) * 1e18 / supply` for every gain (the L336 formula in the non-loss branch never goes below the saved price) |
| `virtualPrice_lt_saved_of_loss` | if `saved = lastTrancheNAV * 1e18 / supply` and a deduction `loss ≤ lastTrancheNAV` is worth at least one price unit (`supply ≤ loss * 1e18`), then `(lastTrancheNAV - loss) * 1e18 / supply < saved` (the reduction mechanism of CE-1) |
| `savedPriceCoherent_mint` | minting `amount * 1e18 / saved` shares against `amount` underlyings (`_mintSharesAtCurrPrice`, `_mintShares`) preserves the checkpoint relation |
| `savedPriceCoherent_burn` | burning `shares` against `shares * saved / 1e18` underlyings (`_withdrawOps`, `_trancheToUnderlyings`) preserves the checkpoint relation |

The checkpoint relation is the "coherent checkpoint relationship" asked for
by the owner statement: saved price times supply is at most NAV times 1e18;
`_updateAccounting` re-establishes it by construction (floor division), and
the two supply-changing operations preserve it. Exact price-times-supply
equality is not assumed anywhere.

## Generated-model witnesses of the non-loss behaviour (`Source/Price1.lean`)

- `positive_gain_keeps_or_raises_priceAA`: on `preState`, `_virtualPriceAux`
  with `nav > lastNAV` returns a price at or above the saved price;
- `zero_delta_keeps_saved_price`: with `nav = lastNAV` and ordinary
  accounting (`skipDefaultCheck = 0`) it returns the saved price unchanged
  (L309);
- `no_management_fee_keeps_priceAA`: the CE-1 step with `managementFee = 0`
  leaves `priceAA` unchanged.

These are concrete evaluations of the generated bodies, not general
theorems; the general non-loss theorem on the generated `_virtualPriceAux`
(symbolic, under a named no-fee-accrual assumption) is the next slice.

## Status

PRICE-1: OPEN with a machine-checked primary COUNTEREXAMPLE on the generated
model (CE-1, management-fee accrual; Spark build 11, job `9ce49f65`, exit 0) and machine-checked non-loss lemmas on
the independent domain. The exception restriction "except manager-registered
loss or hard-default finalization" does not hold for the pinned source; a
refined statement adding management-fee accrual is the candidate theorem.
Not covered yet: BB path (secondary domain), forced accounting after a loss
(`_forceUpdateAccounting` with `skipDefaultCheck = 1`), the wiped-tranche
`priceAA = 0` branch (L244), and the symbolic non-loss theorem.

## Build table

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| 10 | `ParetoCreditVault` (full library incl. `Spec/PriceArithmetic`, `Source/Price1`) | `cfa573e` | `2761f67d` | 1 (34 min; parse error `Source/Price1.lean:136`: a `cases` alternative named `revert`, a tactic keyword; every other module green) | `dgx-source-lib-build-cfa573e-failed.json` |
| 11 | `ParetoCreditVault` (same, alternative rewritten as a term-level `match`) | `b9344ff` | `9ce49f65` | 0 (34 min; 1259 jobs; 17/17 `#check_contract`; CE-1 witnesses, `price1_exception_restriction_refuted` and the four `PriceArithmetic` lemmas listed in `Source/Axioms.lean` with `propext`/`Quot.sound`/`Classical.choice` only) | `dgx-source-lib-build-b9344ff.json` |
