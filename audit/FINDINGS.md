# Pareto Credit Vault — findings, PR #112 remediations (`508955c350`), and residual review

Updated target source: Idle-Labs/idle-tranches `508955c350a2094c6f9a83617b57e96bb5d305ba` (PR #112 `fixes-and-updated`, vendored in `reference/solidity/`), updated from `2ac4eab34d72478a3914ead646e1834976f37427`, `440fe500bf1c0bab0b6c09100a701e849d016c97`, and `54502d162e58fef706e7c3dfd24e59c442ae5576`. Primary scope is AA-only vaults; BB is secondary. Prefunded and programmable-borrower vaults are excluded (`isProgrammableBorrower = false`).

## Remediation & New Findings Summary (`508955c350`)

| ID | Severity | Status at `508955c350` | Notes / Evidence |
|---|---|---|---|
| `CE-1` | Informational | **Expected / Waived at Epoch 0** | Confirmed expected by client; `epochNumber() == 0` waives management fees before the first epoch completes |
| `CE-1b` (`MGMT-BB-1`) | Low | **Fixed** (`2761852`, `45d3c04`, `508955c350`) | Pro-rata `AA`/`BB` management-fee split in `_virtualPriceAux` + `pendingManagementFees` (`Guarantees.price1_managementFee_pro_rata_split_witness`, `Price1ManagementFeeBB.t.sol`); `508955c350` further moves performance-fee booking out of `_updateAccounting`/`_virtualPriceAux` into `_stopEpoch` / `_projectedTrancheNAV` and checkpoints `_updateAccounting()` in `startEpoch` before `public openingUnclaimedFees` |
| `CE-1c` (`MGMT-BB-2/3`) | Medium | **Fixed** (`2761852`) | Pro-rata `bbFee <= bbNav` prevents fee-only `BB` wipeout and spurious `Default()` revert (`Guarantees.price1_managementFee_tiny_BB_survives_witness`) |
| `CE-4` | Medium / Low | **Mitigated** (`293bca5`, `6180728`) | Exact `lastNAV * ONE_TRANCHE_TOKEN` in `_mintShares`/`_trancheToUnderlyings`, `_projectedTrancheNAV`, blocked under `isAYSActive == true` (`Price1DepositDuringEpoch.t.sol`) |
| `CE-APR-1` | Medium | **Fixed** (`6703f28`) | `IdleCreditVault._setApr` reverts `NotAllowed()` when `idleCDO != address(0)` and `isEpochRunning()` (`Guarantees.apr1_manager_setApr_reverts_while_running`) |
| `CE-INTEREST-2` | Informational | **Acknowledged by Design** | Intended manager override for `_lossAmount == 0` (blocked when `_lossAmount != 0`) |
| `LOSS-ORDER-1` | Low / Info | **Fixed** (`120e8da`, `ccdd105`, `e09407e`, `f9443cc`) | `_stopEpoch` with `_lossAmount != 0` skips gross-interest settlement & fee minting; `writeOffDeposit` prorates interest and clamps `expectedEpochInterest` at `feeFloor` |
| `CE-UPGRADE-1` | Operational | **Resolved Operationally** | Live vault upgrades completed under no-default conditions |
| **`FEE-OVERDUE-1`** | **Informational** | **By Design (Continuous Fees)** | Once `epochNumber() >= 1`, `_calculateManagementFee` (`IdleCDOCreditVault.sol:575-579`) and `impliedVirtualPrice` (`IdleCreditVaultImpliedPrice.sol:35-39`) accrue management fees continuously over elapsed time, including during buffer periods and past `epochEndDate` if `stopEpoch` is delayed (`Price1FeeAccrual.t.sol`); confirmed expected by client |
| **`APR-BUFFER-BYPASS-1`** | **Low (New)** | **Fixed** (`2ac4eab34d`, preserved at `508955c350`) | Commit `2ac4eab34d` removes the public 1-arg `IdleCreditVault.setApr` entrypoint in favor of `internal` `_setApr`, so external buffer updates must use paired `setAprs` or `setAprsWithBuffer` which write `unscaledApr` first (`Guarantees.apr1_internal_setApr_buffer_witness` characterizes the isolated internal helper; `Apr1Counterexample.t.sol`) |
| **`FACTORY-GOV-1`** | **Low (New)** | **Open at `508955c350`** | `IdleCreditVaultFactory.sol`: immutable `DEPLOYER` (`L27, 364-371`) cannot be revoked without proxy upgrade; `_checkMinimumFees` (`L333`) uses `&&` so a single zero floor permits `0/0` fee deployments; `DEFAULT_FEE_SPLIT = 0` |
| **`KEYRING-ADMIN-1`** | **Low / Info (New)** | **By Design** | `IdleCreditVaultFactory._finalizeKeyringAdmin` transfers `KeyringIdleWhitelist` admin to vault `manager`, permitting `setWhitelistStatus` KYC overrides |
| **`WRITE-OFF-AYS-1`** | **Low / Info (New)** | **Open at `508955c350`** | `writeOffDeposit` -> `_withdrawOps` (`IdleCDOEpochVariant.sol:974`) still updates `trancheAPRSplitRatio` mid-epoch when `isAYSActive == true` |
| **`A-P2` Backing Closure** | **Formal Proof (Closed)** | **Proved at `508955c350` (`0 pending`)** | All 9 `Pending.Backing*` obligations (`B0`–`B8`) proved (`Guarantees.backing_all_obligations`) and wired into `Guarantees.price1_backed_lifecycle_episode` (`BackingAll.lean`). Minimal operator-approved premises (`SPEC-CHANGES.md` §9.1) are each backed by a kernel-checked counterexample to the unpremised statement (`BackingShardAccounting`, `BackingShardStart`, `BackingShardStop`, `BackingShardDeposit`, `BackingShardRequest`, `BackingRequestPremiseCE`, `BackingRequestSelfCE`, `BackingShardFinalize`). |

---

## Historical `54502d1` Findings Detail (Pre-PR #112 Baseline)

Source baseline for historical line numbers below: Idle-Labs/idle-tranches `54502d162e58fef706e7c3dfd24e59c442ae5576`.

## CE-1 — Management-fee accrual lowers saved AA price

**Source.** `contracts/IdleCDOCreditVault.sol`: `_updateAccounting` L222–249,
`_accrueManagementFee` L552–555, `getContractValue` L125–128,
`_virtualPriceAux` L287–337 (AA-only allocation L321–322).

**Impact.** Time-based fees are added to `unclaimedFees` before net asset
value and saved price are recomputed. An ordinary deposit after 30 days
with a 2% annual management fee lowers saved AA price by approximately
0.164%, without a registered loss or default. This contradicts the original
exception list, but is the expected economic cost of the configured fee.

**Severity: Informational.** This is a specification mismatch, not evidence
of unintended fee extraction. Removing fee accrual to satisfy the original
property would change the product's intended charging policy.

**Lean evidence.** In namespace `ParetoCreditVault.Audit.Verity.Source.Price1`
(`Source/Price1.lean`): `management_fee_reduces_priceAA`,
`price1_exception_restriction_refuted`, `ce1_within_revised_exceptions`,
`no_management_fee_keeps_priceAA`. The first two refute the original
restriction on the generated model; the third classifies CE-1 under the
management-fee exception. In `Source/Price1Proof.lean`, namespace
`ParetoCreditVault.Audit.Verity.Source.Price1Proof`,
`price1_revised_under_assumptions` proves the revised accounting-step
statement under A-P1/A-P2/A-P3. It does not prove those assumptions persist
through every entry point; CE-4 is a concrete obstacle.

**Forge replay.** `Price1FeeAccrual.t.sol`:
`test_CE_1_managementFeeAccrualLowersPriceAA` and
`test_CE_1_noManagementFeeKeepsPriceAA`.

**Recommendation.** Restate: “A saved AA price reduction at an accounting
step requires registered loss, default finalization, or positive management-fee
accrual, provided the backed share/NAV checkpoint and the named arithmetic
and fee assumptions hold.” Do not promote this conditional step property to
an unconditional episode guarantee until CE-4 and invariant preservation
are resolved. Performance fees on positive gains are not an extra exception.
No Solidity patch or artificial “fixed” replay is proposed for intended
fee behavior; the existing fee/no-fee pair is the regression evidence.

## CE-4 — Mid-epoch shares can exceed the backed price checkpoint

**Source.** `contracts/IdleCDOEpochVariant.sol`: `depositDuringEpoch`
L656–733, interest calculation L691–697, tranche allocation L699–717,
mint formula L718–725; junior request adjustment L773–784 and start
consumption L260–263; owner/guardian forced accounting L157–161.
`contracts/IdleCDOCreditVault.sol`: `_mintShares` L355–363,
zero-delta branch L309 and recomputed price L336.

**Impact.** A mid-epoch deposit mints shares using expected final NAV and
prorated interest, but credits only deposited principal to `lastNAVAA/BB`.
The resulting supply can violate A-P1:
`savedPrice * supply <= savedNAV * 1e18`. Ordinary zero-delta accounting
keeps the old price, masking the inconsistency; a later forced accounting
exposes the lower actual NAV per share.

The AA-only rounding replay seeds `1e18 + 3` units and deposits `11e18`
at epoch start. Integer rounding alone produces the violation. A separate
BB-enabled replay deposits 900 AA / 100 BB, requests all BB before start,
then deposits 900 AA during the epoch. The negative junior
`interestForOverUnderPerformance` adjustment reduces expected interest
for existing holders relative to the new deposit's credit. The original
replay shows a price reduction above 1 bp, observed in the 1–10 bp range.
This range describes the example, not a proved global bound. Neither replay
requires loss, default or fees. The mid-epoch deposit must be enabled and
forced accounting is privileged.

**Severity: Medium for the junior-adjustment case, Low for the demonstrated
AA-only rounding case.** The former materially dilutes the saved-price
checkpoint in the secondary domain. AA-only evidence here is rounding-scale;
the existing 1 ppm fuzz assertion is a sampled bound, not a theorem or a
bound on BB-enabled configurations.

**Lean evidence and limit.** There is no CE-4-specific Lean counterexample
declaration in this tree. `ParetoCreditVault.Audit.Verity.Source.Price1Proof.price1_revised_under_assumptions`
is the related conditional result; it cannot discharge A-P1 preservation.
The generated body `ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant.depositDuringEpoch`
is present, but its presence is not a proof of the replay. CE-4 is supported
by the source trace and executable Forge witnesses below, not an invented
Lean theorem.

**Forge replay.** `Price1DepositDuringEpoch.t.sol`:
`test_CE_4_forcedAccountingAfterMidEpochDepositLowersPriceAA`,
`test_CE_4_materialDropWithJuniorAdjustment`, and
`testFuzz_dde_forcedAccounting_dropIsRoundingOnly`.

**Scope nuances (Forge, same file).**

* *AYS.* `depositDuringEpoch` rejects every call while `isAYSActive` is true
  (L665): `test_CE_4_depositDuringEpochRevertsWhenAYSActive`. CE-4 requires
  the fixed-split configuration (`_additionalInit` L69 default). The owner can
  toggle AYS with `setIsAYSActive` (no running-epoch guard); the control in
  the test shows the same call then succeeds.
* *Manual forced accounting does not change mint or payout.* With
  `managementFee == 0`, fee 0 and AA-only,
  `test_CE_4_manualUpdateLowersSavedPriceButNotMintOrPayout` runs the
  rounding seed twice, with and without an owner `updateAccounting()` right
  after the first mid-epoch deposit. The manual call lowers saved `priceAA`
  (1e18 → 1e18 − 1 wei). A later `depositDuringEpoch` mints the same shares,
  `stopEpoch` yields the same `priceAA` and `lastNAVAA`, and every holder's
  `requestWithdraw` receipt is identical. Reason: the mint formula (L717–724)
  reads `lastNAVAA` and supply, not `priceAA`, and settlement (L436) recomputes
  `(lastNAVAA + gain) / supply`. In this configuration the CE-4 effect is a
  transient saved-price observation, not a value transfer. This sample does
  not cover the BB junior-adjustment variant or fee-bearing vaults.
* *Management fee removes the "privileged call" prerequisite.* With
  `managementFee > 0`, every `depositDuringEpoch` runs `_updateAccounting`
  (L682) on a NAV reduced by the fee accrued since the last step, so
  `totalGain < 0` bypasses the zero-delta keep-price branch (L309) and L336
  recomputes NAV per current share. No owner/guardian call is required.
  `test_CE_4_managementFeeSecondDepositDuringEpochRepricesWithoutManualUpdate`
  shows both directions: (a) after the CE-4 rounding seed (A-P1 broken) the
  second ordinary deposit lowers `priceAA` (1e18 → 0.999726e18, 2%/yr fee over
  5 days, the drop including the CE-4 gap); (b) when the first deposit happens
  5 days into the epoch (the depositor pays for elapsed interest, A-P1 holds
  with slack) the second deposit *raises* `priceAA` (0.999726e18 →
  1.000133e18) on a step whose only NAV change is a fee. Saved `priceAA` is
  therefore not monotone in either direction across fee-bearing mid-epoch
  deposits; the CE-1 exception describes the fee but not this checkpoint
  re-basing.

**Fix evaluation.** Crediting NAV by at least `ceil(minted * savedPrice / 1e18)`
restores A-P1 immediately, but does not create assets. In the AA-only replay,
saved NAV then exceeds `getContractValue`; the next forced accounting
recognizes the difference and still lowers price. The isolated, explicitly
rejected `CE-4-NAV-only-rejected.patch` and
`test_CE_4_evaluation_navCreditAloneStillLowersPrice` demonstrate this failure.
Do not ship that patch or mint unbacked strategy tokens to conceal it.

The viable minimal candidate, `CE-4.patch`, keeps principal-backed NAV
credit unchanged and limits proposed shares to:

```
maxMinted = max(floor((savedNAV + amount) * 1e18 / savedPrice) - supply, 0)
minted = min(originalMinted, maxMinted)
```

If the resulting `minted` is zero, the patched deposit reverts with the
contract's existing `NotAllowed` idiom (`_checkNotAllowed(_minted == 0)`), so
the transfer already pulled from the depositor is rolled back. This covers
both the cap-to-zero branch (`maxSupply <= supply`, reachable only from an
already overvalued checkpoint) and a dust deposit whose proposed shares floor
to zero; the original code accepts the latter for zero shares.

This treats AA and BB consistently, leaves the original mint/interest
calculation unchanged when the checkpoint permits it, and removes both
replayed reductions. **Product tradeoff:** in capped cases the new depositor
receives fewer shares than the original promised prorated-interest formula;
existing holders retain that value. This is a candidate for client review,
not an assertion that both incompatible economic promises can be preserved.

**User-visible slippage.** The cap depends on the saved NAV, saved price and
supply at execution time, which the depositor cannot fix when signing. The
shortfall versus the quoted formula is therefore a slippage effect borne by
the depositor. When the cap binds and A-P1 held before the deposit, the
shortfall is at most one share of rounding (`minted * savedPrice / 1e18 >=
amount - savedPrice / 1e18 - 1`); larger deviations from the prorated quote
arise when the uncapped formula would have over-minted (the junior-adjustment
case). We recommend the client add a `minShares` (minimum shares out)
parameter to `depositDuringEpoch`, or an equivalent router-level check, so
depositors can bound this effect. The candidate patch deliberately does not
change the function signature.
To retain the original discounted-share entitlement, the protocol instead
needs an explicitly backed receivable model and revised accounting (including
settlement and default), or must accept and specify the price exception.
That broader change is not represented as a minimal fix here.

**Patched-copy tests.** `fixes/Price1Fixed.t.sol`:
`test_CE_4_fixed_roundingDepositPreservesPriceAA`,
`test_CE_4_fixed_juniorAdjustmentPreservesPriceAA`,
`testFuzz_CE_4_fixed_noPriceDrop` (1,000 runs),
`test_CE_4_fixed_normalAAAndBBDepositsMatchOriginal`,
`test_CE_4_fixed_dustDepositRevertsInsteadOfZeroShares`, and
`test_CE_4_fixed_capToZeroReverts`. Every deposit asserts `minted > 0`,
`minted <= maxMinted`, and that the minted shares at the saved price are worth
at least the prorated principal
`amount * (remaining + buffer) / (duration + buffer)` up to
`eps = savedPrice / 1e18 + 2 + amount / 1e12` (share and interest flooring
plus the saved price's `< 1e-18` relative rounding); at epoch start this is
`amount - eps`. The two replayed cases also assert the cap binds exactly and
the one-share shortfall bound above. The normal-deposit test compares
original and patched deposits, including shares, saved price, NAV, expected
interest and successful settlement. The zero-share tests check that the
patched copy reverts and leaves the depositor's balance, supply and NAV
unchanged; the cap-to-zero state is forced synthetically (saved price
written via storage), since it requires a pre-existing A-P1 violation. These
are bounded regression tests, not a new universal Lean invariant.

## CE-APR-1 — Permitted setters change inputs of a running epoch (Remediated at `6703f28` & `2ac4eab34d`)

**Source.** `contracts/strategies/idle/IdleCreditVault.sol`: `setAprs`
L206–210, `setAprsWithBuffer` L217–220, `_setApr` L224–236,
`getApr` L179–181. CDO reader: `contracts/IdleCDOCreditVault.sol`
L610–612. Running-epoch consumers in `contracts/IdleCDOEpochVariant.sol`:
`_calcInterest` L800–802, deposits L691–697, withdrawal quotes L865/L875;
cached start interest L260–263.

**Historical Impact (at `54502d1`).** An authorized manager could raise or lower live APR after start.
Subsequent deposits and withdrawal quotes used the changed rate while cached
expected interest still reflected the original rate. The original replay
moved an in-cap 10% initial rate to 19%; authorization and maximum-rate
checks succeeded and the epoch remained running.

**Remediation in PR #112 (`6703f28` & `2ac4eab34d`).** Commit `6703f28` added `if (_cdo != address(0) && msg.sender != _cdo && IIdleCDOEpochVariant(_cdo).isEpochRunning()) revert NotAllowed()` to `IdleCreditVault.setApr` and updated `_stopEpoch` so CDO-origin APR updates during epoch rollover succeed. Commit `2ac4eab34d` subsequently changed `setApr(uint256)` from `public` to `_setApr(uint256) internal` (L224–236), closing `APR-BUFFER-BYPASS-1` so external callers during the buffer must use paired `setAprs` or `setAprsWithBuffer` (both of which update `unscaledApr` before calling `_setApr`).

**Severity: Medium (Fixed at `6703f28` & `2ac4eab34d`).**

**Complete relevant setter inventory (at `2ac4eab34d`).**

| Setter | Running-epoch role | Status at `2ac4eab34d` / Candidate hardening |
|---|---|---|
| `_setApr` (L224–236) | `internal` helper writing scaled `lastApr`; enforces `!isEpochRunning()` for non-CDO callers | Fixed (`6703f28` + `2ac4eab34d` made `internal`) |
| `setAprs` (L206–210) | Writes `unscaledApr`, then calls `_setApr` (reverts mid-epoch for non-CDO callers, rolling back `unscaledApr`) | Fixed (`6703f28`) |
| `setAprsWithBuffer` (L217–220) | Writes `unscaledApr` and calls `_setApr` (reverts mid-epoch for non-CDO callers) | Fixed (`6703f28`) |
| `setMaxApr` (L198–200) | Does not change live APR, but `_stopEpoch` reads it to cap minted override interest | Candidate defense-in-depth guard (`CE-APR-1.patch`) |
| `setWhitelistedCDO` (L953–956) | Changes the contract whose running flag guards the setters | Candidate defense-in-depth guard (`CE-APR-1.patch`) |
| `setManager` (L185–187) | Changes authorized caller, not rate/cap | No new guard; existing owner control, subsequent setters still guarded |
| `setBorrower` (L191–194) | Changes payer, not rate/cap | No APR guard; role/wiring stability remains in scope assumptions |
| `setCanTransfer` (L947–950) | Only clears deprecated transfer flag | No APR guard; no interest-input write |

Initialization L145–146 also writes APRs, before a running epoch exists.
The CDO's `setEpochParams` L117–125 already rejects running epochs.
Fee/split administration belongs to the separately named A5 fixed-fee and
fixed-duration assumptions; this candidate does not claim to freeze every
administrative input of the entire vault.

**Lean evidence.** Namespace `ParetoCreditVault.Audit.Verity.Source.Apr1`
(`Source/Apr1.lean`): `setApr_nonCdo_running_rolls_back`,
`setAprs_nonCdo_running_rolls_back`, `setAprsWithBuffer_nonCdo_running_rolls_back`,
`ce_manager_setApr_reverts_while_running`, `internal_setApr_buffer_writes_lastApr_preserves_unscaled` (`Guarantees.apr1_internal_setApr_buffer_witness`), and
`apr_used_stable_under_A7`.

**Forge replay.** `Apr1Counterexample.t.sol`:
`test_APR_BUFFER_BYPASS_1_removedSelectorsRejectDuringRunningEpoch`,
`test_CE_APR_1_remediated_setAprsAndSetAprsWithBufferRevertWhileEpochRunning`,
`test_CE_APR_1_remediated_callerCapAndEpochGuardsAllActive`,
`test_CE_APR_1_remediated_midEpochDepositUsesStartOfEpochApr`,
`test_CE_APR_1_remediated_withdrawQuoteAndCachedInterestStayAligned`,
`test_APR_BUFFER_BYPASS_1_removedSelectorsRejectInBufferAndPairedUpdatesWork`.

**Defense-in-depth patch.** `CE-APR-1.patch` adds the wired CDO's
`!isEpochRunning` check to `setMaxApr` and `setWhitelistedCDO` on top of `2ac4eab34d`; bootstrap with no CDO
remains possible. No storage layout is changed.

**Patched-copy tests.** `fixes/Apr1Fixed.t.sol`:
`test_CE_APR_1_fixed_allSettersFrozenAndQuotesUnchanged` tests rejection of `setAprs`, `setAprsWithBuffer`, `setMaxApr`, `setWhitelistedCDO`, and removed `setApr(uint256)`/`_setApr(uint256)` selectors during a running epoch, unchanged scaled/unscaled APR and withdrawal quote, and a deposit
using the original APR; `test_CE_APR_1_fixed_idleSettersAndEpochRolloverWork`
tests idle setter updates and two successful epochs with next-rate updates.

## CE-INTEREST-2 — Fixed-APR interest override checks the next epoch

**Source.** `contracts/IdleCDOEpochVariant.sol`: `_stopEpoch` L330–349,
particularly L348 (`_newApr != 0`); minted-mode cap L377–380.
`contracts/strategies/idle/IdleCreditVault.sol`:
`prepareStopEpochWithApr0` L490–541, particularly L495 (override selection).

**Impact.** Setting next epoch APR to zero permits the manager to replace
fixed-APR interest owed for the epoch being closed. With no pending fees,
the replay substitutes two smallest underlying units for the committed
interest. The borrower pays less and lenders receive less. Cash mode has no
additional lower bound; minted mode's cap is an upper bound, so it does not
prevent underpayment. `_interest == 1` is a separate close-pool sentinel.

**Severity: Medium.** The manager must call settlement, but can erase almost
all committed interest through an otherwise permitted call. The issue is
independent of whether a mid-epoch APR setter was used.

**Lean evidence (controller review replacement).**
The revised `Interest1Stop.interest2_override_refuted` obtains NAV from the
generated `getContractValue` on the actual pre-state. It includes the
independent commitment predicate, `StopInv`, faithful `pareto_refines`, and
A-M3b2-4 override borrower-pull readiness. The complete generated stop with
next APR zero and override 2 credits 2 below the 1,000,000 commitment without
default. The witness does not replay its own preceding start.

A separate `Interest1Stop.Episode.cash_composition` establishes
non-vacuity of normal cash composition by generated start → tick →
depositDuringEpoch → tick → stop with every theorem hypothesis discharged.
It passes the targeted build and axiom audit; it does not establish a historical start for
the override witness. These edits do not validate the patched Solidity.
The old fixed-time composition is replaced by the time-advancing trace.
The shared start-only predicate is restored unchanged; the separate
M5-owned settlement predicate pairs it with actual stop credit. The clean
checkout passes the targeted build and axiom audit. The full-library build at
`9af2bf4` exits 0 (1456 jobs, 405.801 s), with zero sorry warnings
or errors and all 67 Interest axiom entries foundational-only; receipt:
`audit/receipts/mission-M5-9af2bf4-build.json`. The previous 8f11705 receipt
concerns the superseded shared-spec extension.

**Forge replay.** `Interest2Override.t.sol`:
`test_CE_INTEREST_2_overrideBelowCommittedInterest` and
`test_CE_INTEREST_2_overrideNeedsNextAprZero`.

**Recommendation.** `CE-INTEREST-2.patch` keeps the existing guard,
including the pending-fee floor and `_newApr != 0`, and adds
`_strategy.unscaledApr() != 0 || _strategy.getApr() != 0` for the epoch being
closed. An override therefore requires the closing epoch to be APR0 **and**
the next APR to be zero. The next-APR rule is retained because, as the source
comment at L345–346 states, pending withdraw requests account interest gained
in the next epoch; relaxing it would be a separate behavioural change outside
this fix. Unscaled APR is the source's APR0/fixed-APR discriminator (strategy
preparation L506); checking scaled APR too prevents inconsistent
idle-setter configurations from bypassing the restriction. Both reads precede
next-epoch APR installation. Deploy with CE-APR-1: without its freeze, a
manager could first change the closing epoch's unscaled APR to zero. A
start-time snapshot is the alternative if running-epoch configuration changes
must remain allowed.

**Patched-copy tests.** `fixes/Interest2Fixed.t.sol`:
`test_CE_INTEREST_2_fixed_rejectsFixedAprOverrideCashAndMinted` rejects the
same two-unit override in both modes and preserves normal committed interest;
`test_CE_INTEREST_2_fixed_apr0OverrideStillRequiresZeroNextApr` rejects an
override for an APR0 closing epoch when the next APR is positive, then accepts
it with next APR zero and pays the realized interest;
`test_CE_INTEREST_2_fixed_closePoolSentinelUnchanged` preserves principal
recall without counting principal as interest;
`test_CE_INTEREST_2_fixed_inconsistentAprInputsCannotEnableOverride` rejects
an override when either scaled or unscaled closing APR is nonzero.

## MGMT-BB-1 — BB absorbs 100% of the management fee; `maxWithdrawable` assumes pro rata

**Source.** `contracts/IdleCDOCreditVault.sol`: `_accrueManagementFee`
L552–555 and `getContractValue` L125–128 (fee moved into `unclaimedFees`),
`_updateAccounting` L222–249, `_virtualPriceAux` loss branch L329–333.
`contracts/IdleCDOEpochVariant.sol`: `maxWithdrawable` L911–918, pro-rata fee
deduction L913.

**Mechanism.** At an accounting step with no interest, the only NAV change is
the accrued fee, so `totalGain = -mgmtFee < 0`. With both tranches holding
saved NAV, L329–333 treat any non-positive gain as a loss:
`totalBBLoss = max(totalGain, -lastNAVBB)`. While `mgmtFee < lastNAVBB`,
BB's gain is `-mgmtFee` and AA's gain is `totalGain - totalBBLoss = 0`. The
split ratio and `isAYSActive` are not read on this branch. `maxWithdrawable`
instead deducts `_calculateManagementFee(value, now - latestHarvestBlock)`
from the AA holder's value, a pro-rata charge accounting never applies.

**Forge replay.** `Price1ManagementFeeBB.t.sol`:
`test_BufferDepositWithAYS_BB_AbsorbsAllManagementFee`. 900 AA / 100 BB,
`managementFee = 2000` (2%/yr), APR 0, buffer, AYS on. After 30 days an
ordinary 1-token `depositAA` books `fee = 1000e18 * 2000 * 30d / 3153600000000`;
`lastNAVBB` drops by exactly that fee, `lastNAVAA` grows only by the deposit,
`priceAA` is unchanged and `priceBB` is recomputed from BB NAV minus the full
fee. `maxWithdrawable(alice, AA)` matches the exact source formula before and
after, and rises across the step although nothing was gained: the fee it
deducted for AA was charged to BB. The test reruns with AYS off and asserts
identical numbers.

**Severity: Low (secondary BB domain).** BB economically subsidizes AA's
management fee; it is a policy question, but undocumented and inconsistent
with the view. The CE-1 description ("fee lowers saved AA price") is false
whenever BB has saved NAV above the fee: then the fee lowers only `priceBB`.

**Recommendation.** Decide the policy. If fees should be pro rata, accrue the
fee per tranche (or treat `-mgmtFee` outside the loss branch); otherwise
document BB-pays-fees and align `maxWithdrawable` with it.

## MGMT-BB-2 — Fee accrual can trip the BB-wipe `Default()` and block `stopEpoch`

**Source.** `contracts/IdleCDOCreditVault.sol` L240–246 (wipe check:
`_totalBBGain < 0 && -_totalBBGain >= _lastNAVBB`, then
`if (!skipDefaultCheck) revert Default()`).
`contracts/IdleCDOEpochVariant.sol`: `_deposit` L644–650, `requestWithdraw`
L739–750, `_stopEpoch` L406–436 (L436 `_updateAccounting()` inside the `try`
success block; `catch` L501–505 covers only the external
`getFundsFromBorrower` call), `updateAccounting` L157–161 →
`_forceUpdateAccounting` L494–501.

**Mechanism.** When `0 < lastNAVBB <= mgmtFee - netGain`, the fee alone
satisfies the BB-wipe condition. With `skipDefaultCheck == false` every
ordinary path that calls `_updateAccounting` reverts `Default()`: the whole
transaction rolls back, so nothing is recorded, and the next attempt reverts
again (the fee only grows). No borrower loss or default exists.

**Forge replay.** `test_TinyBB_ManagementFee_TriggersSpuriousVaultDefault_And_BlocksStopEpoch`
(1000 AA, 0.001 BB, 2%/yr):
(a) buffer: after 1 day `depositAA` and `requestWithdraw` revert `Default()`;
`lastNAVBB` is unchanged. Owner `updateAccounting()` (forced, so no revert)
sets `lastNAVBB = 0`, `priceBB = 0`, persists `skipDefaultCheck = true` and
pauses the vault, with `defaulted == false`.
(b) epoch with scaled APR 1% (< 2% fee): `stopEpoch` and
`stopEpochWithDuration` revert `Default()` at L436; the epoch stays running and
`defaulted` stays false (the revert is not caught).
(c) APR0 epoch: same revert; the only exit shown is an owner forced
`updateAccounting()` mid-epoch (BB wipe + shutdown), after which `stopEpoch`
succeeds but leaves the vault paused until `restoreOperations`.

**Severity: Medium in BB-enabled vaults with a small BB tranche and a
non-zero management fee; not applicable to AA-only vaults** (with BB supply
0, `_virtualPriceAux` returns `(oneToken, 0)` for BB at L297, so
`_totalBBGain == 0` and the L240 BB clause is false; AA takes the fee via the
single-class branch L321–322). Ordinary user actions and epoch settlement become
unavailable until the owner wipes BB on a pure fee event. Prerequisites:
BB enabled, small BB NAV relative to fee accrual, low or zero APR.

**Recommendation.** Exclude the management fee from the loss/wipe test (or
check it against a registered loss only); operationally, do not run a
fee-bearing BB vault whose BB NAV can fall below accrued fees between steps.

## MGMT-BB-3 — A wiped BB tranche is permanently priced at zero

**Source.** `contracts/IdleCDOCreditVault.sol` L319–320
(`if (_lastTrancheNAV == 0) _totalTrancheGain = 0`), L321–322 (single-class
branch gives AA the full gain), `_tranchePrice` L422–427, `_mintSharesAtCurrPrice`
L344–348 (L346 division).

**Mechanism.** Once `lastNAVBB == 0` while BB supply is non-zero (reachable via
MGMT-BB-2 with `skipDefaultCheck == true`, or any BB-exhausting loss), later
gains never reach BB and `priceBB` stays 0. `_tranchePrice(BB)` returns the
saved 0 (supply is non-zero), so `depositBB` reverts with Panic(0x12).

**Forge replay.** `test_WipedBB_PermanentlyBricksBBTranche`: BB wiped by fee,
`restoreOperations`, two profitable epochs: `priceAA` rises, `lastNAVBB`,
`priceBB` and `virtualPrice(BB)` stay 0, and `depositBB` reverts
`Panic(0x12)`.

**Severity: Low.** The source comment (L317–318) states this is intended
("cannot be revived"); the defect is the untyped division-by-zero failure and
the absence of a path to retire wiped BB supply.

## LOSS-ORDER-1 — `_stopEpoch` charges fees on gross interest before burning the loss

**Source.** `contracts/IdleCDOEpochVariant.sol` `_stopEpoch`: L436
`_updateAccounting()` (gain split at `trancheAPRSplitRatio`, performance fee
into `unclaimedFees`), L439–460 fee transfer, L463–466 `lastEpochInterest`,
then L496–500 `burnStrategyTokens(_lossAmount)` + `_forceUpdateAccounting()`.

**Forge replay.** `test_StopEpoch_WithLossAmount_DistributesInterestAndFeeBeforeBurningLoss`:
900 AA / 100 BB, 10% performance fee, `stopEpochWithDuration` with
`_lossAmount = expectedEpochInterest` (economic net zero). The owner receives
10% of the gross interest; `lastEpochInterest` is gross minus that fee; AA
NAV ends at `start + 80% of net gain`; BB NAV at `start + 20% of net gain −
full loss`; total NAV falls by the fee. `priceAA` rises and `priceBB` falls in a
net-zero epoch.

**Severity: Informational.** Consistent with the source comments and with the
LOSS-1 Lean statement (gross explicit loss vs net post-interest/fee delta),
but it means performance fees are charged on epochs with zero or negative
net result, and the waterfall transfers interest to AA before BB absorbs the
loss. Document it, or net the loss against interest before L436 if that is the
intended economics.

## Reproduction and proof boundary

Run `python3 tests/solidity/fixes/verify_copies.py` to apply each patch to a
temporary copy of the vendored file and compare it to the compiled copy
(after import relocation only). Run
`forge test --root . -vvv` for original replays, invariant tests and fix
tests (34 passed, 0 failed across 9 suites at the time the committed log was
captured; historical output is `tests/solidity/fixes/forge-test-run.log`, unchanged).
Current replay on 2026-11-26 at commit `8e403948303ba653e604859f9a6d5fcf976a3268` with Solidity pin `508955c350a2094c6f9a83617b57e96bb5d305ba`: unfiltered `forge test --root . -vvv` passed **74 tests across 16 suites, 0 failed, 0 skipped, exit 0**, with forge 1.5.0 / solc 0.8.10 / London / optimizer runs 1. Current stdout/stderr and exit code are in `tests/solidity/forge-test-run.log`. (Historical 2026-11-12 `2ac4eab34d` replay passed 57/57 across 15 suites.)
Patches apply from the repository
root with `git apply`; never apply them to the vendored source for this test run.
The NAV-only patch is a negative experiment, not a deployable recommendation.
CE-1 intentionally has no code patch.

Existing Lean evidence is unchanged; `AxiomsTrack/Findings.lean` only prints
axioms of declarations cited here. The M2 build receipt under `audit/receipts/`
records the full library build and the track output. Solidity regression
success does not establish a Lean proof for any candidate, and does not close
the outstanding episode, invariant, source-fidelity or independent-review gates.

## CE-UPGRADE-1 — Unfunded legacy receipts block the loss/default migration route

**Source.** IdleCreditVault `_ensureDefaultRecoveryInitialized` L924–935,
`collectWithdrawFunds` L416–431 and `previewLossAdjustedWithdrawFunds`
L440–460. Upstream Idle-Labs/idle-tranches history shows append-only storage in the legacy range `33420548..03b99a01`. FalconX strategy `0x17e9ab2992dfecbe779a06a92a6cdb9fe6aeeef3` answers `apr0RateByEpoch`, `apr0TotalPrincipal` and `maxApr`, but reverts on `defaultRecoveryReserve`, `withdrawsRequestsByEpoch`, `postDefaultRequests`, `lossRecoveryPriceByEpoch` and `defaultRecoveryInitialized`. The live implementation therefore lies between those upstream revisions. APR0 rate slot 220 exists since `14752f63`; it is retained. The zeroed fields (222–225, 1225001, 226–231) first appear at `03b99a01` or later. **A-UPG-LAYOUT** remains only for live-bytecode identity (CQ-3), rather than missing upstream layout history.

**Impact.** A running upgraded legacy vault with nonzero pending normal
receipts cannot migrate through either request entry point. Partial normal
funding and positive-loss allocation to those receipts also revert. A
closed but defaulted pending state cannot migrate or finalize default
recovery. Exact full funding is permitted, but is not an available escape
if the borrower cannot pay and no external source fully funds the receipts.
The added code cannot reconstruct missing per-epoch receipt ownership for
a haircut. This is a conditional liveness risk for a mid-epoch upgrade;
there is no demonstrated receipt deletion or outsider drain.

**Closed APR0 reset.** A nondefaulted closed vault can clear its aggregate
normal/APR0 counters while retaining the user's APR0 principal and strategy
shares. The audited funded-claim path pays that principal when cash backs
it. A closed flag alone does not establish backing; a failed transfer rolls
back the claim and burn. Separate the invariant-statement failure of the
current open-APR0 aggregate identity from any economic loss claim.

**Legacy-default trap.** once defaulted with pendingWithdraws != 0, migration reverts
forever: no path clears pendingWithdraws without a running epoch, so
finalizeDefaultRecovery can never succeed. In the reviewed FalconX snapshot (epoch
running, 31.1M pending), borrower default after upgrade and before full funding
permanently blocks default recovery.

**Funded current-stamp APR0 (e′), storage-only artifact.** Scenario (e′) is a
storage-only artifact, unreachable from known upstream legacy code. The harness
`markApr0FundedWithoutEpochAdvance` creates a current-stamp APR0 receipt after zeroing
pending/APR0 aggregates. In legacy code, pendingWithdraws decreases only through
collectWithdrawFunds in a successful stopEpoch, whose deposit advances epochNumber; the
default catch path clears apr0TotalPrincipal but leaves pendingWithdraws >= principal.
The generated witness still proves finalization followed by claim underflow despite
backing, but does not establish a reachable protocol finding.

**Evidence.** The Solidity replay `UpgradePath.t.sol` passed eight tests,
including blocked running requests/partial funding/loss allocation,
blocked default recovery, successful full-funding migration, backed legacy
normal/instant/APR0 claims, unbacked-claim rollback and defaulted current-stamp
APR0 claim rejection despite cash. MU kernel-checks the generated-model
witnesses in `Source/Upgrade.lean`, including full legacy-boundary/A-TOK-1
membership of both APR0 counter-scenarios. `Source/UpgradeFinalize.lean`
proves full DeployState establishment after every successful generated
finalization from that boundary. Current Inv' failure after the closed reset
is proved separately; the upgrade-path brief and single MU build receipt
record the proof inventory and validation.

**Recommendation.** Execute the funded legacy `stopEpoch` and `upgradeTo` in a single multisig batch, asserting `pendingWithdraws()==0 && pendingInstantWithdraws()==0` at the swap. Validate cash/share backing of retained receipts and verify a successful authorized migrating call with defaultRecoveryInitialized = true and canTransfer = false before resuming. A closed flag alone does not certify funding. Do not use the closed reset to resolve an unfunded default. See
[upgrade-path brief](briefs/upgrade-path.md).
