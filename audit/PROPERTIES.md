# Pareto Credit Vault: Mandatory Properties & Formal Outcomes (`PROPERTIES.md`)

**Status**: All **7 of 7 mandatory properties** (`PRICE-1`, `APR-1`, `INTEREST-1`, `APR0-1`, `LOSS-1`, `RECOVERY-1`, `CLAIM-1`) are **CLOSED** on `main` (`ParetoCreditVault/Audit/Verity/Source/Guarantees.lean` and `AxiomsTrack/Guarantees.lean`). Each property is resolved by either a kernel-checked counterexample/obstruction on the generated 1-to-1 `verity_contract` model (`Source/{Cdo,Strategy,Tokens}`) together with a machine-checked proof of its named adapted guarantee under explicit, client-reviewed assumptions (`audit/assumptions.yaml`) and the 23-clause cross-contract invariant `InvFacts` (`Source/InvInterface.lean`).

---

## 1. Client-Confirmed Domain & Standing Assumptions (`audit/assumptions.yaml`)

Based on client confirmations from William (`@bugduino`, Pareto / Idle Labs) on **17 Sep 2026**, **24 Sep 2026**, and **7 Oct 2026**:
- **Primary Domain**: AA-only vaults (updated to PR #112 / `508955c350` from `2ac4eab34d`, `440fe500bf`, and `54502d1`; no live vault currently uses a junior `BB` tranche).
- **Secondary Domain**: Two-tranche (`AA` + `BB`) vaults are modeled 1-to-1 and proved as a secondary result (`loss1_waterfall_and_accounting_conservation`, `Price1Proof.virtualPriceAux_priceBB_ge_saved`, `Guarantees.price1_managementFee_pro_rata_split_witness`, `Guarantees.price1_managementFee_tiny_BB_survives_witness`).
- **Out of Scope**: Prefunded (`IdleCDOEpochVariantPrefunded`) and programmable-borrower (`isProgrammableBorrower = true`) variants.
- **Expected Threat-Model & Design Assumptions**:
  - **`A1` (`InvFacts` / `DeployState`)**: Initialized checkpoint invariant (established at fresh deployment by `InvLedger.run_InvFacts_noFuture`; major live legacy proxies were upgraded when no default was active).
  - **`A2`**: Standard ERC-20 underlying (`USDC`/`USDT`-like, no fee-on-transfer or rebasing).
  - **`A3`**: Borrower interacts only through `transferFrom` (success or revert).
  - **`A4`, `A5`, `A6`**: Owner and manager are trusted roles (`transferToken` rescue is never called against active reserves; `bufferPeriod` and fee parameters remain fixed during running epochs; `isInterestMinted` only changes from cash to minted, never back).
  - **`A8`**: `block.timestamp` never goes backward from one transaction to the next.
  - **Management-Fee Drawdown (`CE-1`)**: After activating management fees (e.g. on FalconX), every deposit/withdraw accrues management fees, which slightly reduces `priceAA` when fees exceed net gain over that period. Confirmed expected by client; captured by **`PRICE-1-NO-FEE-EXCEPTIONS`**.
  - **Stop-Epoch Interest Override (`CE-INTEREST-2`)**: Passing `_newApr = 0` and custom `_interest > 1` at `stopEpoch` at the end of a fixed-rate epoch is an intended manager feature used to force a custom interest amount (e.g. to compensate lenders when an epoch started late, followed by `setAprs` to restore the rate).
  - **Shared Default Recovery Rate (`RECOVERY-1`)**: Tranche seniority intentionally does not apply during hard-default recovery (`finalizeDefaultRecovery` computes a single shared `defaultRecoveryRate`).
  - **Keyring Expired Credentials (`A-KEYRING-STATIC`)**: `keyringAllowWithdraw` was intentionally dropped (kept in storage only for proxy upgrade compatibility); expired Keyring credentials are expected to block `requestWithdraw` and deposits while leaving existing claims open.

---

## 2. Per-Guarantee Outcomes

### 2.1 `PRICE-1`: Tranche Price Preservation and Permitted Reductions
- **Original Statement**: Tranche prices do not decrease across accounting and epoch transitions except on a registered borrower loss or default finalization.
- **Outcome**: **Refuted by `CE-1` (management fees) and `CE-4` (`depositDuringEpoch` + forced `updateAccounting`); adapted variants `PRICE-1-NO-FEE-EXCEPTIONS` (`Guarantees.price1_no_fee_exceptions_episode`), `PRICE-1-FULL-LIFECYCLE` (`Guarantees.price1_full_lifecycle_episode`), and A-P2-discharged `PRICE-1-BACKED-LIFECYCLE` (`Guarantees.price1_backed_lifecycle_episode`) PROVED, together with all 9 A-P2 CDO token backing obligations (`Guarantees.backing_all_obligations` / `Pending.BackingAll`, B0–B8, `0 pending`).**
- **Counterexamples**:
  - `Price1.price1_exception_restriction_refuted` (`CE-1`): Management-fee accrual in `_updateAccounting` lowers `priceAA` without loss or default *(expected economic behavior)*.
  - `G5Price.depositDuringEpoch_excluded_CE4` (`CE-4`, Foundry PoC `tests/solidity/Price1DepositDuringEpoch.t.sol`): `depositDuringEpoch` prices shares against expected end-of-epoch NAV while crediting only principal to `lastNAVAA/BB`. If followed by a forced mid-epoch `cdo.updateAccounting()`, `priceAA` drops by `<= 1 ppm` in bounded AA-only fuzzing (1-wei rounding) or `> 1 bp` (~6.9 bps in concrete witness) in two-tranche `AA+BB` vaults after a negative junior withdrawal adjustment.
- **Proven Variant & A-P2 Backing Theorems (`G5Price.lean`, `Price1Proof.lean`, `BackingAll.lean`)**:
  - `G5Price.price1_fees_episode` (`Guarantees.price1_no_fee_exceptions_episode`)
  - `G5Price.price1_full_lifecycle_episode` (`Guarantees.price1_full_lifecycle_episode`)
  - `BackingAll.backingAll_proved` (`Guarantees.backing_all_obligations`)
  - `BackingAll.price1_backed_lifecycle_episode` (`Guarantees.price1_backed_lifecycle_episode`) & `BackingAll.price1_backed_lifecycle_witness` (`Guarantees.price1_backed_lifecycle_witness`)
  - `Price1Proof.epochUpdateAccounting_priceAA_ge` & `Price1Proof.publicUpdateAccounting_priceAA_ge`
  - `G5Price.Witness.price1_fees_joint_witness` (`Guarantees.price1_no_fee_exceptions_witness`)

### 2.2 `APR-1`: Current-Epoch APR Stability
- **Original Statement**: Once an epoch starts, the APR used for running-epoch calculations stays fixed until the epoch stops.
- **Outcome**: **Remediated for manager setters on wired CDOs (`CE-APR-1` fixed at `6703f28`; `APR-BUFFER-BYPASS-1` fixed at `2ac4eab34d` by replacing public `setApr` with internal `_setApr`); adapted variant `APR-1` under `A7` PROVED (`Guarantees.apr1_stable_under_A7`).**
- **Remediation & Internal Helper Witnesses**:
  - `Guarantees.apr1_manager_setApr_reverts_while_running` (`CE-APR-1` fixed at `6703f28`): on wired strategies (`idleCDO != address(0)`), `IdleCreditVault._setApr` (and `setAprs` / `setAprsWithBuffer`) reverts with `NotAllowed()` when `isEpochRunning` is true.
  - `Guarantees.apr1_internal_setApr_buffer_witness` (`APR-BUFFER-BYPASS-1` fixed at `2ac4eab34d`): characterizes the isolated internal helper `_setApr` during the buffer (`!isEpochRunning`); external callers must use paired `setAprs` or `setAprsWithBuffer`, which update `unscaledApr` first (Foundry regression `tests/solidity/Apr1Counterexample.t.sol`).
- **Proven Variant & Theorems (`G5Apr.lean`, `Apr1.lean`)**:
  - `G5Apr.apr1_trace_under_invfacts_A7` (`Guarantees.apr1_stable_under_A7`)
  - `G5Apr.Witness.apr1_joint_witness` (`Guarantees.apr1_stable_under_A7_witness`)

### 2.3 `INTEREST-1`: Correct Epoch Interest & Settlement
- **Original Statement**: `startEpoch`, permitted mid-epoch adjustments, and `stopEpoch` faithfully compute and reconcile interest and fees in both cash and minted modes without double attribution or counting recalled principal as interest.
- **Outcome**: **Override path documented (`CE-INTEREST-2`, confirmed expected by client); adapted variant `INTEREST-1-EPISODE-SETTLEMENT` PROVED unconditionally (`N = 0` pending `FeeFloor*` obligations; `Guarantees.interest1_episode_cash_settlement`, `Guarantees.interest1_episode_minted_settlement`, `Guarantees.interest1_episode_default_reset`).**
- **Proven Variant & Theorems (`G5Interest.lean`, `Interest1Stop.lean`)**:
  - `G5Interest.interest1_episode_commitment`
  - `G5Interest.interest1_episode_cash_settlement` (`Guarantees.interest1_episode_cash_settlement`)
  - `G5Interest.interest1_episode_minted_settlement` (`Guarantees.interest1_episode_minted_settlement`)
  - `G5Interest.interest1_joint_witness` (`Guarantees.interest1_episode_witness`)

### 2.4 `APR0-1`: Zero-APR Principal Once & Realized-Interest Share
- **Original Statement**: A withdrawal request during a `0%` APR epoch retains its principal once and receives only its pro-rata share of that epoch's realized interest, without double-crediting across repeated settlements or later requests.
- **Outcome**: **On `440fe500bf` (and `54502d1`), `_requestWithdrawApr0` calls `_settleApr0` before restamping `apr0Users[_user].principalEpoch = currentEpoch` (`Apr0Full.old_request_restamps`); adapted variant `APR0-1-EPOCH-HISTORY` PROVED (`Guarantees.apr0_settlement_once_with_realized_share`, `Guarantees.apr0_public_stop_to_settlement`).**
- **Proven Variant & Theorems (`G1Apr0.lean`, `G1Apr0StopSettlement.lean`, `G1Apr0PublicHistory.lean`, `Apr0Full.lean`)**:
  - `G1Apr0.generated_settlement_with_realized_share` (`Guarantees.apr0_settlement_once_with_realized_share`)
  - `G1Apr0.public_stop_immediate_settlement_under_facts_fresh` (`Guarantees.apr0_public_stop_to_settlement`)
  - `G1Apr0.public_stop_epoch_history_settlement_under_facts_fresh`
  - `G1Apr0Witness.PositiveLater.realized_share_nonvacuous` (`Guarantees.apr0_positive_allocation_witness`)

### 2.5 `LOSS-1`: Explicit Borrower Loss Allocation & `BB`-First Waterfall
- **Original Statement**: On a registered-loss `stopEpoch`, pending withdrawals absorb `floor(L * Q / (A + Q))` and active capital absorbs the remainder (`BB` tranche first, `AA` second), without re-charging prior funded receipts.
- **Outcome**: **Zero-supply / unguarded exact-equality rounding counterexamples documented (`Guarantees.loss1_unguarded_counterexample`); adapted variants `LOSS-1-ALLOC` and `loss1_waterfall_and_accounting_conservation` PROVED (`Guarantees.loss1_pending_active_allocation`, `Guarantees.loss1_bb_first_waterfall_and_conservation`).**
- **Proven Variant & Theorems (`G2Loss.lean`, `G2LossClosure.lean`)**:
  - `G2Loss.stopEpochWithDuration_allocation` (`Guarantees.loss1_pending_active_allocation`)
  - `G2LossClosure.loss1_waterfall_and_accounting_conservation` (`Guarantees.loss1_bb_first_waterfall_and_conservation`)
  - `G2LossClosure.stopEpoch_records_loss_prices_registeredLoss`
  - `G2Loss.Witness.joint_nonvacuity` (`Guarantees.loss1_joint_witness`)

### 2.6 `RECOVERY-1`: One-Time Backed Default Finalization
- **Original Statement**: `finalizeDefault` requires a default, cannot succeed twice, computes a single shared recovery multiplier `r = floor(R0 * 10^18 / T)` over all eligible active and pending bases, and backs the reserve with underlying tokens.
- **Outcome**: **Post-default boundary obstruction documented (`Guarantees.recovery1_boundary_obstruction`); adapted variant `RECOVERY-1-RECEIPTS-BACKED` PROVED under `InvFacts` and `DefaultReceiptLedger` (`Guarantees.recovery1_receipts_backed`, `Guarantees.recovery1_receipts_backed_of_pending`).**
- **Proven Variant & Theorems (`G3RecoveryClosure.lean`, `G3Recovery.lean`)**:
  - `G3RecoveryClosure.recovery_receipts_backed` (`Guarantees.recovery1_receipts_backed`)
  - `G3RecoveryClosure.recovery_receipts_backed_of_pending_and_zero_rate` (`Guarantees.recovery1_receipts_backed_of_pending`)
  - `G3RecoveryWitness.public_joint_nonvacuity` (`Guarantees.recovery1_public_witness`)

### 2.7 `CLAIM-1`: Complete Single-Use Claims & Reserve Protection
- **Original Statement**: Every eligible normal or instant withdrawal claim transfers the user's entitlement at most once, clears the receipt so repeated calls transfer `0`, preserves all other users' entitlements, and never overspends the strategy's underlying reserves (`ReserveBound`).
- **Outcome**: **Unbacked-reserve counterexamples documented (`Guarantees.claim1_unbacked_reverts_counterexample`); adapted variant `CLAIM-1-SINGLE-USE-RESERVE-BACKED` PROVED (`Guarantees.claim1_normal_single_use_reserve_backed`, `Guarantees.claim1_instant_single_use_reserve_backed`).**
- **Proven Variant & Theorems (`G4Claim.lean`)**:
  - `G4Claim.claim1_cdo_claimWithdrawRequest` (`Guarantees.claim1_normal_single_use_reserve_backed`)
  - `G4Claim.claim1_cdo_claimInstantWithdrawRequest` (`Guarantees.claim1_instant_single_use_reserve_backed`)
  - `G4Claim.strategy_claimWithdrawRequest_second_call_zero` & `G4Claim.strategy_claimInstantWithdrawRequest_second_call_zero`
  - `G4Claim.strategy_claimWithdrawRequest_other_user_frame` & `G4Claim.strategy_claimInstantWithdrawRequest_other_user_frame`
  - `G4Claim.Witness.claim1_normal_funded_joint_witness` (`Guarantees.claim1_normal_funded_witness`)
