# Pareto Credit Vault Formal Audit — Final Guarantee & Invariant Report

**Repository**: `lfglabs-dev/pareto-credit-vault-proof-closure`  
**Target Solidity Source**: [`Idle-Labs/idle-tranches @ 54502d1`](https://github.com/Idle-Labs/idle-tranches/tree/54502d1) (`IdleCDOEpochVariant`, `IdleCDOCreditVault`, `IdleCreditVault`, `IdleCDOTranche`, `ERC20`)  
**Compiler Profile**: `solc 0.8.10`, optimizer runs `1` (`IdleCDOEpochVariant`, `IdleCDOCreditVault`) and `999999` (`IdleCreditVault`)  
**Proof Engine**: Lean 4 (`v4.31.0`) + Verity EDSL (`verity_contract` 1-to-1 generated model)  
**Axiom Footprint**: Standard foundational Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). Zero `sorry`, `admit`, `axiom`, or `native_decide`.

---

## 1. Executive Summary & Alignment with Client Feedback

All **7 of 7 original audit guarantees** (`PRICE-1`, `APR-1`, `INTEREST-1`, `APR0-1`, `LOSS-1`, `RECOVERY-1`, `CLAIM-1`) have been formally resolved on `main` against the generated 1-to-1 Verity contract models (`ParetoCreditVault/Audit/Verity/Source/{Cdo,Strategy,Tokens}`).

For each guarantee, we either proved the statement directly or constructed a **kernel-checked counterexample** on the generated model, identified the exact additional assumption required to prove the adapted guarantee, and reviewed each assumption and finding with the Pareto team (William / `@bugduino`) on 17 Sep, 24 Sep, and 7 Oct 2026:

| Guarantee | Final Status | Summary of Resolution & Client Alignment |
| :--- | :--- | :--- |
| **`PRICE-1`** | **Counterexamples (`CE-1`, `CE-4`) + Proven Variant (`PRICE-1-NO-FEE-EXCEPTIONS`)** | Management-fee drawdown (`CE-1`) is confirmed expected by client (e.g. FalconX). Mid-epoch deposit checkpoint dilution followed by forced `updateAccounting` (`CE-4`, Foundry PoC `tests/solidity/Price1DepositDuringEpoch.t.sol`) is < 1 ppm in AA-only vaults and 1–10 bps with BB junior adjustment. Adapted theorem **`PRICE-1-NO-FEE-EXCEPTIONS`** is proved (`G5Price.lean`). |
| **`APR-1`** | **Counterexample (`CE-APR-1`) + Proven Variant (`APR-1` under `A7`)** | `setApr` / `setAprs` lack `!isEpochRunning` on `54502d1` (`Apr1.apr1_stability_refuted`). Client confirmed Pareto is the manager in practice (trusted actor in threat model) and may add the guard in a future non-urgent upgrade. Proved under **`A7`** (no mid-epoch APR setter call, `G5Apr.lean`). |
| **`INTEREST-1`** | **Counterexample (`CE-INTEREST-2`) + Proven Variant (`INTEREST-1-EPISODE-SETTLEMENT`)** | Client confirmed on 7 Oct 2026 that the `_stopEpoch` interest override when `_newApr == 0` (`CE-INTEREST-2`) is **expected by design** as an operational escape hatch to override interest at the end of a fixed-rate epoch (e.g. to compensate lenders when an epoch started late). Under **`A-M3b2-1`/`2`** (normal stop with `_interest = 0`), full episode settlement is proved (`G5Interest.lean`). |
| **`APR0-1`** | **Counterexample + Proven Variant (`APR0-1-EPOCH-HISTORY`)** | Proved under **`APR0-1-EPOCH-HISTORY`** (`Steps/StopEpoch.lean`, `Apr0Full.lean`): principal is counted once and realized interest is bounded by the request-epoch rate when requests belong to the epoch being stopped (`requestEpoch = currentEpoch`) and `Apr0RateFresh` holds. |
| **`LOSS-1`** | **Counterexamples + Proven Variants (`LOSS-1-ALLOC`, `loss1_waterfall_and_accounting_conservation`)** | Pro-rata loss split `floor(L * Q / (A + Q))` between pending withdrawals $Q$ and active capital $A$, plus `BB`-first waterfall absorption and accounting conservation up to integer-division rounding dust on non-empty tranches, are proved under `InvFacts` (`G2Loss.lean`, `G2LossClosure.lean`). |
| **`RECOVERY-1`** | **Boundary Obstruction + Proven Variant (`RECOVERY-1-RECEIPTS-BACKED`)** | Client confirmed seniority does not apply in default recovery (`defaultRecoveryRate` is shared across holders). One-time finalization, shared rate, and reserve backing of normal and instant entitlements are proved (`G3RecoveryClosure.lean`, `G3Recovery.lean`). |
| **`CLAIM-1`** | **Counterexamples + Proven Variant (`CLAIM-1-SINGLE-USE-RESERVE-BACKED`)** | Single-use receipt zeroing, second-call zero transfer, cross-user frame isolation, and `ReserveBound` solvency across normal and instant claims are proved under `InvFacts` and `A2` (`G4Claim.lean`). |

---

## 2. Classification of Standing & Guarantee Assumptions (Expected vs. Issue-Masking)

Per client feedback (17 Sep – 7 Oct 2026), every assumption used across the adapted guarantees falls into one of two categories:

### 2.1 Expected Operational, Threat-Model, or Design Assumptions (No Code Change Needed)
1. **Privileged Roles (`owner` / `manager`) Are Trusted Actors (`A4`, `A5`, `A6`)**:
   - *Why expected*: Client confirmed on 17 Sep and 7 Oct 2026 that Pareto is the manager/owner in their threat model: `transferToken` rescue is never called against active reserves (`A4`), `bufferPeriod` and fee parameters are kept fixed during running epochs (`A5`), and `isInterestMinted` only transitions monotonically `false -> true` (`A6`).
2. **Management-Fee Exception in `PRICE-1` (`PRICE-1-NO-FEE-EXCEPTIONS`)**:
   - *Why expected*: Client confirmed on 24 Sep 2026 that after activating management fees (e.g. on FalconX), every deposit/withdraw triggers `_accrueManagementFee`, causing a normal drawdown bounded by `mgmt_fee * dt / YEAR`.
3. **Custom Interest Override at `stopEpoch` (`CE-INTEREST-2` / `A-M3b2-1..2`)**:
   - *Why expected*: Client confirmed on 7 Oct 2026 that passing `_newApr = 0` and `_interest > 1` at the end of a fixed-rate epoch is an **intended operational feature** used to force a custom interest amount (for example, to compensate lenders if an epoch started later than scheduled, followed by `setAprs` to restore the rate). Therefore, assuming `_interest = 0` (`A-M3b2-1`/`2`) for standard fixed-rate settlement theorems is an expected path-selection hypothesis, not a bug.
4. **Standard Underlying ERC-20 (`A2`), Opaque Borrower (`A3`), and Monotone Time (`A8`)**:
   - *Why expected*: Vaults use standard underlying tokens (`USDC`, `USDT`, `WETH`), borrowers interact only via `transferFrom`, and EVM block timestamps are monotone.
5. **Keyring Expired Credentials Blocking `requestWithdraw` (`A-KEYRING-STATIC` / `RN-2`)**:
   - *Why expected*: Client confirmed on 7 Oct 2026 that the `keyringAllowWithdraw` bypass logic was intentionally dropped (leaving the storage variable only for upgrade layout compatibility) and that expired/revoked Keyring credentials **should** block `requestWithdraw`.
6. **Legacy Proxy Upgrades Executed Without Default / Open Withdrawals (`A-DEPLOY-1` / `A-UPG-LAYOUT`)**:
   - *Why expected*: Client confirmed on 7 Oct 2026 that all major live vaults (except Bastion, which is not being upgraded) have already been upgraded under no-default conditions.

### 2.2 Assumptions That Mask a Code / Logic Edge Case (With Our Recommendations)
1. **Assumption `A7` (No mid-epoch APR setter call) in `APR-1` (`CE-APR-1`)**:
   - *What it masks*: On `54502d1`, `IdleCreditVault.setApr` and `setAprs` do not check `!isEpochRunning`, so calling them mid-epoch mutates `lastApr` and alters running-epoch deposit/withdrawal interest adjustments.
   - *Client view*: Agreed that APR should stay fixed during a fixed-rate epoch; low urgency since Pareto is the manager, but may add a guard in a future upgrade.
   - *Recommendation*: Add `if (IdleCDOEpochVariant(idleCDO).isEpochRunning()) revert NotAllowed();` to `setApr`, `setAprs`, `setAprsWithBuffer`, `setMaxApr`, and `setWhitelistedCDO`, and clear `isEpochRunning = false` before `_setScaledApr` in `_stopEpoch`.
2. **Checkpoint Coherence `A-P1` Across Mid-Epoch Deposits + Forced Accounting (`CE-4`)**:
   - *What it masks*: `depositDuringEpoch` mints shares at `(amount + trancheInterest) * supply / (lastTrancheNAV + trancheExpected)` while adding only `amount` to `lastNAVAA/BB`. If the owner subsequently calls forced `updateAccounting()` (`skipDefaultCheck = true`) while `isEpochRunning = true`, `priceAA` is recomputed as `lastNAVAA * 1e18 / supply`, which drops below the saved `priceAA`.
   - *PoC for William (`tests/solidity/Price1DepositDuringEpoch.t.sol`)*:
     - `test_CE_4_forcedAccountingAfterMidEpochDepositLowersPriceAA`: In an AA-only vault with `0` fees, a mid-epoch deposit followed by `cdo.updateAccounting()` lowers `priceAA` by 1-wei rounding (< 1 ppm across fuzz runs in `testFuzz_dde_forcedAccounting_dropIsRoundingOnly`).
     - `test_CE_4_materialDropWithJuniorAdjustment`: In a two-tranche (`AA` + `BB`) vault where a `BB` holder requests a withdrawal before `startEpoch` (creating a negative `interestForOverUnderPerformance` adjustment in slot 300), a subsequent `depositDuringEpoch` into `AA` followed by `cdo.updateAccounting()` lowers `priceAA` by **1 to 10 bps**.
   - *Recommendation*: Either avoid calling forced `cdo.updateAccounting()` while an epoch is running after `depositDuringEpoch`, or cap minted shares in `depositDuringEpoch` at `floor((savedNAV + amount) * 1e18 / savedPrice) - supply`.
3. **Same-Epoch Request History (`requestEpoch = currentEpoch`) & `Apr0RateFresh` in `APR0-1`**:
   - *What it masks*: `userZeroAprPrincipal[user]` is a single scalar per user and `_settleZeroAprInterest` looks up `epochZeroAprInterestRate[lastWithdrawRequest[user]]`. If a user leaves an APR0 withdrawal unclaimed across a subsequent APR0 request in a later epoch, the stamp is overwritten.
   - *Recommendation*: Auto-settle or require prior-epoch withdrawals to be claimed before a new `requestWithdraw` overwrites `lastWithdrawRequest[user]`.

---

## 3. Per-Guarantee Detailed Summary (Theorems, Counterexamples & Receipts)

### 3.1 `PRICE-1` — Tranche Price Preservation and Permitted Reductions
- **What it is about**: Saved tranche prices (`priceAA`, `priceBB`) and virtual prices should not decrease across accounting, deposit, withdrawal-request, or epoch-settlement transitions except on a registered borrower loss, a default finalization, or management-fee accrual.
- **Status**: **Original wording refuted by `CE-1` (management fees) and `CE-4` (mid-epoch deposit + forced `updateAccounting`); adapted guarantee `PRICE-1-NO-FEE-EXCEPTIONS` proved.**
- **Counterexamples**:
  - `ParetoCreditVault.Audit.Verity.Source.Price1.price1_exception_restriction_refuted` (`CE-1`)
  - `ParetoCreditVault.Audit.Verity.Source.Invariant.depositDuringEpoch_can_break_AP1` (`CE-4`, plus Foundry PoC [`tests/solidity/Price1DepositDuringEpoch.t.sol`](file:///var/lib/sandboxed-node/work/d04c77b2-7028-4c03-b7c1-ab20b818e0f3/pareto-credit-vault-proof-closure/tests/solidity/Price1DepositDuringEpoch.t.sol))
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G5Price.lean`, `Price1Proof.lean`)**:
  - `Price1Proof.virtualPriceAux_ge_saved`
  - `Price1Proof.epochUpdateAccounting_priceAA_ge` & `Price1Proof.publicUpdateAccounting_priceAA_ge`
  - `Price1Proof.price1_source_entrypoints_under_assumptions`
  - `G5Price.price1_no_fee_exceptions` (deriving `A-P1` and `A-P3` from `InvFacts`).
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G5Price.lean`; receipt `audit/receipts/mission-G5-build.json`.

### 3.2 `APR-1` — Current-Epoch APR Stability
- **What it is about**: Once an epoch starts (`isEpochRunning = 1`), the APR used for interest and adjustment calculations remains fixed for the duration of the epoch.
- **Status**: **Refuted on unguarded `54502d1` by `CE-APR-1`; proved under assumption `A7` (`Apr1.apr_used_stable_under_A7`).**
- **Counterexample**:
  - `ParetoCreditVault.Audit.Verity.Source.Apr1.apr1_stability_refuted` (`CE-APR-1`, plus Foundry PoC `tests/solidity/Apr1Counterexample.t.sol`).
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G5Apr.lean`, `Apr1.lean`)**:
  - `Apr1.apr_used_stable_under_A7`
  - `Apr1.setAprsWithBuffer_rejected_caller_rolls_back`
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G5Apr.lean`; receipt `audit/receipts/mission-G5-build.json`.

### 3.3 `INTEREST-1` — Epoch Interest Accrual, Adjustments & Settlement
- **What it is about**: `startEpoch` commits expected interest from active NAV and `lastApr` plus clamped signed adjustments; mid-epoch deposits/write-offs and withdrawal requests update the adjustment pro-rata; `stopEpoch` settles gross interest and fees once in both cash and minted modes without counting recalled principal as interest.
- **Status**: **Adapted guarantee `INTEREST-1-EPISODE-SETTLEMENT` proved under `InvFacts` and standard non-override path selection (`_interest = 0`).** (Note: `CE-INTEREST-2` where `_interest > 1` and `_newApr = 0` was confirmed by the client as an intended manager override mechanism.)
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G5Interest.lean`, `Interest1Stop.lean`)**:
  - `Interest1.calcInterestWithApr_faithful` & `Interest1Start.startEpoch_expectedEpochInterest`
  - `Interest1Stop.start_trace_cash_settlement` & `Interest1Stop.start_trace_minted_settlement`
  - `G5Interest.interest1_episode_settlement`
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G5Interest.lean`; receipt `audit/receipts/mission-G5-build.json`.

### 3.4 `APR0-1` — Zero-APR Withdrawal Principal & Realized-Interest Accounting
- **What it is about**: A withdrawal request made during a `0%` APR epoch retains its principal once and receives at most its pro-rata share of that epoch's realized interest at `stopEpoch`, without double-crediting across repeated settlements or later requests.
- **Status**: **Cross-epoch stale request counterexample documented; adapted guarantee `APR0-1-EPOCH-HISTORY` proved under `InvFacts`, `RefinesPareto`, `Apr0RateFresh`, and `requestEpoch = currentEpoch`.**
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/Steps/StopEpoch.lean`, `Apr0Full.lean`)**:
  - `Apr0Full.generated_settlement_once` & `Apr0Full.generated_second_settlement_no_credit`
  - `Apr0Full.full_domain_rounding` & `Apr0Full.full_domain_residue`
  - `Steps.stopEpoch_apr0_cash_settlement_from_stop` & `Steps.stopEpoch_apr0_minted_settlement_from_stop` (`APR0-1-EPOCH-HISTORY`)
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G1Apr0.lean`; receipt `audit/receipts/mission-G1-2-5af1833-build.json`.

### 3.5 `LOSS-1` — Explicit Borrower Loss Allocation & `BB`-First Waterfall
- **What it is about**: When `_stopEpoch` registers an explicit borrower loss $L > 0$ (without default), $L$ is split pro-rata between pending withdrawals $Q$ (`floor(L * Q / (A + Q))`) and active capital $A$, prior-epoch funded receipts are not re-charged, and active loss is absorbed by `BB` first and `AA` second.
- **Status**: **Zero-supply / unguarded rounding counterexamples documented; adapted guarantees `LOSS-1-ALLOC` and `loss1_waterfall_and_accounting_conservation` proved under `InvFacts`.**
- **Counterexamples (`ParetoCreditVault/Audit/Verity/Source/G2LossClosure.lean`)**:
  - `literal_unguarded_loss1_counterexample_stopEpoch`, `literal_unguarded_loss1_counterexample_invFacts`, `literal_unguarded_loss1_counterexample_zeroSupply`
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G2Loss.lean`, `G2LossClosure.lean`, `Loss1Full.lean`)**:
  - `Loss1Full.cash_explicitAllocation` & `Loss1Full.minted_explicitAllocation` (`LOSS-1-ALLOC`)
  - `G2Loss.stopEpoch_records_loss_prices_registeredLoss`
  - `G2LossClosure.loss1_waterfall_and_accounting_conservation`
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G2Loss.lean` (128 `#print axioms` checks).

### 3.6 `RECOVERY-1` — One-Time Default Finalization & Shared Recovery Rate
- **What it is about**: `finalizeDefault` succeeds at most once after a borrower default, stores a single shared `defaultRecoveryRate` across all eligible holders (regardless of tranche seniority, as confirmed by client), and backs the recovery reserve with real underlying tokens.
- **Status**: **Post-default boundary obstruction `G3RecoveryBoundaryObstruction.ledger_not_implied` documented; adapted guarantee `RECOVERY-1-RECEIPTS-BACKED` proved.**
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G3RecoveryClosure.lean`, `G3Recovery.lean`)**:
  - `G3RecoveryClosure.recovery_receipts_backed` (`RECOVERY-1-RECEIPTS-BACKED`)
  - `G3Recovery.defaultReceiptLedger_of_pending_and_zero_rate` & `G3RecoveryClosure.recovery_receipts_backed_of_pending_and_zero_rate`
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G3Recovery.lean`; receipt `audit/receipts/mission-G3-build.json`.

### 3.7 `CLAIM-1` — Single-Use, Cross-User Isolated, Reserve-Backed Claims
- **What it is about**: Every eligible normal or instant withdrawal claim transfers the user's entitlement once, zeroes the receipt so a second claim transfers `0`, preserves all other users' receipts, and never overspends the strategy's underlying reserves.
- **Status**: **Unbacked-reserve counterexamples documented; adapted guarantee `CLAIM-1-SINGLE-USE-RESERVE-BACKED` proved under `InvFacts` and `A2`.**
- **Counterexamples (`ParetoCreditVault/Audit/Verity/Source/G4Claim.lean`)**:
  - `G4Claim.unbacked_funded_claim_reverts_CE` & `G4Claim.unbacked_reserve_post_violates_ReserveBound_CE`
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G4Claim.lean`)**:
  - `G4Claim.claim1_cdo_claimWithdrawRequest` & `G4Claim.claim1_cdo_claimInstantWithdrawRequest`
  - `G4Claim.strategy_claimWithdrawRequest_clears_receipts` & `G4Claim.strategy_claimInstantWithdrawRequest_clears_receipts`
  - `G4Claim.strategy_claimWithdrawRequest_second_call_zero` & `G4Claim.strategy_claimInstantWithdrawRequest_second_call_zero`
  - `G4Claim.strategy_claimWithdrawRequest_other_user_frame` & `G4Claim.strategy_claimInstantWithdrawRequest_other_user_frame`
  - `G4Claim.strategy_claimWithdrawRequest_reserve_backed` & `G4Claim.strategy_claimInstantWithdrawRequest_reserve_backed`
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G4Claim.lean` (38 `#print axioms` checks); receipt `audit/receipts/mission-G4-build.json`.
