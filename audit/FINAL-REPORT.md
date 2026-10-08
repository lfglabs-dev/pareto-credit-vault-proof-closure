# Pareto Credit Vault Formal Audit — Final Guarantee & Invariant Report

**Repository**: `lfglabs-dev/pareto-credit-vault-proof-closure`  
**Target Solidity Source**: [`Idle-Labs/idle-tranches @ 54502d1`](https://github.com/Idle-Labs/idle-tranches/tree/54502d1) (`IdleCDOEpochVariant`, `IdleCDOCreditVault`, `IdleCreditVault`, `IdleCDOTranche`, `ERC20`)  
**Compiler Profile**: `solc 0.8.10`, optimizer runs `1` (`IdleCDOEpochVariant`, `IdleCDOCreditVault`) and `999999` (`IdleCreditVault`)  
**Proof Engine**: Lean 4 (`v4.31.0`) + Verity EDSL (`verity_contract` 1-to-1 generated model)  
**Axiom Footprint**: Standard foundational Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). No proof placeholders (`sorry`, `admit`), project `axiom` declarations, or `native_decide` uses in executable Lean code.

---

## 1. Executive Summary & Alignment with Client Feedback

All **7 of 7 original audit guarantees** (`PRICE-1`, `APR-1`, `INTEREST-1`, `APR0-1`, `LOSS-1`, `RECOVERY-1`, `CLAIM-1`) have been formally resolved on `main` against the generated 1-to-1 Verity contract models (`ParetoCreditVault/Audit/Verity/Source/{Cdo,Strategy,Tokens}`).

For each guarantee, we either proved the statement directly or constructed a **kernel-checked counterexample / boundary obstruction** on the generated model, identified the exact additional assumption required to prove the adapted guarantee, and reviewed each assumption and finding with the Pareto team (William / `@bugduino`) on 17 Sep, 24 Sep, and 7 Oct 2026:

| Guarantee | Final Status | Summary of Resolution & Client Alignment |
| :--- | :--- | :--- |
| **`PRICE-1`** | **Counterexamples (`CE-1`, `CE-4`) + Proven Variant (`PRICE-1-NO-FEE-EXCEPTIONS`)** | Management-fee drawdown (`CE-1`) is confirmed expected by client (e.g. FalconX). Mid-epoch deposit checkpoint dilution followed by forced `updateAccounting` (`CE-4`, Foundry PoC `tests/solidity/Price1DepositDuringEpoch.t.sol`) is `<= 1 ppm` in bounded AA-only fuzzing and `> 1 bp` (~6.9 bps in concrete witness) with `BB` junior adjustment. Adapted theorem **`PRICE-1-NO-FEE-EXCEPTIONS`** is proved (`G5Price.lean`). |
| **`APR-1`** | **Counterexample (`CE-APR-1`) + Proven Variant (`APR-1` under `A7`)** | `setApr` / `setAprs` lack `!isEpochRunning` on `54502d1` (`Apr1.apr1_stability_refuted`). Client confirmed Pareto is the manager in practice (trusted actor in threat model) and may add the guard in a future non-urgent upgrade. Proved under **`A7`** (no mid-epoch APR setter call, `G5Apr.lean`). |
| **`INTEREST-1`** | **Counterexample (`CE-INTEREST-2`) + Proven Variant (`INTEREST-1-EPISODE-SETTLEMENT`)** | Client confirmed on 7 Oct 2026 that the `_stopEpoch` interest override when `_newApr == 0` (`CE-INTEREST-2`) is **expected by design** as an operational escape hatch to override interest at the end of a fixed-rate epoch (e.g. to compensate lenders when an epoch started late). Under **`A-M3b2-1`/`2`** (normal stop with `_interest = 0`), full episode settlement in both cash and minted modes is proved (`G5Interest.lean`). |
| **`APR0-1`** | **Proven Variant (`APR0-1-EPOCH-HISTORY`)** | On `54502d1`, `_requestWithdrawApr0` calls `_settleApr0` before restamping `apr0Users[_user].principalEpoch = currentEpoch` (`Apr0Full.old_request_restamps`). Proved under **`APR0-1-EPOCH-HISTORY`** (`G1Apr0.lean`, `G1Apr0StopSettlement.lean`, `G1Apr0PublicHistory.lean`, `Apr0Full.lean`): principal is counted once and realized interest is bounded by the request-epoch rate when requests belong to the epoch being stopped (`requestEpoch = currentEpoch`) and `Apr0RateFresh` holds. |
| **`LOSS-1`** | **Counterexamples + Proven Variants (`LOSS-1-ALLOC`, `loss1_waterfall_and_accounting_conservation`)** | Pro-rata loss split `floor(L * Q / (A + Q))` between pending withdrawals $Q$ and active capital $A$, plus `BB`-first waterfall absorption and gross loss conservation across pending and active tranches (linked to generated `stopEpoch` under `NegativeWaterfallEnabled`), are proved under `InvFacts` (`G2Loss.lean`, `G2LossClosure.lean`). |
| **`RECOVERY-1`** | **Boundary Obstruction + Proven Variant (`RECOVERY-1-RECEIPTS-BACKED`)** | Client confirmed seniority does not apply in default recovery (`defaultRecoveryRate` is shared across holders). One-time finalization, shared rate, and reserve backing of normal and instant entitlements across `finalizeDefaultRecovery` are proved under `InvFacts`, `DefaultReceiptLedger`, `RefinesPareto`, and `source ≠ strategy` (`G3RecoveryClosure.lean`, `G3Recovery.lean`). |
| **`CLAIM-1`** | **Counterexamples + Proven Variant (`CLAIM-1-SINGLE-USE-RESERVE-BACKED`)** | Single-use receipt zeroing, second-call zero transfer, cross-user frame isolation, and `ReserveBound` solvency across successful normal and instant claims are proved under `InvFacts` and `A2` (`G4Claim.lean`). |

---

## 2. Classification of Standing & Guarantee Assumptions (Expected vs. Issue-Masking vs. Proof-Scoping)

Per client feedback (17 Sep – 7 Oct 2026), every assumption used across the adapted guarantees falls into one of three categories:

### 2.1 Expected Operational, Threat-Model, or Design Assumptions (No Code Change Needed)
1. **Privileged Roles (`owner` / `manager`) Are Trusted Actors (`A4`, `A5`, `A6`)**:
   - *Why expected*: Client confirmed on 17 Sep and 7 Oct 2026 that Pareto is the manager/owner in their threat model: `transferToken` rescue is never called against active reserves (`A4`), `bufferPeriod` (`setEpochParams` is guarded by `!isEpochRunning`) and fee parameters (`setFeeParams`) are kept fixed during running epochs (`A5`), and `isInterestMinted` only transitions monotonically `false -> true` (`A6`).
2. **Management-Fee Exception in `PRICE-1` (`PRICE-1-NO-FEE-EXCEPTIONS`)**:
   - *Why expected*: Client confirmed on 24 Sep 2026 that after activating management fees (e.g. on FalconX), every deposit/withdraw triggers `_accrueManagementFee`, causing a normal management-fee drawdown proportional to `managementFee` and elapsed time (`dt / YEAR`).
3. **Custom Interest Override at `stopEpoch` (`CE-INTEREST-2` / `A-M3b2-1..2`)**:
   - *Why expected*: Client confirmed on 7 Oct 2026 that passing `_newApr = 0` and `_interest > 1` at the end of a fixed-rate epoch is an **intended operational feature** used to force a custom interest amount (for example, to compensate lenders if an epoch started later than scheduled, followed by `setAprs` to restore the rate; note that while `_newApr = 0` is active before `setAprs`, new withdrawal requests use `0%` APR accounting, and `_interest` can be set as low as `pendingWithdrawFees`). Therefore, assuming `_interest = 0` (`A-M3b2-1`/`2`) for standard fixed-rate settlement theorems is an expected path-selection hypothesis, not a bug.
4. **Standard Underlying ERC-20 (`A2`), Opaque Borrower (`A3`), and Monotone Time (`A8`)**:
   - *Why expected*: Vaults use standard underlying tokens (`USDC`, `USDT`, `WETH`), borrowers interact only via `transferFrom`, and EVM block timestamps are monotone.
5. **Keyring Expired Credentials Blocking `requestWithdraw` and Deposits (`A-KEYRING-STATIC`)**:
   - *Why expected*: Client confirmed on 7 Oct 2026 that the `keyringAllowWithdraw` bypass logic was intentionally dropped (leaving the storage variable only for upgrade layout compatibility) and that expired/revoked Keyring credentials **should** block `requestWithdraw` and deposits (note that `claimWithdrawRequest` / `claimInstantWithdrawRequest` do not call `isWalletAllowed`, so already-requested withdrawals remain claimable).
6. **Legacy Proxy Upgrades Executed Without Default / Open Withdrawals (`A-DEPLOY-1` / `A-UPG-LAYOUT`)**:
   - *Why expected*: Client confirmed on 7 Oct 2026 that all major live vaults (except Bastion, which is not being upgraded) have already been upgraded under no-default conditions.

### 2.2 Assumptions That Mask a Code / Logic Edge Case (With Our Recommendations)
1. **Assumption `A7` (No mid-epoch APR setter call) in `APR-1` (`CE-APR-1`)**:
   - *What it masks*: On `54502d1`, `IdleCreditVault.setApr` and `setAprs` do not check `!isEpochRunning`, so calling them mid-epoch mutates `lastApr` and alters running-epoch deposit/withdrawal interest adjustments (and if called during a `0%` APR epoch to set a non-zero APR, causes `stopEpoch` to revert when trying to close the `0%` APR epoch with `_interest > 1`).
   - *Client view*: Agreed that APR should stay fixed during a fixed-rate epoch; low urgency since Pareto is the manager, but may add a guard in a future upgrade.
   - *Recommendation*: Guard `setApr`, `setAprs`, `setAprsWithBuffer`, `setMaxApr`, and `setWhitelistedCDO` with `if (idleCDO != address(0) && IdleCDOEpochVariant(idleCDO).isEpochRunning()) revert NotAllowed();` (preserving pre-link `initialize` behavior when `idleCDO == address(0)`), and in `IdleCDOEpochVariant._stopEpoch` set `isEpochRunning = false` after `_strategy.deposit()` / `_withdrawFromStrategy()` (which require `cdo.isEpochRunning()`) but before `_setScaledApr(_newApr)`.
2. **Checkpoint Coherence `A-P1` Across Mid-Epoch Deposits + Forced Accounting (`CE-4`)**:
   - *What it masks*: `depositDuringEpoch` mints shares at `(amount + trancheInterest) * supply / (lastTrancheNAV + trancheExpected)` while adding only `amount` to `lastNAVAA/BB`. If the owner subsequently calls forced `updateAccounting()` (`skipDefaultCheck = true`) while `isEpochRunning = true`, `priceAA` is recomputed as `lastNAVAA * 1e18 / supply`, which drops below the saved `priceAA`.
   - *PoC for William (`tests/solidity/Price1DepositDuringEpoch.t.sol`)*:
     - `test_CE_4_forcedAccountingAfterMidEpochDepositLowersPriceAA`: In an AA-only vault with `0` fees, a mid-epoch deposit followed by `cdo.updateAccounting()` lowers `priceAA` by 1-wei rounding (`<= 1 ppm` across bounded fuzz runs in `testFuzz_dde_forcedAccounting_dropIsRoundingOnly`).
     - `test_CE_4_materialDropWithJuniorAdjustment`: In a two-tranche (`AA` + `BB`) vault where a `BB` holder requests a withdrawal before `startEpoch` (creating a negative `interestForOverUnderPerformance` adjustment in slot 300), a subsequent `depositDuringEpoch` into `AA` followed by `cdo.updateAccounting()` lowers `priceAA` by `> 1 bp` (~**6.9 bps** in the concrete test).
   - *Recommendation*: Avoid calling forced `cdo.updateAccounting()` while an epoch is running after `depositDuringEpoch` (or if checkpoint coherence must be preserved across mid-epoch forced accounting, cap minted shares at `floor((savedNAV + amount) * 1e18 / savedPrice) - supply`, noting that capping removes the mid-epoch time-value discount).

### 2.3 Proof-Scoping & Model-Refinement Premises (`InvFacts`, `A-P2`, `DefaultReceiptLedger`, `RefinesPareto`, `G28`/`G29`)
- **Cross-Contract Invariant `InvFacts` (`INV-1`)**: Established at fresh generated deployment (`InvFactsDeploy.run_InvFacts`, `InvLedger.run_InvFacts_noFuture`) with subsystem preservation theorems across `finalizeDefault`, withdrawal requests, and claims (`Section 3.8`), and packaged into the conditional step-induction harness `InvLedger.InvFacts_step_facts` parameterized by `InvLedger.InvFactsStepObligations`.
- **Same-Epoch Request Scope (`requestEpoch = currentEpoch`) & `Apr0RateFresh` in `APR0-1`**: In `IdleCreditVault.sol` (`54502d1`), `_requestWithdrawApr0` calls `_settleApr0(_user)` before restamping `apr0Users[_user].principalEpoch = currentEpoch` (`Apr0Full.old_request_restamps`). The public stop-to-settlement theorems (`G1Apr0.public_stop_immediate_settlement_under_facts_fresh` and `G1Apr0.public_stop_epoch_history_settlement_under_facts_fresh`) take `requestEpoch = currentEpoch` and `Apr0RateFresh` (`apr0RateByEpoch[currentEpoch] == 0` prior to `prepareStopEpochWithApr0`) as explicit episode-scoping premises.
- **Boundary & Refinement Premises**: `A-P2` (`NoUnregisteredNavDrop` on accounting steps), `DefaultReceiptLedger` and `source ≠ strategy` (carrying pre-default receipt sums into `finalizeDefaultRecovery`), `NegativeWaterfallEnabled` (linking `LOSS-1` tranche price updates in `stopEpoch`), `RefinesPareto` (linking cross-contract storage views in `Fidelity.lean`), and upstream Verity modeling notes `G28`/`G29` (signed two's-complement vs. unsigned modular addition in `interestForOverUnderPerformance`).

---

## 3. Per-Guarantee Detailed Summary (Theorems, Counterexamples & Receipts)

### 3.1 `PRICE-1` — Tranche Price Preservation and Permitted Reductions
- **What it is about**: Saved `AA` tranche price (`priceAA`) and virtual prices should not decrease across accounting, deposit, withdrawal-request, or epoch-settlement transitions except on a registered borrower loss, a default finalization, or management-fee accrual.
- **Status**: **Original wording refuted by `CE-1` (management fees) and `CE-4` (mid-epoch deposit + forced `updateAccounting`); adapted guarantee `PRICE-1-NO-FEE-EXCEPTIONS` proved over the non-`depositDuringEpoch` episode relation (`G5Price.PriceEpisode`) under `InvFacts` (which discharges `A-P1` and the fee bound of `A-P3`), `A-P2` (`NoUnregisteredNavDrop`), `lastNAVBB < 2^255` (`G5Price.AP3NavBB`), and non-empty `AA` supply (`G5Price.APNonempty`).**
- **Counterexamples**:
  - `ParetoCreditVault.Audit.Verity.Source.Price1.price1_exception_restriction_refuted` (`CE-1`)
  - `ParetoCreditVault.Audit.Verity.Source.Invariant.depositDuringEpoch_can_break_AP1` (`CE-4`, plus Foundry PoC `tests/solidity/Price1DepositDuringEpoch.t.sol`)
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G5Price.lean`, `Price1Proof.lean`)**:
  - `Price1Proof.virtualPriceAux_ge_saved` & `Price1Proof.virtualPriceAux_priceBB_ge_saved`
  - `Price1Proof.epochUpdateAccounting_priceAA_ge` & `Price1Proof.publicUpdateAccounting_priceAA_ge`
  - `Price1Proof.price1_source_entrypoints_under_assumptions`
  - `G5Price.price1_fees_episode` (`Guarantees.price1_no_fee_exceptions_episode`, deriving `A-P1` and the fee bound of `A-P3` from `InvFacts`).
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/G5.lean` and `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`; receipt `audit/receipts/mission-G5-build.json`.

### 3.2 `APR-1` — Current-Epoch APR Stability
- **What it is about**: Once an epoch starts (`isEpochRunning = 1`), the APR used for interest and adjustment calculations remains fixed for the duration of the epoch.
- **Status**: **Refuted on unguarded `54502d1` by `CE-APR-1`; proved under `InvFacts` and assumption `A7` (`G5Apr.apr1_trace_under_invfacts_A7`).**
- **Counterexample**:
  - `ParetoCreditVault.Audit.Verity.Source.Apr1.apr1_stability_refuted` (`CE-APR-1`, plus Foundry PoC `tests/solidity/Apr1Counterexample.t.sol`).
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G5Apr.lean`, `Apr1.lean`)**:
  - `Apr1.apr_used_stable_under_A7` & `G5Apr.apr1_trace_under_invfacts_A7` (`Guarantees.apr1_stable_under_A7`)
  - `Apr1.setAprsWithBuffer_rejected_caller_rolls_back`
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/G5.lean` and `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`; receipt `audit/receipts/mission-G5-build.json`.

### 3.3 `INTEREST-1` — Epoch Interest Accrual, Adjustments & Settlement
- **What it is about**: `startEpoch` commits expected interest from active NAV and `lastApr` plus clamped signed adjustments; mid-epoch deposits/write-offs and withdrawal requests update the adjustment pro-rata; `stopEpoch` settles gross interest and fees once in both cash and minted modes without counting recalled principal as interest.
- **Status**: **Adapted guarantee `INTEREST-1-EPISODE-SETTLEMENT` proved under `InvFacts` at episode start and stop, standard non-override path selection (`_interest = 0`, `_lossAmount = 0`, `pendingApr0Withdraws = 0`), and borrower-pull readiness.** (Note: `CE-INTEREST-2` where `_interest > 1` and `_newApr = 0` was confirmed by the client as an intended manager override mechanism; Verity upstream gap `G28` documents the signed two's-complement vs unsigned modular addition modeling note for `interestForOverUnderPerformance`.)
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G5Interest.lean`, `Interest1Stop.lean`)**:
  - `Interest1.calcInterestWithApr_faithful` & `Interest1Start.startEpoch_expectedEpochInterest`
  - `Interest1Stop.start_trace_cash_settlement` & `Interest1Stop.start_trace_minted_settlement`
  - `G5Interest.interest1_episode_cash_settlement` (`Guarantees.interest1_episode_cash_settlement`) & `G5Interest.interest1_episode_minted_settlement` (`Guarantees.interest1_episode_minted_settlement`)
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/G5.lean` and `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`; receipt `audit/receipts/mission-G5-build.json`.

### 3.4 `APR0-1` — Zero-APR Withdrawal Principal & Realized-Interest Accounting
- **What it is about**: A withdrawal request made during a `0%` APR epoch retains its principal once and receives at most its pro-rata share of that epoch's realized interest at `stopEpoch`, without double-crediting across repeated settlements or later requests.
- **Status**: **Adapted guarantee `APR0-1-EPOCH-HISTORY` proved under `InvFacts`, `RefinesPareto`, `Apr0RateFresh`, and `requestEpoch = currentEpoch` across immediate settlement after a non-default cash stop (`_interest > 1`) and restricted later public histories.**
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G1Apr0.lean`, `G1Apr0StopSettlement.lean`, `G1Apr0PublicHistory.lean`, `Apr0Full.lean`)**:
  - `Apr0Full.generated_settlement_once` & `Apr0Full.generated_second_settlement_no_credit`
  - `Apr0Full.full_domain_rounding` & `Apr0Full.full_domain_residue`
  - `G1Apr0.generated_settlement_with_realized_share` (`Guarantees.apr0_settlement_once_with_realized_share`)
  - `G1Apr0.public_stop_immediate_settlement_under_facts_fresh` (`Guarantees.apr0_public_stop_to_settlement`) & `G1Apr0.public_stop_epoch_history_settlement_under_facts_fresh`
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/G1Apr0.lean` and `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`; receipt `audit/receipts/mission-G1-2-5af1833-build.json`.

### 3.5 `LOSS-1` — Explicit Borrower Loss Allocation & `BB`-First Waterfall
- **What it is about**: When `_stopEpoch` registers an explicit borrower loss $L > 0$ (without default), $L$ is split pro-rata between pending withdrawals $Q$ (`floor(L * Q / (A + Q))`) and active capital $A$, prior-epoch funded receipts are not re-charged, and active loss is absorbed by `BB` first and `AA` second.
- **Status**: **Zero-supply / unguarded exact-equality rounding counterexamples documented; adapted guarantees `LOSS-1-ALLOC` and `loss1_waterfall_and_accounting_conservation` proved under `InvFacts` (accounting for gross explicit loss $L$ vs. net post-interest/fee NAV delta).**
- **Counterexamples (`ParetoCreditVault/Audit/Verity/Source/G2LossClosure.lean`)**:
  - `literal_unguarded_loss1_counterexample_stopEpoch`, `literal_unguarded_loss1_counterexample_invFacts`, `literal_unguarded_loss1_counterexample_zeroSupply`
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G2Loss.lean`, `G2LossClosure.lean`, `Loss1Full.lean`)**:
  - `Loss1Full.cash_explicitAllocation` & `Loss1Full.minted_explicitAllocation` (`LOSS-1-ALLOC`)
  - `G2Loss.stopEpochWithDuration_allocation` (`Guarantees.loss1_pending_active_allocation`)
  - `G2LossClosure.stopEpoch_records_loss_prices_registeredLoss`
  - `G2LossClosure.loss1_waterfall_and_accounting_conservation` (`Guarantees.loss1_bb_first_waterfall_and_conservation`)
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/G2Loss.lean` (128 `#print axioms` checks) and `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`.

### 3.6 `RECOVERY-1` — One-Time Default Finalization & Shared Recovery Rate
- **What it is about**: `finalizeDefault` succeeds at most once after a borrower default, stores a single shared `defaultRecoveryRate` across all eligible holders (regardless of tranche seniority, as confirmed by client), and backs the recovery reserve with real underlying tokens.
- **Status**: **Post-default boundary obstruction `G3RecoveryBoundaryObstruction.ledger_not_implied` documented; adapted guarantee `RECOVERY-1-RECEIPTS-BACKED` proved under `InvFacts`, `DefaultReceiptLedger`, `RefinesPareto`, and external-caller separation (`source ≠ strategy`).**
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G3RecoveryClosure.lean`, `G3Recovery.lean`)**:
  - `G3RecoveryClosure.recovery_receipts_backed` (`Guarantees.recovery1_receipts_backed`)
  - `G3Recovery.defaultReceiptLedger_of_pending_and_zero_rate` & `G3RecoveryClosure.recovery_receipts_backed_of_pending_and_zero_rate` (`Guarantees.recovery1_receipts_backed_of_pending`)
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/G3Recovery.lean` and `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`; receipt `audit/receipts/mission-G3-build.json`.

### 3.7 `CLAIM-1` — Single-Use, Cross-User Isolated, Reserve-Backed Claims
- **What it is about**: Every successful normal or instant withdrawal claim transfers the user's entitlement once, zeroes the receipt so a subsequent repeat claim under residual-clearing premises transfers `0`, preserves all other users' receipts, and never overspends the strategy's underlying reserves (`ReserveBound`).
- **Status**: **Unbacked-reserve counterexamples documented; adapted guarantee `CLAIM-1-SINGLE-USE-RESERVE-BACKED` proved under `InvFacts` and `A2`.**
- **Counterexamples (`ParetoCreditVault/Audit/Verity/Source/G4Claim.lean`)**:
  - `G4Claim.unbacked_funded_claim_reverts_CE` & `G4Claim.unbacked_reserve_post_violates_ReserveBound_CE`
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G4Claim.lean`)**:
  - `G4Claim.claim1_cdo_claimWithdrawRequest` (`Guarantees.claim1_normal_single_use_reserve_backed`) & `G4Claim.claim1_cdo_claimInstantWithdrawRequest` (`Guarantees.claim1_instant_single_use_reserve_backed`)
  - `G4Claim.strategy_claimWithdrawRequest_clears_receipts` & `G4Claim.strategy_claimInstantWithdrawRequest_clears_receipts`
  - `G4Claim.strategy_claimWithdrawRequest_second_call_zero` & `G4Claim.strategy_claimInstantWithdrawRequest_second_call_zero`
  - `G4Claim.strategy_claimWithdrawRequest_other_user_frame` & `G4Claim.strategy_claimInstantWithdrawRequest_other_user_frame`
  - `G4Claim.strategy_claimWithdrawRequest_reserve_backed` & `G4Claim.strategy_claimInstantWithdrawRequest_reserve_backed`
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/G4Claim.lean` (38 `#print axioms` checks) and `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`; receipt `audit/receipts/mission-G4-build.json`.

### 3.8 `INV-1` — 23-Clause Cross-Contract Invariant (`InvFacts`)
- **What it is about**: `InvFacts` (`ParetoCreditVault/Audit/Verity/Source/InvInterface.lean`) packages the 23-clause cross-contract storage, reserve-backing, checkpoint, and receipt-ledger invariant linking `IdleCDOEpochVariant`, `IdleCreditVault`, `IdleCDOTranche`, and `ERC20`.
- **Establishment & Subsystem Preservation (`Guarantees.lean`, `InvFactsDeploy.lean`, `InvFinalizeCheckpoint.lean`, `InvClaimsStampClosure.lean`, `InvLedgerStep.lean`)**:
  - Established at fresh generated deployment with empty initial receipt maps (`InvFactsDeploy.run_InvFacts` and `InvLedger.run_InvFacts_noFuture`, aliased as `Guarantees.inv1_established_at_deployment`).
  - Concrete public-entrypoint preservation theorems across `finalizeDefault` (`Invariant.cdo_finalizeDefault_preserves_FinalizeInvD`, aliased as `Guarantees.inv1_preserved_by_finalizeDefault`), strategy/CDO withdrawal requests (`Invariant.strategy_requestWithdraw_preserves_InvD`, `Invariant.strategy_requestInstantWithdraw_preserves_InvD`), and normal/instant claims (`Invariant.InvClaimsStamp.cdo_claim_preserves_StampCurrent` and `Invariant.cdo_claimInstantWithdrawRequest_preserves_InvD`, aliased as `Guarantees.inv1_preserved_by_claims`).
  - Step-induction packaging across the pending-withdrawal ledger (`InvLedger.InvFacts_step_facts`, aliased as `Guarantees.inv1_preserved_by_ledger_step`, parameterized by `InvLedger.InvFactsStepObligations`).
