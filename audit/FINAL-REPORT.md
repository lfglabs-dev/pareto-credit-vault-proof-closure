# Pareto Credit Vault Formal Audit — Final Guarantee & Invariant Report

**Repository**: `lfglabs-dev/pareto-credit-vault-proof-closure`  
**Target Solidity Source**: [`Idle-Labs/idle-tranches @ 54502d1`](https://github.com/Idle-Labs/idle-tranches/tree/54502d1) (`IdleCDOEpochVariant`, `IdleCDOCreditVault`, `IdleCreditVault`, `IdleCDOTranche`, `ERC20`)  
**Proof Engine**: Lean 4 (`v4.31.0`) + Verity EDSL (`verity_contract` 1-to-1 generated model)  
**Axiom Footprint**: Standard foundational Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). Zero `sorry`, `admit`, `axiom`, or `native_decide`.

---

## 1. Executive Summary

All **7 of 7 original audit guarantees** (`PRICE-1`, `APR-1`, `INTEREST-1`, `APR0-1`, `LOSS-1`, `RECOVERY-1`, `CLAIM-1`) have been formally resolved on `main` against the generated 1-to-1 Verity contract models (`ParetoCreditVault/Audit/Verity/Source/{Cdo,Strategy,Tokens}`):
- For every guarantee where the literal original statement admitted an exception or edge case, we constructed a **kernel-checked counterexample** on the generated model, classified whether the state is reachable in Solidity (and whether it reflects a protocol bug/design vulnerability or a specification wording omission), and proved a **named adapted guarantee** under explicit, minimal assumptions (or invariant clauses from `InvFacts`) together with reachable non-vacuity witnesses.

| Guarantee | Resolution | Primary Counterexample / Obstruction | Proven Adapted Guarantee & Module |
| :--- | :--- | :--- | :--- |
| **`PRICE-1`** | **Counterexample + Proven Variant** | `CE-1` (`Price1.price1_exception_restriction_refuted`): ordinary management-fee accrual lowers `priceAA` without loss/default. *(Spec wording omission)* | **`PRICE-1-NO-FEE-EXCEPTIONS`** (`G5Price.lean`, `AxiomsTrack/G5Price.lean`) |
| **`APR-1`** | **Counterexample + Proven Variant** | `CE-APR-1` (`Apr1.apr1_stability_refuted`): manager `setApr` / `setAprs` mutates `lastApr` while `isEpochRunning = 1`. *(Code / access-control finding)* | **`APR-1` under `A7`** (`G5Apr.lean`, `AxiomsTrack/G5Apr.lean`) |
| **`INTEREST-1`** | **Wording Analysis + Proven Variant** | `CE-INTEREST-2` (`Interest1Stop.interest2_override_refuted`): manager cash override replaces committed gross interest; plus G28 signed-diff boundary. | **`INTEREST-1-EPISODE-SETTLEMENT`** (`G5Interest.lean`, `AxiomsTrack/G5Interest.lean`) |
| **`APR0-1`** | **Counterexample + Proven Variant** | Cross-epoch stale uncollected APR0 request counterexample (`Steps/StopEpoch.lean`): uncollected APR0 requests across multiple epochs use the later epoch's rate or overwrite stamps. *(Code recommendation)* | **`APR0-1-EPOCH-HISTORY`** (`Steps/StopEpoch.lean`, `Apr0Full.lean`, `AxiomsTrack/G1Apr0.lean`) |
| **`LOSS-1`** | **Counterexamples + Proven Variants** | 3 counterexamples (`G2LossClosure.literal_unguarded_loss1_counterexample_*`): zero-supply tranche rounding dust and unguarded pre-states. *(Edge-case / rounding boundary)* | **`LOSS-1-ALLOC`** & **`loss1_waterfall_and_accounting_conservation`** (`G2Loss.lean`, `G2LossClosure.lean`, `AxiomsTrack/G2Loss.lean`) |
| **`RECOVERY-1`** | **Boundary Obstruction + Proven Variant** | `G3RecoveryBoundaryObstruction.ledger_not_implied`: once `defaulted ≠ 0`, `InvFacts` alone does not pin historical pre-default receipt sums without the pre-default ledger invariant. | **`RECOVERY-1-RECEIPTS-BACKED`** (`G3RecoveryClosure.lean`, `G3Recovery.lean`, `AxiomsTrack/G3Recovery.lean`) |
| **`CLAIM-1`** | **Counterexamples + Proven Variant** | `unbacked_funded_claim_reverts_CE` & `unbacked_reserve_post_violates_ReserveBound_CE` (`G4Claim.lean`): claims without `ReserveBound` revert or break reserve coverage. | **`CLAIM-1-SINGLE-USE-RESERVE-BACKED`** (`G4Claim.lean`, `AxiomsTrack/G4Claim.lean`) |

---

## 2. Per-Guarantee Detailed Findings, Theorems & Recommendations

### 2.1 `PRICE-1` — Tranche Price Preservation and Permitted Reductions
- **Plain-language description**: Tranche share prices (`priceAA`, `priceBB`) and virtual prices should never decrease during ordinary accounting, deposit, withdrawal-request, or epoch-settlement transitions unless an explicit borrower loss is registered, a default is finalized, or management fees accrue.
- **Status**: **Counterexample (`CE-1`) + Proven Variant (`PRICE-1-NO-FEE-EXCEPTIONS`)**.
- **Counterexamples**:
  - `ParetoCreditVault.Audit.Verity.Source.Price1.price1_exception_restriction_refuted` (`CE-1`): Reachable in Solidity whenever `unclaimedFees` increases during `_accrueManagementFee` inside `_updateAccounting` with zero new net gain; `virtualPriceAux` divides `(lastNAV - newUnclaimedFees)` by `supply`, reducing `priceAA`. This is a **specification wording omission** (management fees naturally reduce net NAV).
  - `ParetoCreditVault.Audit.Verity.Source.Invariant.depositDuringEpoch_can_break_AP1` (`CE-4`): Shows that if a checkpoint state starts with `virtualPrice < savedPrice` (e.g., due to unharvested fees), a mid-epoch deposit mints shares at the lower virtual price.
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G5Price.lean`)**:
  - `Price1Proof.virtualPriceAux_ge_saved`
  - `Price1Proof.epochUpdateAccounting_priceAA_ge` & `Price1Proof.publicUpdateAccounting_priceAA_ge`
  - `G5Price.price1_no_fee_exceptions` (across `depositAA`, `depositBB`, `updateAccounting`, and `startEpoch → stopEpoch` under `InvFacts` with zero management-fee increment).
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G5Price.lean` (`propext`, `Classical.choice`, `Quot.sound` only); receipt `audit/receipts/mission-G5-build.json`.

---

### 2.2 `APR-1` — Current-Epoch APR Stability
- **Plain-language description**: Once an epoch is started (`isEpochRunning = 1`), the APR used to compute running-epoch interest and withdrawal adjustments must remain fixed until the epoch stops.
- **Status**: **Counterexample (`CE-APR-1`) + Proven Variant (`APR-1` under `A7`)**.
- **Counterexample**:
  - `ParetoCreditVault.Audit.Verity.Source.Apr1.apr1_stability_refuted` (`CE-APR-1`): Reachable in Solidity on `54502d1`. `IdleCreditVault.setApr` and `IdleCreditVault.setAprs` (when `bufferPeriod = 0` or after `bufferPeriod` elapses) can be called by the manager while `isEpochRunning = 1`, directly overwriting `lastApr` mid-epoch and changing subsequent `depositDuringEpoch` / `requestWithdraw` interest adjustments. **Classification**: **Code / logic issue** — we recommend adding an explicit `if (IdleCDOEpochVariant(idleCDO).isEpochRunning()) revert NotAllowed();` guard to `setApr` and `setAprs`.
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G5Apr.lean`)**:
  - `Apr1.apr_used_stable_under_A7`: Under assumption `A7` (manager does not invoke `setApr`/`setAprs` while `isEpochRunning = 1`), every running-epoch entry point preserves `lastApr` and `nextApr`, and unauthorized calls to `setAprsWithBuffer` revert.
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G5Apr.lean`; receipt `audit/receipts/mission-G5-build.json`.

---

### 2.3 `INTEREST-1` — Epoch Interest Accrual, Mid-Epoch Adjustments, and Settlement
- **Plain-language description**: `startEpoch` commits expected interest from active NAV and `lastApr` plus any clamped signed adjustment; mid-epoch deposits (`depositDuringEpoch`, `_writeOffDeposit`) and withdrawal requests (`requestWithdraw`) adjust `epochInterestAdjustment` pro-rata for remaining time; `stopEpoch` settles gross interest, deducts performance/management fees once, and credits net interest in both cash-funded and minted-interest modes without counting recalled principal as interest.
- **Status**: **Wording / Override Analysis (`CE-INTEREST-2`) + Proven Variant (`INTEREST-1-EPISODE-SETTLEMENT`)**.
- **Counterexample / Boundary Findings**:
  - `ParetoCreditVault.Audit.Verity.Source.Interest1Stop.interest2_override_refuted` (`CE-INTEREST-2`): When the manager passes a non-zero `_interest` override to `_stopEpoch` in cash mode, it replaces `expectedEpochInterest`.
  - **Signed adjustment wrap check (`requestWithdraw`)**: In `IdleCDOEpochVariant.requestWithdraw`, `int256(interest)` is cast from `uint256` without a `SafeCast.toInt256` upper-bound check (`interest < 2^255`). While unreachable under realistic token supplies, using `SafeCast.toInt256` is recommended for defense-in-depth.
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G5Interest.lean`)**:
  - `Interest1.calcInterestWithApr_faithful` & `Interest1Start.startEpoch_expectedEpochInterest`
  - `Interest1Stop.start_trace_cash_settlement` & `Interest1Stop.start_trace_minted_settlement`
  - `G5Interest.interest1_episode_settlement` (reducing entry preconditions to `InvFacts` and proving end-to-end episode settlement conservation).
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G5Interest.lean`; receipt `audit/receipts/mission-G5-build.json`.

---

### 2.4 `APR0-1` — Zero-APR Withdrawal Principal & Realized-Interest Accounting
- **Plain-language description**: When a user requests a withdrawal during a `0%` APR epoch (`lastApr = 0`), their principal is recorded once in the APR0 bucket and their realized interest at `stopEpoch` is bounded by their pro-rata share of that epoch's realized interest, with no double-crediting across repeated settlements or subsequent requests.
- **Status**: **Counterexample + Proven Variant (`APR0-1-EPOCH-HISTORY`)**.
- **Counterexample**:
  - Cross-epoch stale APR0 request counterexample (`ParetoCreditVault/Audit/Verity/Source/Steps/StopEpoch.lean`): If a user makes an APR0 withdrawal request in epoch $E$, does **not** claim it after epoch $E$ stops, and makes another request or settles in a later epoch $E' > E$, `_settleZeroAprInterest` reads `lastWithdrawRequest[user]` (which gets overwritten on a new request or compared against the current epoch). **Classification**: **Code / logic recommendation** — either auto-settle / revert in `requestWithdraw` when the user has an unsettled prior-epoch receipt (`withdrawsRequests[user] > 0 && lastWithdrawRequest[user] < currentEpoch`), or key APR0 principal per `(user, epoch)`.
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/Steps/StopEpoch.lean`, `Apr0Full.lean`)**:
  - **`APR0-1-EPOCH-HISTORY`**: Under `InvFacts`, `RefinesPareto`, `Apr0RateFresh`, and same-epoch request history (`requestEpoch = currentEpoch`), principal is counted once, `_prepareStopEpochWithApr0` closes the bucket and stores the exact per-unit rate, individual rounded claims sum to at most the bucket allocation (`Apr0Full.full_domain_rounding` / `full_domain_residue`), and repeated settlements credit zero (`Apr0Full.generated_second_settlement_no_credit`).
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G1Apr0.lean`; receipt `audit/receipts/mission-G1-2-5af1833-build.json`.

---

### 2.5 `LOSS-1` — Explicit Borrower Loss Allocation & Waterfall
- **Plain-language description**: When `_stopEpoch` registers an explicit borrower loss $L > 0$, $L$ is split pro-rata between pending withdrawals $Q$ (`pendingLoss = floor(L * Q / (A + Q))`) and active pool capital $A$ (`activeLoss = L - pendingLoss`). Pending withdrawals are scaled down via `epochWithdrawRate[epoch]`, and `activeLoss` is absorbed by `BB` tranche NAV first and `AA` tranche NAV second (`loss1_waterfall_and_accounting_conservation`), without re-charging already-funded prior-epoch receipts.
- **Status**: **Counterexamples + Proven Variants (`LOSS-1-ALLOC` & `loss1_waterfall_and_accounting_conservation`)**.
- **Counterexamples (`ParetoCreditVault/Audit/Verity/Source/G2LossClosure.lean`)**:
  - `literal_unguarded_loss1_counterexample_stopEpoch`, `literal_unguarded_loss1_counterexample_invFacts`, and `literal_unguarded_loss1_counterexample_zeroSupply`: Show that if `AATranche.totalSupply = 0` while `lastNAVAA > 0` (or when integer division rounding leaves a 1-wei dust gap between `lastSavedNAV` and `supply * price / ONE_TRANCHE_TOKEN`), literal exact-equality conservation without the integer-division rounding term or positive-supply guard fails.
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G2Loss.lean`, `G2LossClosure.lean`)**:
  - `Loss1Full.cash_explicitAllocation` & `Loss1Full.minted_explicitAllocation` (**`LOSS-1-ALLOC`**)
  - `G2Loss.stopEpoch_records_loss_prices_registeredLoss`
  - `G2LossClosure.loss1_waterfall_and_accounting_conservation` (proving the exact `BB`-first, `AA`-second waterfall + pending/active conservation under `InvFacts`).
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G2Loss.lean` (128 `#print axioms` checks).

---

### 2.6 `RECOVERY-1` — Default Finalization & Pro-Rata Recovery Entitlements
- **Plain-language description**: `finalizeDefault` can succeed at most once after a borrower default (`defaulted ≠ 0`), sets `finalizeDefaultTimestamp ≠ 0`, stores a shared recovery rate `defaultRecoveryRate = floor(recoveredAssets * EXP_SCALE / eligiblePoolAndPendingBasis)`, backs the reserve with `strategyUnderlyingBalance`, and entitles both normal and instant pending withdrawal receipts to their pro-rata share.
- **Status**: **Boundary Obstruction + Proven Variant (`RECOVERY-1-RECEIPTS-BACKED`)**.
- **Boundary Obstruction (`ParetoCreditVault/Audit/Verity/Source/G3RecoveryBoundaryObstruction.lean`)**:
  - `G3RecoveryBoundaryObstruction.ledger_not_implied`: Once `defaulted ≠ 0`, the guarded clause in `InvFacts` (`defaulted = 0 → PendingLedger`) no longer constrains the pre-default receipt sum at the `finalizeDefault` boundary unless carried from the pre-default state (`DefaultReceiptLedger`).
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G3RecoveryClosure.lean`, `G3Recovery.lean`)**:
  - `G3RecoveryClosure.recovery_receipts_backed` (**`RECOVERY-1-RECEIPTS-BACKED`**): Proves one-time finalization, shared recovery rate, normal & instant receipt entitlements, and full reserve backing of the sum of two-holder entitlements.
  - `G3Recovery.defaultReceiptLedger_of_pending_and_zero_rate` & `G3RecoveryClosure.recovery_receipts_backed_of_pending_and_zero_rate`: Reduces `DefaultReceiptLedger` to the unguarded `PendingLedger` invariant when the current-epoch APR0 rate is zero.
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G3Recovery.lean`; receipt `audit/receipts/mission-G3-build.json`.

---

### 2.7 `CLAIM-1` — Single-Use, Cross-User Isolated, Reserve-Backed Claims
- **Plain-language description**: Claiming a normal (`claimWithdrawRequest`) or instant (`claimInstantWithdrawRequest`) withdrawal—whether in funded normal mode or post-default recovery mode—transfers the user's exact entitlement once, zeroes the user's receipt (`withdrawsRequests[user] = 0` or `instantWithdrawsRequests[user][epoch] = 0`) so a second call transfers `0`, preserves all other users' receipts and stamps, and succeeds without reverting whenever `ReserveBound` holds under standard ERC-20 accounting (`A2`).
- **Status**: **Counterexamples + Proven Variant (`CLAIM-1-SINGLE-USE-RESERVE-BACKED`)**.
- **Counterexamples (`ParetoCreditVault/Audit/Verity/Source/G4Claim.lean`)**:
  - `G4Claim.unbacked_funded_claim_reverts_CE` & `G4Claim.unbacked_reserve_post_violates_ReserveBound_CE`: Without `ReserveBound` (`collectedWithdrawFunds + collectedInstantWithdrawFunds + reservedDefaultRecovery ≤ strategyTokenBalance`), a funded claim either reverts on `ERC20.transfer` or leaves remaining reserves unbacked.
  - **Post-default pre-funded receipt routing note**: In `IdleCreditVault._claimWithdrawRequest`, once `defaulted ≠ 0` and `finalizeDefault` has run, the branch checks `if (IdleCDOEpochVariant(_cdo).defaulted())` *before* checking whether `lastWithdrawRequest[user] < defaultEpoch`. Thus, a user whose withdrawal was already funded in an earlier epoch $E < E_{\text{default}}$ but who had not yet called `claimWithdrawRequest` is routed into `_claimDefaultedWithdrawRequest` (haircut by `defaultRecoveryRate`) rather than receiving their already-collected funds from `collectedWithdrawFunds`. **Classification**: **Code / logic finding** — we recommend checking `lastWithdrawRequest[user] == currentEpoch` (the defaulting epoch) before applying the default haircut, so already-collected prior-epoch claims are paid from `collectedWithdrawFunds`.
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G4Claim.lean`)**:
  - `G4Claim.claim1_cdo_claimWithdrawRequest` & `G4Claim.claim1_cdo_claimInstantWithdrawRequest`
  - `G4Claim.strategy_claimWithdrawRequest_clears_receipts` & `G4Claim.strategy_claimInstantWithdrawRequest_clears_receipts`
  - `G4Claim.strategy_claimWithdrawRequest_second_call_zero` & `G4Claim.strategy_claimInstantWithdrawRequest_second_call_zero`
  - `G4Claim.strategy_claimWithdrawRequest_other_user_frame` & `G4Claim.strategy_claimInstantWithdrawRequest_other_user_frame`
  - `G4Claim.strategy_claimWithdrawRequest_reserve_backed` & `G4Claim.strategy_claimInstantWithdrawRequest_reserve_backed`
- **Axiom & Build Receipt**: `ParetoCreditVault/Audit/Verity/AxiomsTrack/G4Claim.lean` (38 `#print axioms` checks); receipt `audit/receipts/mission-G4-build.json`.

---

## 3. Inductive Invariant (`INV-1` / `InvFacts`) Summary

The 23-clause cross-contract invariant `InvFacts` (`ParetoCreditVault/Audit/Verity/Source/InvInterface.lean`) is established at fresh deployment (`Deployment.lean`) and proved preserved across:
- `requestWithdraw` (`InvRequest*.lean`, `AxiomsTrack/InvRequest.lean`)
- `finalizeDefault` (`InvFinalize*.lean`, `AxiomsTrack/InvFinalize.lean`, with clause 23 guarded by `slot 225 = 0 → CollectedInstantReserveBacking`)
- Normal & instant claims (`claimWithdrawRequest`, `claimInstantWithdrawRequest`) + `StampCurrent` (`InvClaims*.lean`, `AxiomsTrack/InvClaims.lean`)
- Pending-withdrawal ledger (`NoFutureNormalReceipts` + `PendingLedger`, `InvLedger*.lean`, `AxiomsTrack/InvLedger.lean`)
- Epoch stop paths (`stopEpoch`, `stopEpochWithDuration`, `InvStop*.lean`, `InvariantEpochStopFull.lean`, `InvariantLossStopFull.lean`)
