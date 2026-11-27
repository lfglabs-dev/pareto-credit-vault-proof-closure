# Pareto Credit Vault Formal Audit: Final Guarantee & Invariant Report

**Repository**: `lfglabs-dev/pareto-credit-vault-proof-closure`  
**Target Solidity Source**: [`Idle-Labs/idle-tranches @ 508955c350`](https://github.com/Idle-Labs/idle-tranches/tree/508955c350a2094c6f9a83617b57e96bb5d305ba) (PR [#112](https://github.com/Idle-Labs/idle-tranches/pull/112), updated from `2ac4eab34d`, `440fe500bf`, and `54502d1`; `IdleCDOEpochVariant`, `IdleCDOCreditVault`, `IdleCreditVault`, `IdleCDOTranche`, `ERC20`)  
**Compiler Profile**: `solc 0.8.10`, optimizer runs `1` (`IdleCDOEpochVariant`, `IdleCDOCreditVault`) and `999999` (`IdleCreditVault`)  
**Proof Engine**: Lean 4 (`v4.31.0`) + Verity EDSL (`verity_contract` 1-to-1 generated model; **536 Lean modules**, **31 `AxiomsTrack/*` audit modules**, **0 pending obligations**, **74/74 Foundry tests passing**)  
**Axiom Footprint**: Standard foundational Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). No proof placeholders (`sorry`, `admit`), project `axiom` declarations, or `native_decide` uses in executable Lean code (`5,959` `#print axioms` checks across all 31 `AxiomsTrack/*` modules, including `45/45` theorems in `AxiomsTrack/Guarantees.lean`).

---

## 1. Executive Summary & Alignment with Client Feedback

All **7 of 7 original audit guarantees** (`PRICE-1`, `APR-1`, `INTEREST-1`, `APR0-1`, `LOSS-1`, `RECOVERY-1`, `CLAIM-1`) have been formally resolved on `main` against the generated 1-to-1 Verity contract models (`ParetoCreditVault/Audit/Verity/Source/{Cdo,Strategy,Tokens}`).

For each guarantee, we either proved the statement directly or constructed a **kernel-checked counterexample** on the generated model, identified the exact additional assumption required to prove the adapted guarantee, and reviewed each assumption and finding with the Pareto team (William / `@bugduino`) on 17 Sep, 24 Sep, and 7 Oct 2026:

| Guarantee | Final Status | Summary of Resolution & Client Alignment |
| :--- | :--- | :--- |
| **`PRICE-1`** | **Counterexamples (`CE-1`, `CE-4`) + `MGMT-BB-1..3` Fixed at `440fe500bf` + A-P2 Backing Closure (`B0`–`B8`) & Proven Backed Variant (`PRICE-1-BACKED-LIFECYCLE`)** | Management-fee drawdown (`CE-1`, waived at `epochNumber() == 0`) and continuous fee accrual across buffer/overdue periods (`FEE-OVERDUE-1`) are confirmed expected by client; PR #112 (`440fe500bf`, `508955c350`) fixes 2-tranche pro-rata fee allocation and small-`BB` wipeout (`Guarantees.price1_managementFee_pro_rata_split_witness`, `Guarantees.price1_managementFee_tiny_BB_survives_witness`) and moves performance-fee booking into `_stopEpoch` / `_projectedTrancheNAV`. Mid-epoch deposit checkpoint dilution (`CE-4`) is gated by `!isAYSActive` and mitigated by exact `lastNAV * 1e18` share math. All 9 A-P2 CDO token backing obligations (`Pending.BackingAll`, B0–B8) are proved (`Guarantees.backing_all_obligations`) and discharge the per-step `A-P2` (`NoUnregisteredNavDrop`) premise in **`PRICE-1-BACKED-LIFECYCLE`** (`Guarantees.price1_backed_lifecycle_episode`, `Guarantees.price1_backed_lifecycle_witness`), alongside `Guarantees.price1_no_fee_exceptions_episode` and `Guarantees.price1_full_lifecycle_episode` (`G5Price.lean`, `BackingAll.lean`). |
| **`APR-1`** | **`CE-APR-1` & `APR-BUFFER-BYPASS-1` Fixed (`6703f28`, `2ac4eab34d`) + Proven Variant (`APR-1` under `A7`)** | PR #112 (`6703f28`) adds `if (_cdo != address(0) && msg.sender != _cdo && isEpochRunning()) revert NotAllowed()` (`Guarantees.apr1_manager_setApr_reverts_while_running`), and `2ac4eab34d` (preserved at `508955c350`) replaces public 1-arg `setApr` with `internal` `_setApr`, requiring external APR updates to go through paired `setAprs` / `setAprsWithBuffer` (`Guarantees.apr1_internal_setApr_buffer_witness` characterizes the isolated internal helper). Proved under **`A7`** (`G5Apr.lean`). |
| **`INTEREST-1`** | **Counterexample (`CE-INTEREST-2`) + Proven Unconditional Variant (`INTEREST-1-EPISODE-SETTLEMENT`, `0 pending`)** | Client confirmed on 7 Oct 2026 that the `_stopEpoch` interest override when `_newApr == 0` (`CE-INTEREST-2`) is **expected by design** (blocked at `440fe500bf` when `_lossAmount != 0`). All 8 `Pending.FeeFloor*` obligations are proved (`PENDING.md`, `N = 0` pending), discharging `WriteoffMath` unconditionally; full episode settlement in both cash and minted modes (updated for `508955c350` `startEpoch` accounting prelude and `_stopEpoch` performance-fee booking) is proved under **`A-M3b2-1`/`2`** (`G5Interest.lean`, `Interest1Stop.lean`). |
| **`APR0-1`** | **Proven Variant (`APR0-1-EPOCH-HISTORY`)** | `_requestWithdrawApr0` calls `_settleApr0` before restamping `apr0Users[_user].principalEpoch = currentEpoch` (`Apr0Full.old_request_restamps`). Proved under **`APR0-1-EPOCH-HISTORY`** (`G1Apr0.lean`, `G1Apr0StopSettlement.lean`, `G1Apr0PublicHistory.lean`, `Apr0Full.lean`): principal is counted once and realized interest is bounded by the request-epoch rate when requests belong to the epoch being stopped (`requestEpoch = currentEpoch`) and `Apr0RateFresh` holds. |
| **`LOSS-1`** | **`LOSS-ORDER-1` Fixed at `440fe500bf` + Proven Variants (`LOSS-1-ALLOC`, `loss1_waterfall_and_accounting_conservation`)** | PR #112 (`ccdd105`, `120e8da`) skips gross-interest settlement and performance-fee minting when `_lossAmount != 0` and clamps `writeOffDeposit` interest subtraction. Pro-rata loss split `floor(L * Q / (A + Q))` between pending withdrawals $Q$ and active capital $A$, plus `BB`-first waterfall absorption and gross loss conservation, are proved under `InvFacts` (`G2Loss.lean`, `G2LossClosure.lean`). |
| **`RECOVERY-1`** | **Boundary Obstruction + Proven Variant (`RECOVERY-1-RECEIPTS-BACKED`)** | Client confirmed seniority does not apply in default recovery (`defaultRecoveryRate` is shared across holders). One-time finalization, shared rate, and reserve backing of normal and instant entitlements across `finalizeDefaultRecovery` are proved under `InvFacts`, `DefaultReceiptLedger`, `RefinesPareto`, and `source ≠ strategy` (`G3RecoveryClosure.lean`, `G3Recovery.lean`). |
| **`CLAIM-1`** | **Counterexamples + Proven Variant (`CLAIM-1-SINGLE-USE-RESERVE-BACKED`)** | Single-use receipt zeroing, second-call zero transfer, cross-user frame isolation, and `ReserveBound` solvency across successful normal and instant claims are proved under `InvFacts` and `A2` (`G4Claim.lean`). |

---

## 2. Classification of Assumptions

To make the audit results easy to review, we group the assumptions used in our proofs into three simple categories:
1. **Normal protocol and environment assumptions** (confirmed with Pareto, no code change needed).
2. **Assumptions that hide a real code edge case** (where we recommend a fix or operational rule).
3. **Internal proof hypotheses** (how our Lean theorems connect together across calls).

### 2.1 Normal Protocol & Environment Assumptions (No Code Change Needed)
1. **Owner and manager are trusted roles (`A4`, `A5`, `A6`)**:
   - Pareto operates the `owner` and `manager` roles. We assume the owner does not drain active reserves via the emergency `transferToken` rescue function (`A4`), fee and buffer parameters are not changed mid-epoch (`A5`), and the interest settlement mode (`isInterestMinted`) only ever switches from cash to minted, never back (`A6`).
2. **Continuous management fees (`CE-1`, `FEE-OVERDUE-1` / `PRICE-1-NO-FEE-EXCEPTIONS`)**:
   - When management fees are active (`epochNumber() >= 1`, e.g. on FalconX), each deposit, withdrawal, or epoch settlement accrues the fee continuously for the time elapsed since `latestHarvestBlock` (including buffer periods and any delay past `epochEndDate`). If the accrued fee exceeds gain over that interval, `priceAA` decreases accordingly. Pareto confirmed continuous management-fee accrual is intended by design.
   - At `440fe500bf` (PR #112), management fees are waived at `epochNumber() == 0` and allocated pro-rata across `AA` and `BB` by tranche NAV (`Guarantees.price1_managementFee_pro_rata_split_witness`).
3. **Manual interest override when stopping an epoch (`CE-INTEREST-2` / `A-M3b2-1..2`)**:
   - Passing `_newApr = 0` and `_interest > 1` in `stopEpoch` lets the manager force a custom interest amount even at the end of a fixed-rate epoch. William confirmed this is intentional (used for example to compensate lenders when an epoch starts late, before setting the APR back). Our standard fixed-rate interest theorem therefore assumes the normal path `_interest = 0`.
4. **Standard tokens (`A2`), standard borrower transfers (`A3`), and time only moves forward (`A8`)**:
   - The underlying token is a standard ERC-20 (`USDC`, `USDT`, `WETH`) without transfer fees or rebasing (`A2`), the borrower only interacts via `transferFrom` (`A3`), and `block.timestamp` never goes backward from one transaction to the next (`A8`).
5. **Expired Keyring credentials block new withdrawal requests and deposits (`A-KEYRING-STATIC`)**:
   - William confirmed that `keyringAllowWithdraw` was intentionally removed from the code logic (kept in storage only to preserve proxy storage layout) and that users with expired Keyring credentials should be blocked from calling `requestWithdraw` or depositing. Already requested withdrawals can still be claimed.
6. **Live vault upgrades were done on clean state (`A-DEPLOY-1` / `A-UPG-LAYOUT`)**:
   - All live vaults being upgraded (all except Bastion) were upgraded when no default was active.

### 2.2 Remediated Prior Findings & Remaining Edge Cases at `508955c350`
1. **Mid-epoch APR guard (`CE-APR-1` Fixed) & buffer 1-arg `setApr` removal (`APR-BUFFER-BYPASS-1` Fixed at `2ac4eab34d`, preserved at `508955c350`)**:
   - *Status at `508955c350`*: `IdleCreditVault._setApr` checks `if (_cdo != address(0) && msg.sender != _cdo && IIdleCDOEpochVariant(_cdo).isEpochRunning()) revert NotAllowed()`, and `_stopEpoch` clears `isEpochRunning = false` before `_setScaledApr(_newApr)` (`Guarantees.apr1_manager_setApr_reverts_while_running`). Commit `2ac4eab34d` removes the public 1-arg `setApr` entrypoint in favor of `internal` `_setApr`, so external APR updates during the buffer must go through paired `setAprs` or `setAprsWithBuffer`, both of which update `unscaledApr` before calling `_setApr` (`Guarantees.apr1_internal_setApr_buffer_witness` characterizes the isolated internal helper; verified in `tests/solidity/Apr1Counterexample.t.sol`).
2. **Performance-fee settlement & `startEpoch` accounting checkpoint (`508955c350`)**:
   - *Status at `508955c350`*: Performance-fee booking moved out of `_updateAccounting` / `_virtualPriceAux` into `_stopEpoch` (`unclaimedFees += _performanceFee(_grossInterest - _pendingWithdrawFees, unclaimedFees - openingUnclaimedFees)`) and `_projectedTrancheNAV`, with `_performanceFee(interest, managementFees)` taxing only interest remaining after management fees. `startEpoch` now runs `_updateAccounting()` right after `_skimDonatedAssets()` before snapshotting `public openingUnclaimedFees`. All 7 guarantees, `INV-1`, and all 9 A-P2 backing proofs (`B0`–`B8`) are re-verified on `508955c350` (`SPEC-CHANGES.md` §8–§9).
3. **Continuous management-fee accrual past `epochEndDate` (`FEE-OVERDUE-1`, Expected by Design / Informational)**:
   - *Behavior*: Once `epochNumber() >= 1`, fixed-rate borrower interest is determined by `epochDuration` (`IdleCreditVaultImpliedPrice.sol:58`), whereas `_calculateManagementFee` (`IdleCDOCreditVault.sol:575-579`) and `impliedVirtualPrice` (`IdleCreditVaultImpliedPrice.sol:35-39`) accrue management fees continuously over `block.timestamp - latestHarvestBlock` (`tests/solidity/Price1FeeAccrual.t.sol`).
   - *Disposition*: Confirmed expected by design (continuous management fees).
4. **Mid-epoch deposit checkpoint dilution (`A-P1` / `CE-4`, Mitigated)**:
   - *Status at `508955c350`*: `_mintShares` and `_trancheToUnderlyings` use exact `lastNAV * ONE_TRANCHE_TOKEN` instead of saved `priceAA`/`priceBB`, and `_projectedTrancheNAV` replaces `_netGainAfterFees`. `depositDuringEpoch` remains blocked when `isAYSActive == true` (`Guarantees.ce4_depositDuringEpoch_reverts_when_AYS_active`). When `isAYSActive == false`, `depositDuringEpoch` still credits principal `amount` to `lastNAVAA` while minting against projected NAV (`Guarantees.ce4_depositDuringEpoch_preserves_lastNAVAA_accounting`).
   - *Recommendation*: Keep `isAYSActive = true` on 2-tranche vaults and avoid forced mid-epoch `cdo.updateAccounting()`.
5. **Management fees in two-tranche vaults (`MGMT-BB-1..3`, Fixed at `440fe500bf`, preserved at `508955c350`)**:
   - *Status at `508955c350`*: `_virtualPriceAux` allocates `_managementFees` pro-rata by tranche NAV (`bbFee = _managementFees * bbNav / _lastNAV`), caps `BB` credit loss at `bbNav - bbFee`, tracks `pendingManagementFees` across mid-epoch/buffer updates, and prevents fee-only `BB` wipeouts (`Guarantees.price1_managementFee_pro_rata_split_witness`, `Guarantees.price1_managementFee_tiny_BB_survives_witness`, `tests/solidity/Price1ManagementFeeBB.t.sol`).
6. **Loss ordering in `_stopEpoch` (`LOSS-ORDER-1` Fixed) & `writeOffDeposit` (`WRITE-OFF-AYS-1`, Low/Info)**:
   - *Status at `508955c350`*: `_stopEpoch` with `_lossAmount != 0` reverts on positive `_interest` or `_interest == 1`, sets `expectedEpochInterest = _pendingWithdrawFees`, and skips gross-interest `_updateAccounting()` and performance-fee minting before burning `_lossAmount`. `writeOffDeposit` prorates interest and clamps `expectedEpochInterest` at `feeFloor`, while `_withdrawOps` still updates `trancheAPRSplitRatio` mid-epoch when `isAYSActive == true` (`WRITE-OFF-AYS-1`).
7. **Factory governance & Keyring admin (`FACTORY-GOV-1`, `KEYRING-ADMIN-1`, Low / Info)**:
   - *Note*: In peripheral `IdleCreditVaultFactory.sol`, `DEPLOYER` is an immutable whitelist co-admin (`L27, 364-371`), `_checkMinimumFees` (`L333`) uses `&&` (allowing `0/0` fee deployments if either floor is `0`), `DEFAULT_FEE_SPLIT = 0`, and `_finalizeKeyringAdmin` transfers `KeyringIdleWhitelist` admin to vault `manager` by design.

### 2.3 Internal Proof Hypotheses (How the Lean Proofs Connect)
These hypotheses do not ask for any code or operational change from Pareto; they simply state the pre-conditions of our Lean theorems when analyzing a single step or episode:
- **Valid contract state (`InvFacts` / `INV-1`)**: Our theorems assume the vault starts from a coherent storage state (`InvFacts`, 23 clauses). We proved that fresh deployment establishes `InvFacts` and proved preservation across key entrypoints (`finalizeDefault`, withdrawal requests, and claims; see Section 3.8).
- **CDO token backing (`BackingInv` / `A-P2` Discharged, `0 pending`)**: For `PRICE-1`, the former per-step assumption `A-P2` (`NoUnregisteredNavDrop` / `lifecycleNoUnregisteredNavDrop`) is now **discharged** from the CDO token backing invariant `BackingDefs.BackingInv` (`navAA + navBB + (unclaimedFees - pendingMgmtFees) <= stratBal`, `pendingMgmtFees <= unclaimedFees`, `SupplyZeroImpliesNavZero`, `feeReceiver != this`, `owner != this`) together with the `int256` balance range `stratBalOf s < 2^255` (`Guarantees.price1_backed_lifecycle_episode`). All 9 per-entrypoint establishment and preservation obligations (`Pending.BackingAll`, B0–B8) are proved (`Guarantees.backing_all_obligations`) under their minimal kernel-counterexample-justified premises (`SPEC-CHANGES.md` §9.1: distinct tranches `aa ≠ bb` in `CdoWired`, `StratBalLeSupply` for deposits, `RecoveryOpenOrInstant` and `CdoDoesNotRequestItself` for withdrawal requests/claims, and `0 < supplyAA` for `finalizeDefault`).
- **Single-epoch scope for `0%` APR withdrawals (`requestEpoch = currentEpoch` & `Apr0RateFresh`)**: In `508955c350` (as in `440fe500bf` and `54502d1`), making a new APR0 withdrawal request automatically settles any previous APR0 request first (`_settleApr0`). Our stop-to-settlement proof scopes the episode to requests made in the closing epoch with a fresh rate slot (`apr0RateByEpoch[currentEpoch] == 0` before `stopEpoch`).
- **Step-level inputs**:
  - For `PRICE-1` (legacy `price1_no_fee_exceptions_episode` / `price1_full_lifecycle_episode`): `A-P2` (`NoUnregisteredNavDrop`); eliminated in `Guarantees.price1_backed_lifecycle_episode` via `BackingInv` + `stratBalOf < 2^255`.
  - For `RECOVERY-1`: pre-default withdrawal receipts match the pending ledger when entering default (`DefaultReceiptLedger`), and the address supplying recovered funds is external (`source ≠ strategy`).
  - For `LOSS-1`: when linking the loss waterfall to tranche prices in `stopEpoch`, `skipDefaultCheck` is enabled (`NegativeWaterfallEnabled`).
  - For cross-contract calls: storage reads across CDO, Strategy, and Tranche contracts are linked (`RefinesPareto`), and signed adjustments stay within `int256` bounds (`G28` is closed by faithful signed `addPanic (toInt256 adjustment) diff` in `requestWithdraw`; see `audit/VERITY-GAPS.md` for `G29`).

---

## 3. Per-Guarantee Detailed Summary (Theorems & Counterexamples)

### 3.1 `PRICE-1`: Tranche Price Preservation, A-P2 Backing Closure, and Permitted Reductions
- **What it is about**: Saved `AA` tranche price (`priceAA`) and virtual prices should not decrease across accounting, deposit, withdrawal-request, or epoch-settlement transitions except on a registered borrower loss, a default finalization, or management-fee accrual.
- **Status**: **Original wording refuted by `CE-1` (management fees) and `CE-4` (mid-epoch deposit + forced `updateAccounting`); adapted guarantees `PRICE-1-NO-FEE-EXCEPTIONS` (`G5Price.price1_fees_episode`), `PRICE-1-FULL-LIFECYCLE` (`G5Price.price1_full_lifecycle_episode`), and the A-P2-discharged **`PRICE-1-BACKED-LIFECYCLE`** (`Guarantees.price1_backed_lifecycle_episode`, covering public `depositAA`, `depositBB`, `startEpoch`, `requestWithdraw`, `updateAccounting`, `stopEpochWithDuration`, and `finalizeDefault` with **no** per-step `NoUnregisteredNavDrop` / `lifecycleNoUnregisteredNavDrop` hypothesis) are proved, together with all 9 A-P2 CDO token backing obligations (`Guarantees.backing_all_obligations` / `Pending.BackingAll`, B0–B8, `0 pending`).**
- **Counterexamples & Remediation Witnesses**:
  - `ParetoCreditVault.Audit.Verity.Source.Price1.price1_exception_restriction_refuted` (`CE-1`, waived at `epochNumber() == 0`)
  - `ParetoCreditVault.Audit.Verity.Source.Invariant.depositDuringEpoch_can_break_AP1` (`CE-4`, plus Foundry PoC `tests/solidity/Price1DepositDuringEpoch.t.sol`)
  - `MGMT-BB-1..3` remediated at `440fe500bf` (and preserved at `508955c350`): `Guarantees.price1_managementFee_pro_rata_split_witness` and `Guarantees.price1_managementFee_tiny_BB_survives_witness` (`tests/solidity/Price1ManagementFeeBB.t.sol`); continuous management-fee accrual (including past `epochEndDate`, `FEE-OVERDUE-1`, expected by design) verified in `tests/solidity/Price1FeeAccrual.t.sol`.
- **Proven Variant & A-P2 Backing Theorems (`G5Price.lean`, `Price1Lifecycle.lean`, `Price1Proof.lean`, `BackingAll.lean`, `BackingShard*.lean`, `BackingRequestProof.lean`, `BackingFinalizeProved.lean`)**:
  - `Price1Proof.virtualPriceAux_ge_saved` & `Price1Proof.virtualPriceAux_priceBB_ge_saved`
  - `Price1Proof.epochUpdateAccounting_priceAA_ge` & `Price1Proof.publicUpdateAccounting_priceAA_ge`
  - `Price1Proof.price1_source_entrypoints_under_assumptions`
  - `G5Price.price1_fees_episode` (`Guarantees.price1_no_fee_exceptions_episode`, deriving `A-P1` and the fee bound of `A-P3` from `InvFacts`)
  - `G5Price.price1_full_lifecycle_episode` (`Guarantees.price1_full_lifecycle_episode`, extending episode closure to `depositAA`, `depositBB`, `startEpoch`, and `requestWithdraw`)
  - `BackingAll.backingAll_proved` (`Guarantees.backing_all_obligations`: discharges all 9 `Pending.Backing*` obligations B0–B8 — `BackingShardAccountingProof.backingAccounting_proved`, `BackingShardDeploy.backingDeploy_proved`, `BackingShardDepositProof.backingDeposit_proved`, `BackingRequestProof.backingRequest_proved`, `BackingAll.backingWriteOff_proved`, `BackingAll.backingStart_proved`, `BackingShardStopEpochProof.backingStop_proved`, `BackingFinalizeProved.backingFinalize_proved`, `BackingShardDeploy.backingPreserve_proved`)
  - `BackingAll.price1_backed_lifecycle_episode` (`Guarantees.price1_backed_lifecycle_episode`, replacing per-step `A-P2` with `BackingInv` and `stratBalOf < 2^255`) and `BackingAll.price1_backed_lifecycle_witness` (`Guarantees.price1_backed_lifecycle_witness`).
- **Axiom Verification**: `AxiomsTrack/G5.lean`, `AxiomsTrack/Backing*.lean` (`Backing.lean`, `BackingAccounting.lean`, `BackingAll.lean`, `BackingDeploy.lean`, `BackingDeposit.lean`, `BackingFinalize2.lean`, `BackingRequest.lean`, `BackingStop.lean`, `BackingStopEpoch.lean`, `BackingWriteOff.lean`), and `AxiomsTrack/Guarantees.lean`.

### 3.2 `APR-1`: Current-Epoch APR Stability
- **What it is about**: Once an epoch starts (`isEpochRunning = 1`), the APR used for interest and adjustment calculations remains fixed for the duration of the epoch.
- **Status**: **Remediated for manager setters on wired CDOs (`CE-APR-1` fixed at `6703f28`; `APR-BUFFER-BYPASS-1` fixed at `2ac4eab34d` by making `_setApr` internal); proved under `InvFacts` and assumption `A7` (`G5Apr.apr1_trace_under_invfacts_A7`).**
- **Remediation & Internal Helper Witnesses**:
  - `Guarantees.apr1_manager_setApr_reverts_while_running` (`Apr1.ce_manager_setApr_reverts_while_running`: `CE-APR-1` fixed at `6703f28`)
  - `Guarantees.apr1_internal_setApr_buffer_witness` (`Apr1.internal_setApr_buffer_writes_lastApr_preserves_unscaled`: isolated internal `_setApr` characterization; external `APR-BUFFER-BYPASS-1` fixed at `2ac4eab34d`, verified in `tests/solidity/Apr1Counterexample.t.sol`).
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G5Apr.lean`, `Apr1.lean`)**:
  - `Apr1.apr_used_stable_under_A7` & `G5Apr.apr1_trace_under_invfacts_A7` (`Guarantees.apr1_stable_under_A7`)
  - `Apr1.setApr_nonCdo_running_rolls_back`, `Apr1.setAprs_nonCdo_running_rolls_back`, `Apr1.setAprsWithBuffer_nonCdo_running_rolls_back`
- **Axiom Verification**: `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/G5.lean` and `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`.

### 3.3 `INTEREST-1`: Epoch Interest Accrual, Adjustments & Settlement
- **What it is about**: `startEpoch` commits expected interest from active NAV and `lastApr` plus clamped signed adjustments; mid-epoch deposits/write-offs and withdrawal requests update the adjustment pro-rata; `stopEpoch` settles gross interest and fees once in both cash and minted modes without counting recalled principal as interest.
- **Status**: **Adapted guarantee `INTEREST-1-EPISODE-SETTLEMENT` proved under `InvFacts` at episode start and stop, standard non-override path selection (`_interest = 0`, `_lossAmount = 0`, `pendingApr0Withdraws = 0`), and borrower-pull readiness.** (Note: `CE-INTEREST-2` where `_interest > 1` and `_newApr = 0` was confirmed by the client as an intended manager override mechanism; `G28` in `requestWithdraw` is closed by faithful signed `Int256` checked addition `addPanic (toInt256 adjustment) diff`.)
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G5Interest.lean`, `Interest1Stop.lean`)**:
  - `Interest1.calcInterestWithApr_faithful` & `Interest1Start.startEpoch_expectedEpochInterest`
  - `Interest1Stop.start_trace_cash_settlement` & `Interest1Stop.start_trace_minted_settlement`
  - `G5Interest.interest1_episode_cash_settlement` (`Guarantees.interest1_episode_cash_settlement`) & `G5Interest.interest1_episode_minted_settlement` (`Guarantees.interest1_episode_minted_settlement`)
- **Axiom Verification**: `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/G5.lean` and `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`.

### 3.4 `APR0-1`: Zero-APR Withdrawal Principal & Realized-Interest Accounting
- **What it is about**: A withdrawal request made during a `0%` APR epoch retains its principal once and receives at most its pro-rata share of that epoch's realized interest at `stopEpoch`, without double-crediting across repeated settlements or later requests.
- **Status**: **Adapted guarantee `APR0-1-EPOCH-HISTORY` proved under `InvFacts`, `RefinesPareto`, `Apr0RateFresh`, and `requestEpoch = currentEpoch` across immediate settlement after a non-default cash stop (`_interest > 1`) and restricted later public histories.**
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G1Apr0.lean`, `G1Apr0StopSettlement.lean`, `G1Apr0PublicHistory.lean`, `Apr0Full.lean`)**:
  - `Apr0Full.generated_settlement_once` & `Apr0Full.generated_second_settlement_no_credit`
  - `Apr0Full.full_domain_rounding` & `Apr0Full.full_domain_residue`
  - `G1Apr0.generated_settlement_with_realized_share` (`Guarantees.apr0_settlement_once_with_realized_share`)
  - `G1Apr0.public_stop_immediate_settlement_under_facts_fresh` (`Guarantees.apr0_public_stop_to_settlement`) & `G1Apr0.public_stop_epoch_history_settlement_under_facts_fresh`
- **Axiom Verification**: `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/G1Apr0.lean` and `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`.

### 3.5 `LOSS-1`: Explicit Borrower Loss Allocation & `BB`-First Waterfall
- **What it is about**: When `_stopEpoch` registers an explicit borrower loss $L > 0$ (without default), $L$ is split pro-rata between pending withdrawals $Q$ (`floor(L * Q / (A + Q))`) and active capital $A$, prior-epoch funded receipts are not re-charged, and active loss is absorbed by `BB` first and `AA` second.
- **Status**: **Zero-supply / unguarded exact-equality rounding counterexamples documented; adapted guarantees `LOSS-1-ALLOC` and `loss1_waterfall_and_accounting_conservation` proved under `InvFacts` (accounting for gross explicit loss $L$ vs. net post-interest/fee NAV delta).**
- **Ordering (`LOSS-ORDER-1` Fixed at `440fe500bf`, Foundry `tests/solidity/Price1ManagementFeeBB.t.sol`)**: At `440fe500bf`, `_stopEpoch` with `_lossAmount != 0` skips gross-interest `_updateAccounting()` and performance-fee minting (`expectedEpochInterest = _pendingWithdrawFees`) before burning `_lossAmount` and running `_forceUpdateAccounting()`.
- **Counterexamples (`ParetoCreditVault/Audit/Verity/Source/G2LossClosure.lean`)**:
  - `literal_unguarded_loss1_counterexample_stopEpoch`, `literal_unguarded_loss1_counterexample_invFacts`, `literal_unguarded_loss1_counterexample_zeroSupply`
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G2Loss.lean`, `G2LossClosure.lean`, `Loss1Full.lean`)**:
  - `Loss1Full.cash_explicitAllocation` & `Loss1Full.minted_explicitAllocation` (`LOSS-1-ALLOC`)
  - `G2Loss.stopEpochWithDuration_allocation` (`Guarantees.loss1_pending_active_allocation`)
  - `G2LossClosure.stopEpoch_records_loss_prices_registeredLoss`
  - `G2LossClosure.loss1_waterfall_and_accounting_conservation` (`Guarantees.loss1_bb_first_waterfall_and_conservation`)
- **Axiom Verification**: `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/G2Loss.lean` (128 `#print axioms` checks) and `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`.

### 3.6 `RECOVERY-1`: One-Time Default Finalization & Shared Recovery Rate
- **What it is about**: `finalizeDefault` succeeds at most once after a borrower default, stores a single shared `defaultRecoveryRate` across all eligible holders (regardless of tranche seniority, as confirmed by client), and backs the recovery reserve with real underlying tokens.
- **Status**: **Post-default boundary obstruction `G3RecoveryBoundaryObstruction.ledger_not_implied` documented; adapted guarantee `RECOVERY-1-RECEIPTS-BACKED` proved both at the strategy recovery step and directly at the public CDO entrypoint `IdleCDOEpochVariant.finalizeDefault` under `InvFacts`, `DefaultReceiptLedger`, `RefinesPareto`, and external-caller separation (`source ≠ strategy`).**
- **Proven Variant Theorems (`ParetoCreditVault/Audit/Verity/Source/G3RecoveryClosure.lean`, `G3RecoveryCdoPrefix.lean`, `G3Recovery.lean`)**:
  - `G3RecoveryClosure.recovery_receipts_backed` (`Guarantees.recovery1_receipts_backed`)
  - `G3Recovery.defaultReceiptLedger_of_pending_and_zero_rate` & `G3RecoveryClosure.recovery_receipts_backed_of_pending_and_zero_rate` (`Guarantees.recovery1_receipts_backed_of_pending`)
  - `G3RecoveryClosure.cdo_finalizeDefault_receipts_backed` (`Guarantees.recovery1_cdo_finalizeDefault_receipts_backed`, lifting recovery backing directly to the public CDO `finalizeDefault` entrypoint)
- **Axiom Verification**: `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/G3Recovery.lean` and `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`.

### 3.7 `CLAIM-1`: Single-Use, Cross-User Isolated, Reserve-Backed Claims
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
- **Axiom Verification**: `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/G4Claim.lean` (38 `#print axioms` checks) and `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`.

### 3.8 `INV-1`: 23-Clause Cross-Contract Invariant (`InvFacts`)
- **What it is about**: `InvFacts` (`ParetoCreditVault/Audit/Verity/Source/InvInterface.lean`) packages the 23-clause cross-contract storage, reserve-backing, checkpoint, and receipt-ledger invariant linking `IdleCDOEpochVariant`, `IdleCreditVault`, `IdleCDOTranche`, and `ERC20`.
- **Establishment & Subsystem Preservation (`Guarantees.lean`, `InvFactsDeploy.lean`, `InvFinalizeCheckpoint.lean`, `InvClaimsStampClosure.lean`, `InvLedgerStep.lean`)**:
  - Established at fresh generated deployment with empty initial receipt maps (`InvFactsDeploy.run_InvFacts` and `InvLedger.run_InvFacts_noFuture`, aliased as `Guarantees.inv1_established_at_deployment`).
  - Concrete public-entrypoint preservation theorems across `finalizeDefault` (`Invariant.cdo_finalizeDefault_preserves_FinalizeInvD`, aliased as `Guarantees.inv1_preserved_by_finalizeDefault`), strategy/CDO withdrawal requests (`Invariant.strategy_requestWithdraw_preserves_InvD`, `Invariant.strategy_requestInstantWithdraw_preserves_InvD`), and normal/instant claims (`Invariant.InvClaimsStamp.cdo_claim_preserves_StampCurrent` and `Invariant.cdo_claimInstantWithdrawRequest_preserves_InvD`, aliased as `Guarantees.inv1_preserved_by_claims`).
  - Step-induction packaging across the pending-withdrawal ledger (`InvLedger.InvFacts_step_facts`, aliased as `Guarantees.inv1_preserved_by_ledger_step`, parameterized by `InvLedger.InvFactsStepObligations`).
