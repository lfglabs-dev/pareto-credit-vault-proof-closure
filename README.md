# Pareto Credit Vault Formal Verification (`pareto-credit-vault-proof-closure`)

Source-mapped formal verification and Foundry differential test suite for the **Pareto Credit Vault** smart contracts ([`Idle-Labs/idle-tranches @ 508955c350`](https://github.com/Idle-Labs/idle-tranches/tree/508955c350a2094c6f9a83617b57e96bb5d305ba), PR [#112](https://github.com/Idle-Labs/idle-tranches/pull/112), updated from `2ac4eab34d`, `440fe500bf`, and `54502d1`), developed by [LFG Labs](https://lfglabs.dev) using Lean 4 (`v4.31.0`) and the [Verity](https://github.com/lfglabs-dev/verity) formal verification framework as part of the Pareto Credit Vault security audit.

---

## Scope & Architecture

This repository contains the 1-to-1 generated Verity contract model, machine-checked Lean 4 proofs, and Foundry differential tests for the four core contracts in scope:

- `IdleCDOEpochVariant` (`ParetoCreditVault/Audit/Verity/Source/Cdo/IdleCDOEpochVariant.lean`)
- `IdleCDOCreditVault` (`ParetoCreditVault/Audit/Verity/Source/Cdo/IdleCDOCreditVault.lean`)
- `IdleCreditVault` (`ParetoCreditVault/Audit/Verity/Source/Strategy/IdleCreditVault.lean`)
- `IdleCDOTranche` (`ParetoCreditVault/Audit/Verity/Source/Tokens/IdleCDOTranche.lean`)

All **536 Lean modules** compile with zero `sorry`, `admit`, custom `axiom`, or `native_decide` declarations, relying solely on Lean's three standard foundational axioms (`propext`, `Classical.choice`, and `Quot.sound`).

---

## Verified Safety Guarantees

Top-level theorem aliases for all 7 formal guarantees and the 23-clause cross-contract invariant are packaged in [`ParetoCreditVault/Audit/Verity/Source/Guarantees.lean`](ParetoCreditVault/Audit/Verity/Source/Guarantees.lean) and axiom-audited in [`ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean`](ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean):

| Guarantee | Description | Top-Level Theorems (`Guarantees.lean`) |
| :--- | :--- | :--- |
| **`PRICE-1`** | Tranche price preservation across deposits, withdrawal requests, accounting updates, and epoch stops (except on borrower loss, default, or management fee accrual; pro-rata `AA`/`BB` management fee split verified; all 9 A-P2 CDO token backing obligations B0–B8 proved and wired into backed `PRICE-1`). | `price1_no_fee_exceptions_episode`, `price1_full_lifecycle_episode`, `price1_backed_lifecycle_episode`, `price1_backed_lifecycle_witness`, `backing_all_obligations`, `price1_managementFee_pro_rata_split_witness`, `price1_managementFee_tiny_BB_survives_witness` |
| **`APR-1`** | Current-epoch APR stability while an epoch is running (manager `!isEpochRunning` guard enforced on wired CDOs; public 1-arg `setApr` removed in favor of internal `_setApr` at `2ac4eab34d`). | `apr1_stable_under_A7`, `apr1_manager_setApr_reverts_while_running`, `apr1_internal_setApr_buffer_witness` |
| **`INTEREST-1`** | Epoch expected interest commitment at `startEpoch`, pro-rata mid-epoch signed adjustments, and one-time settlement at `stopEpoch` (cash and minted modes). | `interest1_episode_cash_settlement`, `interest1_episode_minted_settlement` |
| **`APR0-1`** | Zero-APR withdrawal request principal retention and pro-rata realized interest share without double-crediting. | `apr0_settlement_once_with_realized_share`, `apr0_public_stop_to_settlement` |
| **`LOSS-1`** | Explicit borrower loss pro-rata split between pending withdrawals and active capital, with `BB`-first waterfall absorption and gross loss conservation. | `loss1_pending_active_allocation`, `loss1_bb_first_waterfall_and_conservation` |
| **`RECOVERY-1`** | One-time post-default finalization, shared `defaultRecoveryRate` across eligible receipts, and strategy reserve backing. | `recovery1_receipts_backed`, `recovery1_cdo_finalizeDefault_receipts_backed` |
| **`CLAIM-1`** | Single-use normal and instant withdrawal claims, receipt zeroing on claim, cross-user receipt isolation, and `ReserveBound` solvency. | `claim1_normal_single_use_reserve_backed`, `claim1_instant_single_use_reserve_backed` |
| **`INV-1`** | 23-clause cross-contract state invariant (`InvFacts`) establishment at deployment and preservation across key transitions. | `inv1_established_at_deployment`, `inv1_preserved_by_finalizeDefault`, `inv1_preserved_by_claims`, `inv1_preserved_by_ledger_step` |

---

## Repository Layout

- [`ParetoCreditVault/`](ParetoCreditVault/) — Lean 4 specifications, generated Verity contract models, invariant proofs, and guarantee theorems.
  - [`ParetoCreditVault/Audit/Verity/Source/Guarantees.lean`](ParetoCreditVault/Audit/Verity/Source/Guarantees.lean) — Canonical index of top-level guarantee theorems.
  - [`ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/`](ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/) — Kernel axiom verification (`#print axioms`) for every theorem track.
- [`audit/`](audit/) — Audit documentation and machine-readable registries:
  - [`audit/FINAL-REPORT.md`](audit/FINAL-REPORT.md) — Detailed technical summary of guarantees, assumptions, counterexamples, and theorems.
  - [`audit/FINDINGS.md`](audit/FINDINGS.md) — Detailed counterexample witnesses and optional hardening diffs.
  - [`audit/PROPERTIES.md`](audit/PROPERTIES.md) — Formal property definitions.
  - [`audit/guarantees.yaml`](audit/guarantees.yaml) & [`audit/assumptions.yaml`](audit/assumptions.yaml) — Machine-readable guarantee and assumption registries.
  - [`audit/source-map.yaml`](audit/source-map.yaml) — Function-by-function mapping between pinned Solidity (`508955c350`) and the Verity Lean model.
- [`tests/solidity/`](tests/solidity/) — Foundry differential replay and fuzz tests against the pinned Solidity contracts in [`reference/solidity/`](reference/solidity/).

---

## Reproducing the Proofs & Tests

### 1. Lean 4 Formal Proofs
Requires [elan](https://github.com/leanprover/elan) with toolchain `leanprover/lean4:v4.31.0`:

```bash
lake build ParetoCreditVault
lake build ParetoCreditVault.Audit.Verity.Source.AxiomsTrack.Guarantees
```

### 2. Foundry Differential & PoC Tests
Requires [Foundry](https://book.getfoundry.sh/) (`solc 0.8.10`):

```bash
forge test -vv
```
