# Pareto Credit Vault — Formal Verification Proofs

Machine-checked Lean 4 proofs ([Verity](https://github.com/lfglabs-dev/verity)) and Foundry differential tests for **Pareto Credit Vault** (`IdleCDOEpochVariant`, `IdleCDOCreditVault`, `IdleCreditVault`, `IdleCDOTranche`) at [`Idle-Labs/idle-tranches @ 4b5b4a5b90`](https://github.com/Idle-Labs/idle-tranches/tree/4b5b4a5b9077e7b24397fb2a03f0d2997cb5c274) ([PR #112](https://github.com/Idle-Labs/idle-tranches/pull/112)), by [Verity Labs](https://veritylabs.dev).

All **536 Lean modules** build with zero `sorry`, `admit`, custom `axiom`, or `native_decide` declarations (relying only on Lean's standard axioms: `propext`, `Classical.choice`, `Quot.sound`), and all **83 Foundry tests** pass across 17 suites (`solc 0.8.10`).

## Quick Start

### 1. Verify the Lean 4 Proofs

Requires [elan](https://github.com/leanprover/elan) (the toolchain `leanprover/lean4:v4.31.0` is pinned in [`lean-toolchain`](lean-toolchain)):

```bash
lake build
```

To build and check only the top-level guarantees and their `#print axioms` audit:

```bash
lake build ParetoCreditVault.Audit.Verity.Source.Guarantees
lake build ParetoCreditVault.Audit.Verity.Source.AxiomsTrack.Guarantees
```

### 2. Run the Foundry Tests

Requires [Foundry](https://book.getfoundry.sh/) (`solc 0.8.10` is pinned in [`foundry.toml`](foundry.toml)):

```bash
forge test --root . -vvv
```

To run a single test file (for example, the mid-epoch deposit reproduction):

```bash
forge test --root . --match-path tests/solidity/Price1DepositDuringEpoch.t.sol -vvv
```

## Navigating the Repository

- [`ParetoCreditVault/Audit/Verity/Source/Guarantees.lean`](ParetoCreditVault/Audit/Verity/Source/Guarantees.lean) — Entry point indexing all 7 guarantees, the 23-clause cross-contract invariant, and the CDO token-backing invariant.
- [`ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/`](ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/) — Kernel `#print axioms` verification for every theorem track (start with [`AxiomsTrack/Guarantees.lean`](ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean)).
- [`ParetoCreditVault/Audit/Verity/Source/Cdo/`](ParetoCreditVault/Audit/Verity/Source/Cdo/), [`Strategy/`](ParetoCreditVault/Audit/Verity/Source/Strategy/), [`Tokens/`](ParetoCreditVault/Audit/Verity/Source/Tokens/) — One-to-one Verity contract models for the pinned Solidity.
- [`reference/solidity/`](reference/solidity/) — Pinned Solidity source closure at `4b5b4a5b90` (checksums in [`reference/source-provenance.json`](reference/source-provenance.json)).
- [`tests/solidity/`](tests/solidity/) — Foundry differential replays, regressions, and invariant fuzz tests.

## Guarantee Index (`Guarantees.lean`)

| Guarantee | Key Theorems |
| :--- | :--- |
| **`PRICE-1`** | `price1_backed_lifecycle_episode`, `backing_all_obligations`, `price1_no_fee_exceptions_episode`, `price1_full_lifecycle_episode` |
| **`APR-1`** | `apr1_stable_under_A7`, `apr1_manager_setApr_reverts_while_running` |
| **`INTEREST-1`** | `interest1_episode_cash_settlement`, `interest1_episode_minted_settlement` |
| **`APR0-1`** | `apr0_settlement_once_with_realized_share`, `apr0_public_stop_to_settlement` |
| **`LOSS-1`** | `loss1_pending_active_allocation`, `loss1_bb_first_waterfall_and_conservation`, `loss1_single_tranche_fixed_rate_interest_before_loss_witness` |
| **`RECOVERY-1`** | `recovery1_receipts_backed`, `recovery1_cdo_finalizeDefault_receipts_backed` |
| **`CLAIM-1`** | `claim1_normal_single_use_reserve_backed`, `claim1_instant_single_use_reserve_backed` |
| **`INV-1`** | `inv1_established_at_deployment`, `inv1_preserved_by_finalizeDefault`, `inv1_preserved_by_claims`, `inv1_preserved_by_ledger_step` |
