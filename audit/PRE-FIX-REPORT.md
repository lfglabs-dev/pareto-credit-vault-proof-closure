# Pareto Credit Vault — pre-fix audit report

**Client:** Thomas Marchand, LFG Labs
**Engagement:** source-faithful accounting assessment of the Pareto Credit Vault
**Repository:** `lfglabs-dev/pareto-credit-vault-proof-closure` (private)
**Branch:** `assessment/source-faithful-accounting` — PR #1
**Pinned at:** `078ec57fd994b43bd331a3948cef2539092f0f73`
**Lean tree at the pin:** `f9232a3f898ea593b1b56229eb0d5053b66da96b`
**Date:** 2026-09-23
**Status of all seven guarantees: OPEN.**

This is a *pre-fix* report. It states what has been machine-checked so far,
what has been refuted, and what remains open, at the pin above. It is written
before any remediation of the two findings it records. It makes no claim that
is not backed by an artifact in this repository; §11 lists the git blob SHA of
every artifact it cites, so each claim can be checked against a fixed byte
sequence.

---

## 1. Summary

Seven mandatory guarantees were taken from the SHA-checked owner brief and
recorded verbatim in `audit/guarantees.yaml`. All seven are **OPEN**. Two carry
a machine-checked **counterexample** against the guarantee as originally
stated; five carry a machine-checked **start fragment** and no counterexample.

| id | guarantee | status | primary result | Spark build |
|---|---|---|---|---|
| PRICE-1 | Price preservation and permitted reductions | OPEN — **refuted as stated** | **CE-1**: management-fee accrual reduces `priceAA` in an ordinary accounting step, with no registered loss and no default | 11 (`b9344ff`, job `9ce49f65`) |
| APR-1 | Current-epoch APR stability | OPEN — **refuted as stated**, theorem under A7 | **CE-APR-1**: the manager's `setApr` moves the APR used for calculations while `isEpochRunning = 1` | 14 (`0555927`, job `91f4ab9f`) |
| INTEREST-1 | Correct epoch interest/settlement | OPEN — start fragment | `calcInterestWithApr_faithful` / `calcInterest_faithful`, quantified over all states | 17 (`d5ae666`, job `7164a369`) |
| APR0-1 | APR-zero principal/interest once | OPEN — start fragment | independent-domain rate/rounding witnesses + generated slot layout | 21 (`2f95c0b`, job `6d054d6c`) |
| LOSS-1 | Explicit-loss allocation | OPEN — start fragment | independent-domain split/BB-first witnesses + three kernel witnesses on generated bodies | 22 (`ce987dd`, job `2655037d`) |
| RECOVERY-1 | One-time backed default finalization | OPEN — start fragment | double-finalization guard and reserve-accrual lock kernel-witnessed on the generated bodies | 24 (`d1bd2ef`, job `0bd63358`) |
| CLAIM-1 | Complete single-use claims / reserve protection | OPEN — start fragment | per-step reserve conservation and the `subPanic` overdraw revert on the generated transfer bodies | 28 (`ed1f30f`, job `3655cd41`) + 29 fresh checkout (`74d9bf9`, job `664d96dd`) |

The two counterexamples are the substantive findings of the engagement so far.
Both reproduce on the pinned Solidity by inspection of the source text, and
CE-APR-1 additionally by an executed Forge replay (§8).

Neither counterexample is a defect of the model: in both cases the generated
model and the pinned Solidity agree, and the guarantee statement is what does
not hold of the code.

---

## 2. Reproduction basis

Everything below is reproducible from the pin without access to the mission
workspaces that produced it.

**Head identity.** `git ls-remote` resolves
`refs/heads/assessment/source-faithful-accounting` to
`5e16aefa2aac467925bad722950262ff6e6539b4`; this report's pin `078ec57` is the
docs-only commit on top of it that carries the registry fixes of §10 and
`audit/briefs/pre-fix-report.md`.

**The head's Lean tree is the tree that was built.** The `ParetoCreditVault/`
git tree object is `f9232a3f898ea593b1b56229eb0d5053b66da96b` at `ed1f30f`
(Spark build 28), at `74d9bf9` (Spark build 29), at `6687e58`, at the PR head
`5e16aef` and at this pin `078ec57`. Every commit after `74d9bf9` touches only
`audit/` and `tests/solidity/`. So the build-28 and build-29 receipts validate
the Lean tree of this pin verbatim, and the axiom lines quoted in §6 are the
axiom lines of the code as it stands at the pin — not of an earlier tree.

**Gate-4 independence.** Spark build 29
(`audit/receipts/dgx-source-lib-build-74d9bf9-freshcheckout.json`, job
`664d96dd`, exit 0, 2052 s, 1269 Lake jobs, `dirty=0`) was run from a clean
clone of the branch head with no overlay, and reproduces build 28's job count,
its 17/17 `#check_contract` results and every axiom line. The evidence does not
depend on the mission workspace that produced it. Its `validation` block
records `source_bundle_digest`
`58da384779677e3e015a31259d1efd08f992e067d02e7e0c8205a2959be3370b` and
`base_tree_sha` `6c54544a97549926a6c8c282598f92de6aac14af`.

**Pins.** All recorded in `audit/artifacts.lock.json`:

| what | pin |
|---|---|
| Solidity source under assessment | `Idle-Labs/idle-tranches` `54502d162e58fef706e7c3dfd24e59c442ae5576` (tree `1555e6aaab66a686f8018793642c998c741f2a2f`) |
| Verity | `lfglabs-dev/verity` `6cbcbd515e6500172f4b9832b7f0ff047e2015ff` (tree `a86cbf58481de2006d01f176edc25a854fb53672`, 2026-09-19T16:33Z) |
| Lean toolchain | `leanprover/lean4:v4.31.0` |
| Solidity compiler | solc `0.8.10`, EVM `london`, optimizer on, runs 1 |
| closure repo default branch at freeze | `5b5d94ff8ebc904be628e5a999f1b0532079cb0f` |

Verity pin history and the pinning policy (Verity `main` commits only, never a
PR head) are in `audit/briefs/closure-source-model-builds.md`. The previous
pins were `bfe9fb3497b5552c50cb1eac24315dc5ac96482e` (G2 fix #2432) and
`8db0749759d5af733550429334c7d8ed2803a896` (G3 fix #2425). Verity `main` has
since moved to `58c7354f5604648276763605767d97f8ea9c9841` (#2436, closing
G8/G10/G11/G14); that commit is **not** pinned and no result in this report
depends on it.

**Forbidden constructs.** `grep -rn "sorry\|admit\|native_decide\|axiom"
ParetoCreditVault --include=*.lean` at the head matches only the `#print
axioms` lines and doc comments of `Source/Axioms.lean` and
`Audit/InfrastructureTrust.lean`. No Spark receipt in `audit/receipts/`
contains `sorryAx`, `native_decide` or `Lean.ofReduceBool`. The Verity pin
carries the Int256 sign-bit lemmas without `native_decide` (`43d0e9b9`).

---

## 3. How to read "machine-checked" in this report

The registry has been using "THEOREM" for declarations of very different
strength. This report classifies every machine-checked declaration into five
tiers. The tier is stated for each result in §4; the residual lists are derived
from the gap between the tier achieved and the tier the owner statement asks
for.

| tier | what it means | how it is discharged |
|---|---|---|
| **T1** | Quantified statement about the **generated model**: holds for every state (and every input) satisfying stated hypotheses | symbolic proof over `ContractState` |
| **T2** | Quantified statement on the **independent domain** (`Nat`, source units), mentioning no implementation body | symbolic proof over `Nat` |
| **T3** | **Kernel witness on a generated body**: a generated function is actually evaluated at one concrete state and the result checked | `decide` on a `Bool` check that runs the generated body |
| **T4** | **Structural fact about the generated model**: slot numbers, generated constants | `decide` on generated lenses/constants |
| **T5** | **Numeric witness on the independent domain**: a concrete arithmetic instance | `decide` / `rfl` on closed `Nat`/`Option` terms |

T1 and T2 are general results. T3 and T4 are genuine statements about the
generated code but at a single point. T5 is an arithmetic sanity check that
mentions no implementation at all.

**Tier profile per guarantee** (counts from `Source/Axioms.lean`, blob
`7c451d702f7b`, and the modules it imports):

| guarantee | T1 | T2 | T3 | T4 | T5 |
|---|---|---|---|---|---|
| PRICE-1 | — | 4 | 7 | — | — |
| APR-1 | 7 | — | 3 | — | — |
| INTEREST-1 | 6 | — | 2 | — | 6 |
| APR0-1 | — | — | **0** | 2 | 11 |
| LOSS-1 | — | — | 3 | 2 | 13 |
| RECOVERY-1 | — | — | 5 | 2 | 15 |
| CLAIM-1 | — | — | 3 | 2 | 21 |

APR-1 and INTEREST-1 are the only guarantees carrying T1 results. APR0-1 is the
only guarantee with **no** T3 result: no generated APR0 body is evaluated
anywhere, because the attempt to do so (Spark build 20) failed on the keccak
`structSlot` reduction (G2) and was not retried. PRICE-1's T2 results are the
only quantified lemmas on the independent domain in the whole tree — every
other `Spec/*Arithmetic.lean` module consists of T5 numeric witnesses, as those
modules' own docstrings state ("Kernel `decide` / `rfl` on Nat equalities
only").

**A naming caution.** Several declarations in `Source/Apr0.lean`,
`Source/Loss1.lean`, `Source/Recovery1.lean` and `Source/Claim1.lean` carry a
`_generated` suffix but have an independent-domain witness as their proof term
and mention no generated body. They are T5, not T3. Examples, read at the pin:

- `Claim1.conservation_generated : RecoveryReserveConservation 150 50 100 200`
  — proof term `ClaimArithmetic.conservation_w1`
  (`Source/Claim1.lean:75-77`, blob `f00479f396dc`);
- `Recovery1.one_time_finalization_generated` — proof term
  `RecoveryArithmetic.one_time_finalization_w1` (`Source/Recovery1.lean:73-75`,
  blob `cb62de6d91bb`);
- `Loss1.explicit_loss_generated` — proof term `explicit_loss_w1`
  (`Source/Loss1.lean:62-64`, blob `737ca5d47142`);
- `Apr0.apr0_positive_realized : 0 < (50 : Nat)` — a bare `Nat` fact
  (`Source/Apr0.lean:64`, blob `968d915dbd5e`).

This report counts them as T5 throughout. The APR0-1 brief has been corrected
to say so (§10, fix 8); the equivalent annotations for LOSS-1, RECOVERY-1 and
CLAIM-1 are listed as documentation residuals in §7.

---

## 4. Per-guarantee findings

Each subsection gives: status; the machine-checked results with tier and axiom
line; counterexamples; the Spark receipts; and the next-slice residuals. Axiom
lines are read from the `log_tail` of the build-29 receipt
(`dgx-source-lib-build-74d9bf9-freshcheckout.json`, blob `d6d1034154d8`),
which covers the Lean tree of this pin (§2).

---

### 4.1 PRICE-1 — Price preservation and permitted reductions

**Status: OPEN. The exception restriction as stated does not hold of the pinned
source.** Brief: `audit/briefs/guarantee-price-1.md` (blob `f9fafc5fa940`).
Registry: `audit/guarantees.yaml` (blob `afebdb5bc807`).

**Clause mapping.** Saved prices `priceAA`/`priceBB` (IdleCDOStorage slots
220/221) are written only by `IdleCDOCreditVault._updateAccounting`
(L222-249). Tranche NAVs (slots 222/223) are written by `_updateAccounting`,
`_mintShares` (L355-363), `_withdrawOps` (L369-382) and
`IdleCDOEpochVariant.finalizeDefault` (L209-210). Every ordinary entry point
(`_deposit`, `depositDuringEpoch`, `requestWithdraw`, `startEpoch`, the
`_stopEpoch` success path) calls `_updateAccounting`; the registered-loss stop
(L496-500) and `finalizeDefault` call `_forceUpdateAccounting`. The full
entry-point table is in the brief.

#### COUNTEREXAMPLE CE-1 (primary; retained per the owner statement)

Inside `_updateAccounting` the order is: `_accrueManagementFee()` (L552-555,
`unclaimedFees += _managedContractValue() * managementFee * (block.timestamp -
latestHarvestBlock) / 3153600000000`), **then** `nav = getContractValue()`
(L125-128, which subtracts `unclaimedFees`), then the two `_virtualPriceAux`
calls. The management fee accrued since the last harvest is therefore deducted
from `nav` *before* the gain `nav - lastNAV` is computed. On an AA-only vault
(`lastNAVBB = 0`, so `_lastNAV == _lastTrancheNAV` for AA, L321-322) the whole
signed gain goes to AA, and a negative gain lowers `priceAA`.

`Source/Price1.lean` (blob `5cf5d355b33a`) builds a concrete AA-only pre-state
`preState` (`trancheAPRSplitRatio = FULL_ALLOC`, `lastNAVBB = 0`,
`managementFee = 2000` = 2%/year, the maximum `setFeeParams` allows,
`skipDefaultCheck = 0`, `latestHarvestBlock = 0`, `block.timestamp = 365 days`,
`lastNAVAA` equal to the model's own `getContractValue` reading, `priceAA`
equal to the floor NAV per share of that checkpoint) and runs the generated
`_updateAccounting` on it:

| declaration | tier | statement | axioms (build 29) |
|---|---|---|---|
| `Price1.ce1_step_succeeds_without_shutdown` | T3 | the step returns `success false` — no `Default()` revert, `shutdown = false` | `propext, Classical.choice, Quot.sound` |
| `Price1.management_fee_reduces_priceAA` | T3 | the post-state `priceAA` is strictly below the pre-state `priceAA` | `propext, Classical.choice, Quot.sound` |
| `Price1.ce1_exists_reduction` | T3 | the same fact as an existential over the post-state | `propext, Classical.choice, Quot.sound` |
| **`Price1.price1_exception_restriction_refuted`** | T3 | **`¬ Spec.PricePreservation step initializedNonemptyAA priceAAOf noLossInStep noDefaultInStep`** — the two permitted-reduction relations are `False`, because a bare `_updateAccounting` step neither burns strategy tokens nor runs `finalizeDefault` | `propext, Classical.choice, Quot.sound` |

**Consequence.** Any `requestWithdraw`, `depositDuringEpoch`, `_deposit` or
`updateAccounting()` on a vault with a nonzero `managementFee`, after time has
elapsed since `latestHarvestBlock`, lowers `priceAA`. That is a fee, not a
manager-registered loss and not a hard-default finalization. The exception
restriction "except manager-registered loss or hard-default finalization" is
therefore **false of the pinned source**. The pinned Solidity has the same
order of operations (L222-236, L552-555, L125-128), so the counterexample
transfers to the source by inspection.

Per the owner statement ("if other reductions exist reproduce them and retain
primary counterexample; weaker lemmas do not establish original exception
restriction"), CE-1 is retained as the primary result. The refined restriction
— reductions only by registered loss, default finalization, **or
management-fee accrual** — is a candidate theorem, not yet proved.

#### Non-loss lemmas (T2, `Spec/PriceArithmetic.lean`, blob `f4c42dd55c7c`)

These are the only quantified independent-domain lemmas in the tree. They
import only `Spec/Units` and mention no implementation body.

| declaration | statement | axioms |
|---|---|---|
| `virtualPrice_ge_saved_of_nonneg_gain` | `∀ saved lastTrancheNAV gain supply`, from `0 < supply` and the coherent checkpoint `saved * supply ≤ lastTrancheNAV * 1e18`, `saved ≤ (lastTrancheNAV + gain) * 1e18 / supply` | `propext` |
| `virtualPrice_lt_saved_of_loss` | `∀ …`, if `saved` is the floor NAV per share and `supply ≤ loss * 1e18` with `loss ≤ lastTrancheNAV`, then `(lastTrancheNAV − loss) * 1e18 / supply < saved` — the reduction mechanism of CE-1 | `propext, Quot.sound` |
| `savedPriceCoherent_mint` | `∀ …`, minting `amount * 1e18 / saved` shares against `amount` underlyings preserves the checkpoint relation | `propext` |
| `savedPriceCoherent_burn` | `∀ …`, burning `shares` against `shares * saved / 1e18` underlyings preserves the checkpoint relation | `propext, Quot.sound` |

The checkpoint relation is `saved * supply ≤ NAV * 1e18`, the "coherent
checkpoint relationship" the owner statement asks for. Exact price-times-supply
equality is assumed nowhere.

#### Non-loss witnesses on the generated model (T3)

`positive_gain_keeps_or_raises_priceAA`, `zero_delta_keeps_saved_price` (L309
keeps the saved price under ordinary zero-delta accounting) and
`no_management_fee_keeps_priceAA` (the CE-1 step with `managementFee = 0`
leaves `priceAA` unchanged) — each `propext, Classical.choice, Quot.sound`.
These are evaluations at `preState`, not general theorems.

#### Spark receipts

| build | commit | job | exit | receipt |
|---|---|---|---|---|
| 10 | `cfa573e` | `2761f67d` | 1 — parse error `Source/Price1.lean:136` (a `cases` alternative named `revert`, a tactic keyword); every other module green | `dgx-source-lib-build-cfa573e-failed.json` (blob `92fe7ca76629`) |
| 11 | `b9344ff` | `9ce49f65` | 0 — 34 min, 1259 Lake jobs, 17/17 `#check_contract`, 28 axiom lines clean | `dgx-source-lib-build-b9344ff.json` (blob `471845728bb3`) |

#### Residuals for the next slice

- Symbolic (T1) non-loss theorem on the generated `_virtualPriceAux` under a
  named no-fee-accrual assumption.
- The refined exception restriction including management-fee accrual, stated
  and proved.
- BB path (secondary domain).
- Forced accounting after a loss (`_forceUpdateAccounting` with
  `skipDefaultCheck = 1`).
- The wiped-tranche `priceAA = 0` branch (L244).
- No Solidity differential replay exists for CE-1; `tests/solidity/` covers
  CE-APR-1 and CLAIM-1 only.

---

### 4.2 APR-1 — Current-epoch APR stability

**Status: OPEN. Refuted as stated; a theorem holds under the named assumption
A7.** Delivered exactly as the client planned (answer 7 of 2026-09-18,
`audit/assumptions.yaml` blob `74af6e3b5f02`): counterexample on the pinned
source plus a theorem under A7. Brief: `audit/briefs/guarantee-apr-1.md` (blob
`543320ef5bc6`).

**Clause mapping.** The APR used for calculations is the strategy's `lastApr`
(slot 206), read by `getApr` (L179-181, Gate-1 lemma 1), by the CDO's
`_getStrategyApr` (L610-612) through the bound view hop (Gate-1 lemma 2), and
by every `_calcInterest` site of the epoch variant: `startEpoch` L260-263,
`depositDuringEpoch` L691-697, `_calcInterestWithdrawRequest` L865/L875. The
only writers of slot 206 are `setApr` (L225-235) and, through it, `setAprs`
(L206-210) and `setAprsWithBuffer` (L217-220).

**Replay of the prior finding on the pinned source: confirmed.** `setApr`
L225-235 checks `msg.sender ∈ {idleCDO, manager}` and the cap, and **never
reads `isEpochRunning`**. Neither do `setAprs` or `setAprsWithBuffer`. The
strategy *can* read the CDO's running flag (`_cdoIsEpochRunning`, an
`IIdleCDOEpochVariant` view), but no setter does.

#### COUNTEREXAMPLE CE-APR-1 (primary)

`Source/Apr1.lean` (blob `f13182bb9815`). Observations: `epochRunning s` is the
CDO's `isEpochRunning` word (slot 286), read from the strategy's world through
the CDO's namespaced `contractSlot` channel at the `idleCDO` address;
`aprUsed s` is the strategy's `lastApr` word.

| declaration | tier | statement | axioms |
|---|---|---|---|
| `manager_setApr_writes_lastApr` | T1 | `∀ s apr`, with the CDO set, the manager as caller and the cap disabled, `(setApr apr).run s = success () (s.writeSlot 206 apr)` | `propext, Quot.sound` |
| `manager_can_move_apr_while_epoch_runs` | T1 | `∀ s apr`, under the same hypotheses **and `epochRunning s`**, `∃ s', stepSetApr s s' ∧ epochRunning s ∧ aprUsed s' ≠ aprUsed s` | `propext, Quot.sound` |
| `ce_epoch_running` | T3 | concrete `ceState` (CDO at 7 with `isEpochRunning = 1`, manager 9 calling, `lastApr = 1000`, `maxApr = 0`) has the epoch running | `propext` |
| `ce_manager_setApr_moves_apr` | T3 | on `ceState`, `setApr 5000` succeeds and moves the APR 1000 → 5000 | `propext` |
| `ce_exists_move` | T3 | the same as an existential | `propext` |
| **`apr1_stability_refuted`** | T1 | **`¬ Spec.CurrentEpochAprStability stepSetApr epochRunning aprUsed`** | `propext` |

**Consequence on a running epoch.** A manager `setApr`/`setAprs` after
`startEpoch` changes the interest computed by `depositDuringEpoch` (L691-697)
and `_calcInterestWithdrawRequest` (L865/L875) for the rest of the epoch, while
`expectedEpochInterest` (slot 289) keeps its start-of-epoch value. The two are
then computed with different APRs. This is not a cached-value subtlety: it is
the live reader diverging from the cached one.

#### THEOREM under A7 (T1)

`apr_used_stable_under_A7 : Spec.CurrentEpochAprStability A7Step epochRunning
aprUsed` — axioms `propext, Quot.sound`. `A7Step` is an inductive relation
enumerating the strategy transitions on the APR surface that A7 leaves possible
while an epoch runs:

| constructor | transition | frame fact |
|---|---|---|
| `setAprByOther` | `setApr` by a caller that is neither the CDO nor the manager | Gate-1 lemma 4 |
| `setAprsByOther` | `setAprs` by such a caller | Gate-1 lemma 7 |
| `getAprView` | the live reader | Gate-1 lemma 1 |
| `setMaxAprByOwner` | `setMaxApr` by the owner | `owner_setMaxApr_run` (writes slot 221 only), `propext` |
| `setManagerByOwner` | `setManager` by the owner | `owner_setManager_run` (writes the `manager` address slot only), `propext` |
| `setCanTransferByManager` | `setCanTransfer(false)` by the manager | `manager_setCanTransfer_run` (writes slot 214 only), `propext` |

The `setMaxApr` clause of A7 is shown **unnecessary** for the reader-side
statement: the cap write cannot move `lastApr`. The no-in-epoch-update
assumption is visible both as A7 in `audit/assumptions.yaml` and as the
definition of `A7Step`; it is not hidden in a side condition.

#### Spark receipts

| build | commit | job | exit | receipt |
|---|---|---|---|---|
| 12 | `b1f469a` | `223fbba9` | 1 — `Source/Apr1.lean:221-244`, one `cases` binder too many in `apr_used_stable_under_A7`; the CE section and the three frame lemmas elaborated | `dgx-source-lib-build-b1f469a-failed.json` (blob `9d4a28eb05db`) |
| 13 | `2de8d5f` | `a036ac5a` | 1 — `Source/Apr1.lean:191`/`:199`, a binder named `slot`, a token of the contract DSL | `dgx-source-lib-build-2de8d5f-failed.json` (blob `1131a55e32d3`) |
| 14 | `0555927` | `91f4ab9f` | 0 — 34 min, 1260 Lake jobs, 17/17 `#check_contract`, 38 axiom lines, clean tree | `dgx-source-lib-build-0555927.json` (blob `ecd9d15ce25e`) |

#### Residuals for the next slice

- `setAprsWithBuffer` by an unauthorized caller is not in `A7Step` — no Gate-1
  rollback lemma covers it yet.
- The CDO-initiated strategy calls of a running epoch (`requestWithdraw`,
  `requestInstantWithdraw`, `claimWithdrawRequest`,
  `claimInstantWithdrawRequest`, `mintStrategyTokens`, `deposit`) are not in
  `A7Step`; their frame lemmas need the hop and mapping-write machinery.
- A write-set theorem on the generated compilation model
  (`IdleCreditVault.spec`) would subsume the enumeration; not attempted.
- The client intends to add a running-epoch guard in a future upgrade. This
  report does not assess any such guard: it does not exist at the pin.

---

### 4.3 INTEREST-1 — Correct epoch interest/settlement

**Status: OPEN, start fragment. No counterexample found on the arithmetic
core.** Brief: `audit/briefs/guarantee-interest-1.md` (blob `288d020b446c`).

**Clause mapping.** APR scaling is `_calcInterestWithApr` L807-809
(`_amount * (_apr / 100) * epochDuration / (365 days * ONE_TRANCHE_TOKEN)`);
the APR input comes from `_calcInterest` L800-802 through `_getStrategyApr`;
the start formula is `startEpoch` L260-263
(`expectedEpochInterest = pendingWithdrawFees + max(calcInterest(NAV) +
interestForOverUnderPerformance, 0)`, then the adjustment is cleared).
Producers of the signed adjustment are `requestWithdraw` L773-784 and
`writeOffDeposit` L946-962; consumers of `expectedEpochInterest` are
`_stopEpoch` L362-388, `depositDuringEpoch` L699-728 and `finalizeDefault`
L215.

**Replay of the owner's "prior start formula" on the pin: confirmed.** L260-263
is exactly `pendingWithdrawFees + max(calcInterest(NAV) + signedAdjustment, 0)`
followed by the clear, and the generated body follows the same statement order.

#### Results (`Source/Interest1.lean`, blob `3eaf6e07f3a1`)

| declaration | tier | statement | axioms |
|---|---|---|---|
| `divPanic_run_of_ne`, `mulPanic_run_of_le`, `div_val` | T1 | success paths of the generated checked division/multiplication | `propext` each |
| **`calcInterestWithApr_faithful`** | T1 | `∀ s amount apr`, under two explicit no-overflow hypotheses on the intermediate products, `_calcInterestWithApr amount apr s = success (ofNat (Spec.Units.calcInterestWithApr amount.val apr.val (epochDuration s))) s` — the generated body computes exactly the independent formula, truncating `apr / 100` first and dividing last | `propext` |
| `child_getStrategyApr` | T1 | Gate-1 lemma 2 restated on the epoch variant's own re-elaborated `_getStrategyApr` | `propext` |
| **`calcInterest_faithful`** | T1 | `∀ s amount`, with a distinct strategy address and the same overflow hypotheses, `_calcInterest` applies that formula to the strategy's namespaced slot-206 `lastApr` through the view hop | `propext` |
| `calc_witness`, `calc_witness_truncation` | T3 | `2e12 * 10% * 30 days = 16438356164`, unchanged under `apr + 99`. Dividing before the duration multiplication would give `16435872000`, so the witness genuinely distinguishes the division order | `propext` each |
| `expected_w1/2/3`, `start_formula_positive_adjustment`, `start_formula_clamped_negative`, `start_formula_small_negative` | T5 | `Spec.CorrectEpochInterest` at the W1-W3 numbers (NAV `2e12`, APR `10e18`, 30-day epoch, fees 777): positive adjustment, clamp with pending fees still due, small negative adjustment | axiom-free (6 declarations) |

**The division-order clause is genuinely discharged**, for all states and all
in-range inputs — this is the strongest result in the engagement. The start
formula is discharged only at three numeric points.

#### Spark receipts

| build | commit | job | exit | receipt |
|---|---|---|---|---|
| 15 | `1c91d1c` | `6c91944e` | **none** — the durable job was SIGTERM'd at its deadline after >34 min and ~21 GiB RSS inside `by decide` of the full generated `startEpoch`; no olean, no `exit` file, **no receipt exists** | — |
| 16 | `5bbc01f` | `2bbe59e2` | 1 — `Interest1.lean:285/294/302`, `Decidable` synthesis on `CorrectEpochInterest` | `dgx-source-lib-build-5bbc01f-failed.json` (blob `30a54327874d`) |
| 17 | `d5ae666` | `7164a369` | 0 — 5 s replay, 1254 Lake jobs, 17/17 `#check_contract`, clean tree | `dgx-source-lib-build-d5ae666.json` (blob `d19ff92776f6`) |

Build 15 is recorded here because it is a *negative* result that bounds the
method: kernel evaluation of the full generated `startEpoch` (source L233-304,
including strategy hops, ERC-20 hops and the borrower `try`/`catch`) does not
terminate within the compute budget. It is recorded as an open obligation, not
as a theorem, and it has no receipt to cite.

#### Residuals for the next slice

- Kernel or symbolic evaluation of the full generated `startEpoch` — the
  producers/consumers clause, not isolated arithmetic. Needs a different proof
  strategy than `decide` (see build 15).
- Stop-side reconciliation: `_stopEpoch` override, close-pool sentinel,
  cash-funded vs minted fee split, `netInterest`, `lastEpochInterest`. Needs the
  `linked_externals` two-value strategy call `prepareStopEpochWithApr0` (G14).
- `depositDuringEpoch` / `writeOffDeposit` mid-epoch adjustments of
  `expectedEpochInterest`.
- `requestWithdraw`'s production of the signed adjustment and pending fees.
- The "recalled principal ≠ interest" clause.
- The start formula beyond three numeric points.

---

### 4.4 APR0-1 — APR-zero principal/interest once

**Status: OPEN, start fragment. No counterexample. The weakest evidence base of
the seven.** Brief: `audit/briefs/guarantee-apr0-1.md` (blob `076a1ee98252`,
corrected at this pin — see §10 fixes 7 and 8).

**Clause mapping.** `apr0Users` struct mapping (slot 219, words 0-3),
`apr0TotalPrincipal` (218), `apr0RateByEpoch` (220), `unscaledApr` (217).
`_requestWithdrawApr0` L567-577 settles first, then adds principal, and stamps
`principalEpoch = epochNumber` only when open principal was 0.
`prepareStopEpochWithApr0` L490-541 closes the bucket and stores
`net * 1e18 / P`, and **always** zeroes `apr0TotalPrincipal`. `_settleApr0`
L545-565 is a no-op when `principal == 0` or `principalEpoch >= epochNumber`;
otherwise it moves principal to `settledPrincipal` and credits interest from
the request-epoch rate. The funded claim L319-350 pays principal+interest but
burns principal only (L343/L405) — interest is never minted as receipts.

**Replay of the owner clauses on the pin: confirmed by reading.** `_settleApr0`
moves the same amount, does not duplicate it, and a second call is a no-op
because `principal == 0`; the epoch bucket is closed so a later stop cannot
store a second rate against the same principal.

#### Results

Independent domain, `Spec/Apr0Arithmetic.lean` (blob `d5b6357233de`) — **all
T5, all axiom-free**. The module defines `storedRate I P = I * 1e18 / P` and
`perUserInterest p R = p * R / 1e18`, then discharges:

| declaration | statement as elaborated |
|---|---|
| `storedRate_w1` | `storedRate 100 1000 = 100000000000000000` |
| `storedRate_zero_principal` | `Apr0StoredRate 100 0 = none` |
| `perUserInterest_w1` | `perUserInterest 100 100000000000000000 = 10` |
| `apr0_once_of_rate` | `Apr0PrincipalInterestOnce 1000 1000 50 50` |
| `claim_basis_ne_burn` | `1050 ≠ 1000` |
| `positive_realized_interest` | `storedRate 100 1000 = 100000000000000000` (proof term: `storedRate_w1`) |
| `residue_three_users` | `33 + 33 + 33 = 99` |
| `rounded_sum_two_users` | `39 + 60 = 99` |

Generated model, `Source/Apr0.lean` (blob `968d915dbd5e`):

| declaration | tier | statement | axioms |
|---|---|---|---|
| `slots_of_apr0_surface` | T4 | generated lenses at slots 216/218/217/211/219/220 | axiom-free |
| `recovery_full_is_1e18` | T4 | `IdleCreditVault.RECOVERY_FULL = 1e18` | `propext` |
| `apr0_once_generated` | T5 | proof term `apr0_once_of_rate`; mentions no generated body | axiom-free |
| `apr0_positive_realized` | T5 | `0 < (50 : Nat)` | axiom-free |
| `claim_basis_distinct_from_burn` | T5 | proof term `Apr0Arithmetic.claim_basis_ne_burn` | axiom-free |

**What this does and does not establish.** The slot layout of the APR0 surface
on the generated model is established (T4). The arithmetic shape of the stored
rate and per-user interest is checked at one point each. The rounding-residue
clause of the owner statement ("rounded individual interest sums ≤ bucket
allocation; identify residue") is witnessed by `residue_three_users` and
`rounded_sum_two_users`, which are bare `Nat` identities that do not mention
`storedRate` or `perUserInterest` at all. **No generated APR0 body is evaluated
anywhere in the tree.**

#### Spark receipts

| build | commit | job | exit | receipt |
|---|---|---|---|---|
| 18 | `b28dbb9` | `d364293f` | 1 — `Apr0Arithmetic` failed, `log_tail` truncated | `dgx-source-lib-build-b28dbb9-failed.json` (blob `ea9cdf422d79`) |
| 19 | `8a54937` | `03a7c951` | 1 — still `Apr0Arithmetic`, `log_tail` truncated | `dgx-source-lib-build-8a54937-failed.json` (blob `c748019a7370`) |
| 20 | `7477e29` | `c5c66fac` | 1 — `Apr0.lean:99/119/132`, `decide` stuck on the keccak `structSlot` / `solidityMappingSlot` `@[implemented_by]` (G2) | `dgx-source-lib-build-7477e29-failed.json` (blob `644a50e37233`) |
| 21 | `2f95c0b` | `6d054d6c` | 0 — 2045 s, 1263 Lake jobs, 17/17 `#check_contract`, clean tree | `dgx-source-lib-build-2f95c0b.json` (blob `9ea56656455c`) |

Build 20 is the reason APR0-1 has no T3 result: the kernel cannot reduce the
keccak slot computation for `apr0Users`. Build 21 reached green by *dropping*
that goal, not by solving it.

#### Residuals for the next slice

- Kernel or `simp` evaluation of the generated `_settleApr0` and
  `_withdrawClaimAmountsForEpoch` — blocked on G2 keccak `structSlot`
  reduction; needs a rewriting approach rather than `decide`.
- Generated `prepareStopEpochWithApr0` (reads the CDO through unbound
  interfaces, G23) and the funded-claim ERC-20 hop.
- Multi-user ghost sum tied to `apr0Users`; would depend on Verity's
  `solidityMappingSlot_injective` axiom if distinct-key separation is used, and
  must then report it.
- Later-epoch `_requestWithdrawApr0` after a still-open previous epoch:
  `principalEpoch` is **not** restamped while open principal ≠ 0 (L571-573).
  This is unexamined and is the most likely place for an APR0-1 counterexample.
- Loss-adjusted / defaulted / post-default APR0 claim buckets.
- Interaction with A7: a manager `setAprs` mid-epoch can make `unscaledApr ≠ 0`
  and cause `prepareStopEpochWithApr0` to revert while the bucket is open. This
  couples CE-APR-1 to APR0-1 and is unexamined.
- The quantified rounding-residue statement over an arbitrary finite
  participant set.

---

### 4.5 LOSS-1 — Explicit-loss allocation

**Status: OPEN, start fragment. No counterexample.** Brief:
`audit/briefs/guarantee-loss-1.md` (blob `4f468b9c1f4c`).

**Clause mapping.** `previewLossAdjustedWithdrawFunds` L440-460:
`L == 0` returns `(Q, 0)`; `Q == 0` reverts if `L > A` else returns `(0, L)`;
otherwise it requires `defaultRecoveryInitialized`, reverts if `L ≥ A + Q`, and
computes `pendingLoss = floor(L*Q/(A+Q))`, `pendingToFund = Q − pendingLoss`,
`activeLoss = L − pendingLoss`. The active basis `A` is `_lossActiveBasis`
L468-484 — the **actual computed** basis, not a free helper input. `_stopEpoch`
L393 wires the split, L410 calls `collectWithdrawFunds`, L496-500 burns
strategy tokens then `_forceUpdateAccounting`. `collectWithdrawFunds` L411-430
stores the recovery price `funded * 1e18 / Q` and reverts if it rounds to 0.
`_virtualPriceAux` L330-332 is the BB-first waterfall.

#### Results

Independent domain, `Spec/LossArithmetic.lean` (blob `6a32468fa731`) — **all
T5, all axiom-free**: `pending_split_w1` (`floor(100*300/1000) = 30`),
`remainder_w1` (30 + 70 = 100), `explicit_loss_w1`
(`ExplicitLossAllocation 100 300 700 30 70`), `pending_zero_all_active`,
`residue_floor`, `bb_first_absorbed`, `bb_first_overflow`, `bb_aa_sum`,
`recovery_price_w1` (`270*1e18/300 = 9e17`), `recovery_price_zero` (the
rejected zero-price word), `aa_only_absorbs_all`.

Generated model, `Source/Loss1.lean` (blob `737ca5d47142`):

| declaration | tier | statement | axioms |
|---|---|---|---|
| `slots_of_loss_surface` | T4 | pending 211, recovery-price map 230, initialized 231, epoch 216, idleCDO 205, lastNAVAA/BB 222/223 | axiom-free |
| `recovery_full_is_1e18` | T4 | generated constant | `propext` |
| `explicit_loss_generated`, `pending_zero_all_active_generated` | T5 | proof terms are the `LossArithmetic` witnesses | axiom-free |
| **`preview_zero_loss_keeps_pending`** | T3 | the generated `previewLossAdjustedWithdrawFunds 0` at a state with `pendingWithdraws = 300` returns `(300, 0)` — the zero-loss case really does not haircut | `propext, Classical.choice, Quot.sound` |
| **`bb_first_waterfall`** | T3 | the generated `_virtualPriceAux`: BB gain −40, AA gain −30 on a 70 loss with `lastNAVBB = 40` | `propext, Classical.choice, Quot.sound` |
| **`aa_only_absorbs_generated`** | T3 | AA-only vault: AA gain −70 | `propext, Classical.choice, Quot.sound` |

The BB-first waterfall clause is checked on the *generated body* at two points,
which is stronger than the corresponding APR0-1 evidence.

#### Spark receipt

| build | commit | job | exit | receipt |
|---|---|---|---|---|
| 22 | `ce987dd` | `2655037d` | 0 — 2050 s, 1265 Lake jobs, 17/17 `#check_contract`, clean tree | `dgx-source-lib-build-ce987dd.json` (blob `0f42984c62c3`) |

#### Residuals for the next slice

- Kernel or `simp` evaluation of the generated `_lossActiveBasis` — it reads the
  CDO through the unbound `IIdleCDOEpochVariant` (G23 oracle stub), so the
  "actual computed basis, not a free helper input" clause is **not** discharged
  on the generated model. This is the central open clause of LOSS-1.
- The full generated `_stopEpoch` loss path (`tryExternalCall` G14,
  `burnStrategyTokens`, `_forceUpdateAccounting`); `collectWithdrawFunds` needs
  the `reentrancy_trusted` call context and an ERC-20 hop.
- Minted-interest vs cash-mode active-basis difference.
- Multi-user pending-bucket ghost sum tied to `withdrawsRequestsByEpoch` (G2).
- `pendingInstantWithdraws` vs normal pending.
- Interaction with APR0 open principal inside the pending basis.
- Post-default / CLAIM-1 haircut-once of loss-adjusted receipts.
- The split formula beyond the numeric witnesses (`floor(L*Q/(A+Q))` for
  arbitrary `L`, `Q`, `A`).

---

### 4.6 RECOVERY-1 — One-time backed default finalization

**Status: OPEN, start fragment. No counterexample.** Brief:
`audit/briefs/guarantee-recovery-1.md` (blob `331b4654d4c4`).

**Clause mapping.** `finalizeDefaultRecovery` L661-710: the default gate
(`defaultRecoveryFinalized ≠ 0`) is checked **before any CDO read**, then
`cdo.defaulted()`; `T == 0` reverts; `r = floor(R0 * 1e18 / T)`; one-time
writes to finalized/reserve/price/epoch; active and BB NAV are scaled
`* r / 1e18` with the **same** `r`. `defaultPendingClaimBasis` L644-649 is
`pendingWithdraws + (pendingInstant ≠ 0 ? instantClaims[epoch] : 0)`.
`_defaultPrefundedInstantReserve` L716-723; `_defaultActiveInterestBasis`
L728-736 (fee-net, waived at `fee == 0`); `_defaultBBBasis` L744-755.
`reserveDefaultRecovery` L629-633 locks accrual once finalized.
`_ensureDefaultRecoveryInitialized` L924-935 returns early once initialized.

#### Results

Independent domain, `Spec/RecoveryArithmetic.lean` (blob `b2c695622e61`) —
**all T5, all axiom-free**: `multiplier_defined_w1`
(`RecoveryMultiplier 270 300 = some 9e17`), `multiplier_undefined_zero`
(`T = 0 ⇒ none`), `recovery_multiplier_w1`, `multiplier_zero_recovery`,
`multiplier_subprecision`, `multiplier_par`, `multiplier_above_par`,
`total_basis_w1`, `reserve_amount_w1`, `shared_multiplier_par`,
`shared_multiplier_half`, `one_time_finalization_w1`.

`shared_multiplier_par` and `shared_multiplier_half` are the ones that speak to
the owner's "equal ratio means shared multiplier over defined bases, not
identical original-deposit percentages": they apply one `r` to two bases. At
two numeric points.

Generated model, `Source/Recovery1.lean` (blob `cb62de6d91bb`):

| declaration | tier | statement | axioms |
|---|---|---|---|
| `slots_of_recovery_surface` | T4 | reserve 222, price 223, epoch 224, finalized 225, initialized 231, pending 211, pendingInstant 212, idleCDO 205, epoch# 216 | axiom-free |
| `recovery_full_is_1e18` | T4 | generated constant | `propext` |
| `one_time_finalization_generated`, `recovery_multiplier_generated`, `recovery_multiplier_undefined_generated` | T5 | proof terms are the `RecoveryArithmetic` witnesses | axiom-free |
| **`finalize_twice_reverts`** | T3 | the generated `finalizeDefaultRecovery` reverts once `defaultRecoveryFinalized = 1`, at the guard, **before any CDO view is read** — it cannot finalize twice | `propext, Classical.choice, Quot.sound` |
| **`reserve_accumulates`** | T3 | the generated `reserveDefaultRecovery 50` moves the reserve 100 → 150 while not finalized | `propext` |
| **`reserve_locked_after_finalize`** | T3 | the generated `reserveDefaultRecovery` reverts once finalized — no post-finalization contribution | `propext` |
| **`pending_basis_no_instant`** | T3 | the generated `defaultPendingClaimBasis` returns `pendingWithdraws` when `pendingInstant = 0` | `propext` |
| **`prefunded_reserve_no_instant`** | T3 | the generated `_defaultPrefundedInstantReserve` returns 0 when `pendingInstant = 0` | `propext` |

**The "cannot finalize twice" clause is genuinely discharged on the generated
body** — the guard reverts before any of the blocked CDO reads, so the T3
witness suffices for that clause. The *reserve-accrual lock* is likewise
discharged on the generated body. These two together are what CLAIM-1's
conservation argument rests on (§4.7).

#### Spark receipts

| build | commit | job | exit | receipt |
|---|---|---|---|---|
| 23 | `65f3819` | `e2cf9946` | 1 — `Spec/RecoveryArithmetic`: `one_time_finalization_w1` used `by decide` on the `OneTimeDefaultFinalization` predicate def and `Decidable` synthesis does not unfold it (the INTEREST-1 build-16 class); fixed by constructing the conjunction directly | `dgx-source-lib-build-65f3819-failed.json` (blob `6c13afbe7cbf`) |
| 24 | `d1bd2ef` | `0bd63358` | 0 — 05:57:56Z-06:38:51Z, 1267 Lake jobs, 17/17 `#check_contract` | `dgx-source-lib-build-d1bd2ef.json` (blob `b23ead20fe30`) |

#### Residuals for the next slice

- Kernel or `simp` evaluation of the generated `_defaultActiveInterestBasis`,
  `_defaultBBBasis` and the full `finalizeDefaultRecovery` **success** path —
  blocked on G23 (unbound CDO views) and G14 (`_safeTransferFrom` ERC-20 hop).
  The "counts each eligible contribution/basis once" clause and the "actual
  AA/BB basis and rounding/remainder assignment" clause are therefore **not**
  discharged on the generated model; only their arithmetic shape is, at numeric
  points.
- Cash-mode vs minted-interest active backing; the `trancheAPRSplitRatio` split
  inside `_defaultBBBasis`.
- Instant-claim basis (`instantWithdrawClaimsByEpoch`, keccak mapping slot, G2)
  inside `defaultPendingClaimBasis` and `_defaultPrefundedInstantReserve` — only
  the `pendingInstant = 0` branch is witnessed.
- APR0 open principal inside the pending basis; interaction with the LOSS-1
  loss-adjusted haircut on the same buckets.
- Post-finalization claim conservation — see CLAIM-1.
- `r = floor(R0*1e18/T)` for arbitrary `R0`, `T` on the generated body.

---

### 4.7 CLAIM-1 — Complete single-use claims and reserve protection

**Status: OPEN, start fragment (safety half only). No counterexample.** Brief:
`audit/briefs/guarantee-claim-1.md` (blob `cdfefc213154`). This is the largest
guarantee statement and the one with the most open clauses.

**Clause mapping.** Both dispatchers are `_onlyIdleCDO`: `claimWithdrawRequest`
L301-314 and `claimInstantWithdrawRequest` L380-393. Six claim modes:
post-default L760-767 (paid 1:1), defaulted normal/APR0 L772-784, defaulted
instant L842-856, loss-adjusted L789-801, old funded/current L319-350, and the
single-use clearing `_clearWithdrawClaimForEpoch` L811-837. Claim basis
L862-881. The reserve spend is `_transferDefaultRecovery` L912-917; the reserve
protection is `_transferFundedClaim` L897-907. Every row is mapped to its
generated-model lines in the brief.

**Writer inventory for `defaultRecoveryReserve`** (the protected quantity) —
exactly three `setStorage` sites in the generated
`Strategy/IdleCreditVault.lean`: `reserveDefaultRecovery` (`addPanic` only,
reverts once finalized — RECOVERY-1 `reserve_locked_after_finalize`),
`finalizeDefaultRecovery` (writes `R0` once, cannot run twice — RECOVERY-1
`finalize_twice_reverts`), and `_transferDefaultRecovery` (`subPanic`). After
finalization `_transferDefaultRecovery` is therefore the only writer that can
decrease the reserve. This inventory is what would make a telescoping
conservation argument sound rather than an assumption about claim ordering —
but the telescoping argument itself is prose in the brief, **not** a Lean
theorem (see residuals).

#### Results

Independent domain, `Spec/ClaimArithmetic.lean` (blob `4a752e69f049`) — **all
T5, all axiom-free**, 16 declarations: `conservation_w1`,
`conservation_exhausted`, `conservation_dust`, `old_funded_preserves_reserve`,
`payout_par`, `payout_half`, `payout_w1`, `payout_zero_price`,
`payout_zero_basis`, `remaining_after_w1`, `two_user_sequence`,
`post_default_no_second_haircut`, `single_use_w1`, `single_use_empty`,
`single_use_zero_payout_clears`, `conservation_generated_shape`.

Note the shape of these: `conservation_w1` is
`RecoveryReserveConservation 150 50 100 200`; `two_user_sequence` is
`remainingAfter 150 90 = 60 ∧ remainingAfter 60 60 = 0 ∧ 90 + 60 = 150`;
`single_use_w1` is `paymentsAtMostOnce [1,0,1] = true`. These are numeric
instances of the conservation and single-use predicates, not the quantified
statements.

Generated model, `Source/Claim1.lean` (blob `f00479f396dc`):

| declaration | tier | statement | axioms |
|---|---|---|---|
| `slots_of_claim_surface` | T4 | generated slot layout of the claim surface | axiom-free |
| `recovery_full_is_1e18` | T4 | generated constant | `propext` |
| `conservation_generated`, `conservation_exhausted_generated`, `single_use_generated`, `old_funded_preserves_reserve_generated`, `post_default_no_second_haircut_generated` | T5 | proof terms are the `ClaimArithmetic` witnesses; they mention no generated body | axiom-free |
| **`transfer_zero_is_noop`** | T3 | the generated `_transferDefaultRecovery stub 1 0` at a state with reserve 150 leaves the reserve at 150 — a zero recovery transfer returns before any reserve write or ERC-20 hop (source L913) | `propext, Classical.choice, Quot.sound` |
| **`funded_zero_is_noop`** | T3 | the generated `_transferFundedClaim stub 1 0` leaves the reserve at 150 — zero-payout clearing cannot spend the recovery reserve (source L898) | `propext, Classical.choice, Quot.sound` |
| **`recovery_overdraw_reverts`** | T3 | the generated `_transferDefaultRecovery stub 1 200` against a reserve of 150 **reverts** — the `subPanic` at source L915 fires before `_safeTransfer`, so a claim cannot spend more than the remaining reserve | `propext, Classical.choice, Quot.sound` |

`recovery_overdraw_reverts` is the strongest CLAIM-1 result: it is checked on
the actual generated transfer body with the real `ExecutableCallContext.stub`,
and it is the mechanism that bounds cumulative payouts by the initial reserve.

#### Spark receipts

| build | commit | job | exit | receipt |
|---|---|---|---|---|
| 25 | `a865c3a` | `bbee13da` | 1 — `Spec/ClaimArithmetic`: the `SingleUseClaims` lemmas did `cases`/`simp` on `∈`, but `List.Mem` is a recursive def, not an inductive | `dgx-source-lib-build-a865c3a-failed.json` (blob `f74348156b94`) |
| 26 | `fa45311` | `85f27ce7` | 1 — still `Spec/ClaimArithmetic` | `dgx-source-lib-build-fa45311-failed.json` (blob `e421efc24665`) |
| 27 | `893bc87` | `b5f68eb3` | 1 — `ClaimArithmetic` green; failure moved to `Source/Claim1`: the `reentrancy_trusted` generated transfers take an `ExecutableCallContext` first argument, so `_transferDefaultRecovery 1` mismatched `Address`/`ExecutableCallContext` | `dgx-source-lib-build-893bc87-failed.json` (blob `7a916b83fdb8`) |
| 28 | `ed1f30f` | `3655cd41` | 0 — 2082 s, 1269 Lake jobs, 17/17 `#check_contract`, clean tree | `dgx-source-lib-build-ed1f30f.json` (blob `54e092396549`) |
| 29 | `74d9bf9` | `664d96dd` | 0 — Gate-4 fresh checkout, 2052 s, 1269 Lake jobs, `dirty=0`; reproduces every axiom line and job count of build 28 | `dgx-source-lib-build-74d9bf9-freshcheckout.json` (blob `d6d1034154d8`) |

#### Residuals for the next slice

The owner statement for CLAIM-1 asks for substantially more than the start
fragment delivers. Explicitly open:

- **The quantified conservation statement.** `remainingReserve +
  cumulativeRecoveryPayouts = initialRecoveryReserve` over an *arbitrary finite*
  eligible recovery sequence, with ghost sums **tied to the real mappings**
  (`withdrawsRequests`, `postDefaultRequests`,
  `instantWithdrawsRequestsByEpoch`). Established per-step on the generated
  model and at numeric points on the independent domain; **not** stated as one
  quantified Lean theorem. The telescoping argument exists only as prose.
- **`strategyUnderlyingBalance ≥ remainingReserve` as a preserved episode
  invariant.** Needs the `_erc20BalanceOf` hop (G14). Not attempted.
- **The liveness half.** "Every eligible included entitlement has a successful
  claim path under independent token/execution conditions" is **not addressed at
  all**. Only the safety half is.
- Kernel evaluation of the full generated claim bodies and both dispatchers —
  blocked on G2 (keccak `structSlot`, nested maps) and G14 (ERC-20 hop for
  `_safeTransfer` and the `_erc20BalanceOf` read).
- Mixed old/current claims in one call; the `defaultInstantWithdrawsFinalized`
  gate.
- Differential replay of the remaining claim modes (loss-adjusted, instant,
  mixed dispatch) — the Forge suite covers six invariants, not all modes.
- The "no silent one-address/mode/epoch restriction" clause: the current
  witnesses are single-address, single-mode and single-epoch. Under the owner
  statement that must be resolved by a model, a counterexample, or a **disclosed
  restriction**. It is disclosed here.

---

## 5. Build ledger

Twenty-nine numbered Spark builds plus one predecessor, all on the fleet node
`dgx-spark` via `remote-lean-build`, one job at a time, each with a persisted
PID/log/exit in the launching mission workspace and a receipt in
`audit/receipts/`. Source: `audit/briefs/closure-source-model-builds.md` (blob
`0b90981a1988`), cross-checked field by field against the receipt JSON.

| # | commit | job | exit | what |
|---|---|---|---|---|
| prev | `a83eccc` | `095592a8` | 0 | full library, pin `8db07497` |
| 01 | `bbce2e1` | `65192c17` | 0 | full library, pin `bfe9fb34` |
| 02 | `5d6ccfd` | `821e9fcf` | 0 | nested receipt maps |
| 03 | `c9bf107` | `2a91c96e` | 0 | receipt commit, same tree |
| 04 | `c9bf107` | `2fc2935d` | 0 | independent re-run from another clone |
| 05 | `ca6e03a` (overlay) | `d3815de1` | 1 | pin bump `6cbcbd51` probe; only the new lemma-2 helper failed |
| 06 | `ca6e03a` (overlay) | `8cfbb0d1` | 0 | targeted `Gate1ParityCdo`, lemma 2 green |
| 07 | `d8789c1` | `654cb38e` | 0 | full library at the committed pin bump |
| 08 | `b59551a` | `f2277b12` | 0 | receipt commit, same Lean tree |
| 09 | `a18c942` | `dccf6931` | 0 | hand-written Verity world deleted (1290 lines); 1257 Lake jobs |
| 10 | `cfa573e` | `2761f67d` | 1 | PRICE-1, parse error `Price1.lean:136` |
| 11 | `b9344ff` | `9ce49f65` | 0 | **PRICE-1 green**, 1259 jobs |
| 12 | `b1f469a` | `223fbba9` | 1 | APR-1, `cases` binder count |
| 13 | `2de8d5f` | `a036ac5a` | 1 | APR-1, binder named `slot` |
| 14 | `0555927` | `91f4ab9f` | 0 | **APR-1 green**, 1260 jobs, 38 axiom lines |
| 15 | `1c91d1c` | `6c91944e` | **none** | INTEREST-1 full `startEpoch` kernel `decide`; SIGTERM at deadline, ~21 GiB RSS, no olean, **no receipt** |
| 16 | `5bbc01f` | `2bbe59e2` | 1 | INTEREST-1, `Decidable` synthesis |
| 17 | `d5ae666` | `7164a369` | 0 | **INTEREST-1 green**, 1254 jobs |
| 18 | `b28dbb9` | `d364293f` | 1 | APR0-1, `Apr0Arithmetic` |
| 19 | `8a54937` | `03a7c951` | 1 | APR0-1, `Apr0Arithmetic` |
| 20 | `7477e29` | `c5c66fac` | 1 | APR0-1, `decide` stuck on keccak `structSlot` (G2) |
| 21 | `2f95c0b` | `6d054d6c` | 0 | **APR0-1 green**, 1263 jobs |
| 22 | `ce987dd` | `2655037d` | 0 | **LOSS-1 green**, 1265 jobs |
| 23 | `65f3819` | `e2cf9946` | 1 | RECOVERY-1, `Decidable` synthesis over the predicate def |
| 24 | `d1bd2ef` | `0bd63358` | 0 | **RECOVERY-1 green**, 1267 jobs |
| 25 | `a865c3a` | `bbee13da` | 1 | CLAIM-1, `List.Mem` is a recursive def |
| 26 | `fa45311` | `85f27ce7` | 1 | CLAIM-1, same module |
| 27 | `893bc87` | `b5f68eb3` | 1 | CLAIM-1, `ExecutableCallContext` type mismatch |
| 28 | `ed1f30f` | `3655cd41` | 0 | **CLAIM-1 green**, 1269 jobs |
| 29 | `74d9bf9` | `664d96dd` | 0 | **Gate-4 fresh-checkout reproduction of build 28**, 1269 jobs, `dirty=0` |

Two mutation checks were run at pin `8db07497` and both were **DETECTED**
(the mutated tree fails to build, as required):

| mutation | job | result | receipt |
|---|---|---|---|
| M1 — `setApr` branch flip `_cdo != zeroAddress` → `==` | `a0f0fff9` | lemmas 3, 5 and 8 fail (`unsolved goals`, `Gate1Parity.lean:57`); mutation not committed | `dgx-mutation-M1-setApr-branch-flip-failed-as-expected.json` (blob `8bd9135f18f9`) |
| M2 — `_virtualPriceAux` L336 rounding flip (divide before multiply) | `d1d6d7a9` | `decide` refutes `virtualPriceAux_floor_witness` (`MutationWitness.lean:47`); mutation not committed | `dgx-mutation-M2-virtualPriceAux-rounding-failed-as-expected.json` (blob `defa7d71bcf8`) |

These are the only evidence that the lemma suite has discriminating power; both
predate the guarantee work and neither targets a guarantee-specific lemma. A
mutation check against the CE-1 or CE-APR-1 witnesses does not exist.

---

## 6. Axiom audit

`ParetoCreditVault/Audit/Verity/Source/Axioms.lean` (blob `7c451d702f7b`)
carries **131** `#print axioms` lines. Read from the build-29 `log_tail`:

- **61** declarations list axioms; **70** list none.
- The only axioms that appear anywhere are `propext`, `Quot.sound` and
  `Classical.choice`.
- **No `sorryAx`. No `Lean.ofReduceBool`. No project axiom.** (`Lean.ofReduceBool`
  is the axiom `native_decide` would introduce; its absence is the machine-level
  confirmation that no `native_decide` was used.)

Distribution:

| group | declarations | axioms |
|---|---|---|
| Gate-1 parity lemmas 1, 2, 3-9 | 9 | `propext`, or `propext, Quot.sound` |
| Gate-1 rollback lemmas 10-16 + mutation witness | 8 | `propext`, or `propext, Classical.choice, Quot.sound` |
| `Spec.PriceArithmetic` (PRICE-1, T2) | 4 | `propext`, or `propext, Quot.sound` |
| `Price1` (CE-1 + non-loss witnesses, T3) | 7 | `propext, Classical.choice, Quot.sound` |
| `Apr1` (CE-APR-1 + A7 theorem, T1/T3) | 10 | `propext`, or `propext, Quot.sound` |
| `Interest1` faithful theorems + witnesses (T1/T3) | 8 | `propext` |
| `Interest1` start-formula (T5) | 6 | none |
| `Spec.Apr0Arithmetic` (T5) | 8 | none |
| `Apr0` (T4/T5) | 5 | `propext` (1), none (4) |
| `Spec.LossArithmetic` (T5) | 11 | none |
| `Loss1` (T3/T4/T5) | 7 | `propext` (1), `propext, Classical.choice, Quot.sound` (3), none (3) |
| `Spec.RecoveryArithmetic` (T5) | 12 | none |
| `Recovery1` (T3/T4/T5) | 10 | `propext` (5), `propext, Classical.choice, Quot.sound` (1), none (4) |
| `Spec.ClaimArithmetic` (T5) | 16 | none |
| `Claim1` (T3/T4/T5) | 10 | `propext` (1), `propext, Classical.choice, Quot.sound` (3), none (6) |

**One axiom is disclosed but not yet depended on.** Verity's G2 fix (#2432,
merged `5f1b9d71`, on the pin since `bfe9fb34`) makes hashed nested and struct
mappings executable at the Solidity keccak slots. Distinct-key separation in
that channel rests on Verity's `solidityMappingSlot_injective` axiom. **No
closure lemma depends on it at this pin.** Any future lemma that uses
distinct-key separation — the multi-user ghost sums of APR0-1, LOSS-1 and
CLAIM-1 will need it — must report that dependency.

---

## 7. Model-fidelity gaps (Verity)

Twenty-four gaps (G1-G24) were found by translating the pinned Solidity and are
recorded in `audit/VERITY-GAPS.md` (blob `41b93cba6fdf`), each with a minimal
repro and either a fix PR or an issue. Fourteen distinct Verity issues have
been filed (#2415, #2416, #2417, #2418, #2419, #2420, #2421, #2422, #2423,
#2424, #2427, #2431, #2434, #2435); four fix PRs are merged (#2425, #2430,
#2432, #2436), three of them on the pin. Two gaps — G23 and G24 — are still
unfiled (§7.3).

### 7.1 Gaps closed on the pin

| gap | what | resolution |
|---|---|---|
| G3 | `selfCall f(args)` could not hop into a function with external calls | PR #2425 merged `e53c0ef1`, on the pin |
| G2 | nested/struct mapping accessors were `pure 0` stubs | PR #2432 merged `5f1b9d71`, on the pin since `bfe9fb34`; build 01's `Probe.lean` output shows `Contracts.structMemberAt 219 w` / `structMember2At 226 0` at the real keccak slots |
| G1 | `linked_contracts` bindings were parsed but never consumed: a bound call still elaborated to the adversary-oracle stub, so the callee body was never executed | PR #2430 merged `6cbcbd51`, on the pin since `d8789c1`; bound calls lower to `Contract.hopCall`/`hopCallView`, which unblocked Gate-1 lemma 2 |

G1 was the central one: before the fix, no cross-contract statement could be
made on the executable plane at all.

### 7.2 Gaps merged upstream but **not** pinned

G8 (`if` without `else`), G10 (monadic rebind of a mutable), G11 (view-frame
automation) and G14 (multi-return typed calls) are fixed by Verity PR #2436,
merged 2026-09-20 as `58c7354f`. **That commit is not pinned**, so all four
gaps are still live for this assessment, and G14 in particular is a stated
blocker for the LOSS-1 `_stopEpoch`, RECOVERY-1 `_safeTransferFrom` and CLAIM-1
`_erc20BalanceOf` residuals. Bumping the pin is the obvious next build-track
item; it will require a full revalidation build.

### 7.3 Open Verity issues still to file — G23 and G24

These two were surfaced by the G1 fix itself and are **not yet filed**. Both
are recorded in `audit/VERITY-GAPS.md` with "ISSUE to file".

**G23 — public state-variable getters cannot be hop targets.** *Severity:
fidelity.* With the G1 fix, a typed call on a uniquely bound interface lowers
to `hopCall`/`hopCallView` of `<callee>.<method>`. But a Solidity public state
variable (`manager`, `borrower`, `pendingWithdraws`, `pendingInstantWithdraws`,
`totEpochDeposits`, `unscaledApr`, `maxApr`) is a `StorageSlot` in the
generated callee, not a `Contract` function, so its auto-generated getter
cannot be a hop target — elaboration would apply `hopCallView` to a
`StorageSlot`.

*Workaround in the closure sources:* those seven strategy getters were moved to
the **unbound** interface `IIdleCreditVaultState`, which keeps the adversary
oracle stub exactly as before the pin bump. The twelve strategy functions and
the parent's `IIdleCDOStrategy` binding do hop into the generated strategy
body.

*Consequence for this assessment — this is the single largest blocker.* Every
generated body that reads the CDO through an unbound interface is unevaluable:
LOSS-1 `_lossActiveBasis`, RECOVERY-1 `_defaultActiveInterestBasis` and
`_defaultBBBasis`, APR0-1 `prepareStopEpochWithApr0`. Those are precisely the
"establish actual computed bases, not free helper inputs" clauses of three
guarantees. G23 is why LOSS-1, RECOVERY-1 and APR0-1 stop where they do.

*Suggested Verity action:* generate getter functions for `storage` fields, or
make the binding getter-aware.

**G24 — `hopCall`/`hopCallView` namespace only the `.slot` channel.**
*Severity: proof, central.* The hop namespaces the scalar-word channel through
`StorageKey.contractSlot`, but the `.addr`, mapping and transient channels stay
**global** across the hop. Same-numbered address slots of caller and callee
therefore alias: in the executable plane the CDO's `weth` (205), `token` (207)
and `guardian` (208) *are* the strategy's `idleCDO`, `borrower` and `manager`,
and the ERC20/tranche mapping slots are shared with the CDO's mappings.

*Consequence:* any cross-contract lemma that reads an address field or a mapping
inside a hop would be **unsound as a fidelity statement** until the channels are
namespaced.

*Containment at this pin — checked, not assumed.* Gate-1 lemma 2
(`Gate1ParityCdo.lean`) reads only the strategy's `lastApr`, a `.slot` word,
which *is* namespaced. No other closure lemma crosses a hop. So no result in
this report depends on the aliasing. This containment is a property of the
current lemma set and will have to be rechecked whenever a lemma is added that
crosses a hop — in particular the CLAIM-1 and RECOVERY-1 ERC-20 hop residuals,
which are exactly the case G24 makes unsound.

*Suggested Verity action:* namespace the `.addr` and mapping channels in
`switchSlotWorld`.

G15 (cyclic `linked_contracts` bindings) is unchanged and related: the strategy
still reads the CDO through unbound interfaces because the CDO binds the
strategy first.

### 7.4 Documentation residuals inside the Lean tree

Two cosmetic inaccuracies were found and **deliberately left in place**, so
that the Lean tree at this pin stays byte-identical to the tree validated by
Spark builds 28 and 29 (§2). They should be fixed in the next slice that
touches Lean and rebuilds:

1. `Source/Axioms.lean` (blob `7c451d702f7b`) — the module docstring enumerates
   "PRICE-1, APR-1, INTEREST-1, APR0-1, LOSS-1 and RECOVERY-1" and omits
   **CLAIM-1**, although the file carries 26 CLAIM-1 `#print axioms` lines.
2. `Spec/RecoveryArithmetic.lean` (blob `b2c695622e61`) — several doc comments
   state numeric witnesses in implication form, e.g. "Subprecision recovery:
   `R0 < T ⇒ r < 1e18`" above `theorem multiplier_subprecision :
   recoveryMultiplier 270 300 < recoveryFull`. The statement is a single
   instance; the comment reads as quantified.
3. The `_generated` suffix convention (§3) should be annotated in
   `Source/Loss1.lean`, `Source/Recovery1.lean` and `Source/Claim1.lean` the way
   the APR0-1 brief now is.

---

## 8. Solidity differential replay

`tests/solidity/`, executed at commit `6fc5bd2e3fdbb397f76f1e746ed8dcd43c13f656`
against the pinned Solidity in `reference/solidity` (idle-tranches `54502d16`),
behind a `TestProxy` deployment fixture.

**Toolchain:** forge 1.8.3 (`cae51ad458f6abb64852b7709eb784352429825d`), solc
0.8.10, EVM `london`, optimizer on, runs 1 (`foundry.toml`).
**Command:** `forge test --root . --match-path 'tests/solidity/*.t.sol' -vvv`.
**Result: 12 passed, 0 failed, 0 skipped; exit code 0.**
Log: `tests/solidity/forge-test-run.log` (blob `bea2bb75bb66`). Receipt:
`audit/receipts/local-forge-replay-6fc5bd2.json` (blob `b04acb82f17b`).

The receipt records a sha256 for each test source and the log. All four were
recomputed against the committed files at this pin and **match**:

| file | sha256 |
|---|---|
| `tests/solidity/Apr1Counterexample.t.sol` | `bcf3c097007776d0e4462d83ec1be8f31ce6073c843201f892a2850e8fcdb7fe` |
| `tests/solidity/Claim1Invariants.t.sol` | `8a096e3aefeb6b4b7a6b320dcba10748cf805e6d1a7ca2b26bdb730b704845ab` |
| `tests/solidity/fixtures/ParetoVaultFixture.sol` | `c0fc4af485ea307c01f1be327c9213c71e130cc42ee54afc7e7c869dae103b70` |
| `tests/solidity/forge-test-run.log` | `e6c27ffd5e40fc7cae68269c62430b968d38c1bf6bb2ba137d6a3cfc955db786` |

**`Apr1Counterexample.t.sol` — 6/6 pass.** Replays CE-APR-1 on the real source:
`test_CE_APR_1_managerMovesAprWhileEpochRunning`,
`test_CE_APR_1_setAprsAlsoMovesAprWhileEpochRunning`,
`test_CE_APR_1_onlyTheRunningEpochGuardIsMissing` (the other setter guards do
hold — only the running-epoch guard is absent),
`test_CE_APR_1_midEpochAprChangesDepositDuringEpochInterest`,
`test_CE_APR_1_midEpochAprChangesWithdrawRequestInterest`,
`test_CE_APR_1_cachedExpectedInterestDivergesFromLiveApr`.

**`Claim1Invariants.t.sol` — 6/6 pass.** Replays the CLAIM-1 safety fragment:
`test_CLAIM_1_recoveryReserveConservationAcrossSequence`,
`test_CLAIM_1_recoveryOverdrawReverts`,
`test_CLAIM_1_repeatedClaimsNeverRepayTheSameEntitlement`,
`test_CLAIM_1_zeroPayoutClearingSpendsNothing`,
`test_CLAIM_1_postDefaultRequestsAreNotHaircutTwice`,
`test_CLAIM_1_fundedClaimsCannotSpendTheRecoveryReserve`.

**Scope — stated in every artifact and restated here.** The replay corroborates
CE-APR-1 and the CLAIM-1 safety fragment **on the real source**, which is
valuable: it shows the findings are not artefacts of the Lean model. It
**discharges no OPEN Lean obligation**. In particular it does not establish the
quantified CLAIM-1 conservation statement, the
`strategyUnderlyingBalance ≥ remainingReserve` episode invariant, or the
liveness half; and it does not extend `A7Step`. There is **no** Solidity replay
for CE-1, INTEREST-1, APR0-1, LOSS-1 or RECOVERY-1.

The build profile is a **source-harness** profile, not a deployment-identity
claim: production uses optimizer runs 1 for `IdleCDOEpochVariant` and
`IdleCDOCreditVault` and usually 999999 for `IdleCreditVault` (client answer 2);
the standalone strategy setting is not reproduced here. Model-level results do
not depend on it.

---

## 9. Domain, assumptions and what is excluded

From `audit/assumptions.yaml` (blob `74af6e3b5f02`) and
`audit/PROPERTIES.md` (blob `163a90c3e4ea`), fixed by the client's answers of
2026-09-18.

**Domain.** Primary: **AA-only vaults** — no live vault has a junior tranche,
and all live vaults except Bastion are upgraded to the pinned code. Secondary:
the BB path is modeled faithfully and results are stated for it separately.
**Excluded, results do not transfer:** the prefunded variant
(`IdleCDOEpochVariantPrefunded`), programmable-borrower vaults
(`isProgrammableBorrower = true`), and initialization history — the analysis
starts at the A1 checkpoint.

**Named assumptions.**

| id | assumption | status |
|---|---|---|
| A1 | Well-formed initialized checkpoint (recovery accounting initialized, AYS off, base epoch variant, no epoch running, saved price ≤ NAV per share, every aggregate equals the sum of its per-user mapping entries) | **named; the concrete predicate is still OPEN** — this is a load-bearing gap |
| A2 | Standard OpenZeppelin ERC-20 underlying: no fee-on-transfer, no callbacks | modeled in `Source/Tokens/ERC20.lean` |
| A3 | Borrower is opaque — only whether `transferFrom` succeeds is observable | external interface |
| A4 | No rescue, upgrade or role change during the episode | operational (client answer 8) |
| A5 | Fees and durations fixed during the episode; `bufferPeriod` fixed after the first epoch | operational (client answer 6) |
| A6 | `isInterestMinted` changes at most once, cash → minted, never back | operational (client answer 5) |
| A7 | **No strategy APR setter call while an epoch runs.** The pinned source has no such guard | **optional**; APR-1 is delivered as CE-APR-1 plus a theorem under A7 |
| A8 | Monotone `block.timestamp` | environment |

A1 is the one to watch: every guarantee's domain begins at "a well-formed
initialized accounting checkpoint", and that checkpoint has a named
description but no concrete Lean predicate. Until it has one, the phrase
"consistency at the initial checkpoint preserved through the episode, never
re-assumed per step" — which the CLAIM-1 owner statement demands explicitly —
cannot be discharged.

**Standing open obligations, all seven guarantees.** Recorded identically in
every entry of `audit/guarantees.yaml`: independent formal specification and
full clause mapping; canonical execution and actual-source differential
coverage; foundational-only transitive trust inspection; independent
exact-commit source/spec/proof review. None of these is addressed by this
report.

---

## 10. Registry metadata mismatches surfaced and fixed at this pin

Assembling this report surfaced nine mismatches between the registry artifacts
and the machine-checked evidence. All were fixed in the commit this report
pins; all are documentation. Details in `audit/briefs/pre-fix-report.md` (blob
`12c1d201b7e4`).

| # | artifact | mismatch | fix |
|---|---|---|---|
| 1 | `audit/guarantees.yaml` | PRICE-1 was the only guarantee with no `evidence_note`; the PR checklist recorded it as "to be updated with the build 10 receipt" | `evidence_note` added with build 10 (`cfa573e`, job `2761f67d`, exit 1), build 11 (`b9344ff`, job `9ce49f65`, exit 0), both receipts, the axiom lines, and the claim-strength note |
| 2 | `audit/PROPERTIES.md` | RECOVERY-1 evidence was the bare string "OPEN." while `guarantees.yaml` carried a full evidence note | filled in to the format used by the other six |
| 3 | `audit/PROPERTIES.md` | PRICE-1 evidence named build 11 without job id or receipt, unlike the other six | job, both receipts, build 10 and the CE-1 witness names added |
| 4 | `audit/artifacts.lock.json` | no `recovery1` key under `verity_source_model` — the only guarantee missing one | added |
| 5 | `audit/artifacts.lock.json` | five receipts present under `audit/receipts/` were absent from `spark_receipts`: `d1bd2ef` (build 24), `65f3819-failed` (build 23), `0f89f4c-failed`, `0b88807-overlay1-failed`, `0b88807-failed` | all five added |
| 6 | `audit/artifacts.lock.json` | the Verity pin note ended "G1 fix PR #2430 is open and NOT pinned", true of the previous pin but contradicting the head of the same note | attributed to the previous pin explicitly |
| 7 | `audit/briefs/guarantee-apr0-1.md` | the Result-1 table named five declarations that **do not exist** (`storedRate_of_positive_principal`, `per_user_interest`, `rounded_sum_le_bucket`, `claim_basis_ne_burn_of_positive_interest`, `residue_witness`) and stated them as quantified lemmas | replaced with the real names and their elaborated statements, which are numeric witnesses |
| 8 | `audit/briefs/guarantee-apr0-1.md` | the Result-2 table presented three declarations as generated-model results although their proof terms are the independent-domain witnesses | annotated per row; the consequence (APR0-1 has no T3 result) made explicit |
| 9 | `audit/briefs/closure-source-model-builds.md` | heading "Status (2026-09-20)" over a table running to build 29 of 2026-09-21 | retitled |

Mismatches 7 and 8 are the substantive ones: a reader of the APR0-1 brief would
have understood the rounding-residue clause to be discharged in general, when
it is witnessed at two arithmetic points.

---

## 11. Artifact manifest

Git blob SHA (first 12 hex digits) of every artifact cited above, at the pin
`078ec57fd994b43bd331a3948cef2539092f0f73`. Verify with
`git cat-file blob <sha>` or `git ls-tree -r 078ec57`.

### Registry and properties

| blob | path |
|---|---|
| `7ef5ddd58e7a` | `audit/GATE0.md` |
| `7acb9b892ab6` | `audit/GATE1.md` |
| `77842f9f6da9` | `audit/IMPLEMENTATION-BRIEF.md` |
| `163a90c3e4ea` | `audit/PROPERTIES.md` |
| `bcfe6ad6cc75` | `audit/SOURCE-REVIEW.md` |
| `41b93cba6fdf` | `audit/VERITY-GAPS.md` |
| `ed25d94e2a3f` | `audit/artifacts.lock.json` |
| `74af6e3b5f02` | `audit/assumptions.yaml` |
| `afebdb5bc807` | `audit/guarantees.yaml` |
| `8193b7dfe4c7` | `audit/source-map.yaml` |

### Briefs

| blob | path |
|---|---|
| `ba4ba637893b` | `audit/briefs/closure-gate1-parity.md` |
| `0b90981a1988` | `audit/briefs/closure-source-model-builds.md` |
| `9d49d6758c3f` | `audit/briefs/closure-source-model.md` |
| `543320ef5bc6` | `audit/briefs/guarantee-apr-1.md` |
| `076a1ee98252` | `audit/briefs/guarantee-apr0-1.md` |
| `cdfefc213154` | `audit/briefs/guarantee-claim-1.md` |
| `288d020b446c` | `audit/briefs/guarantee-interest-1.md` |
| `4f468b9c1f4c` | `audit/briefs/guarantee-loss-1.md` |
| `f9fafc5fa940` | `audit/briefs/guarantee-price-1.md` |
| `331b4654d4c4` | `audit/briefs/guarantee-recovery-1.md` |
| `12c1d201b7e4` | `audit/briefs/pre-fix-report.md` |

### Spark and replay receipts

| blob | path |
|---|---|
| `ac2d2899bb72` | `audit/receipts/dgx-core-manifest-failure.json` |
| `64065205f7e0` | `audit/receipts/dgx-gate1-verity-modules-build-45a5778-failed.json` |
| `74e4b707c4e6` | `audit/receipts/dgx-gate1-verity-modules-build-54d8b2b-failed.json` |
| `dd053cd76d4e` | `audit/receipts/dgx-gate1-verity-modules-build-57fbdc9-failed.json` |
| `3ccb271baef8` | `audit/receipts/dgx-gate1-verity-modules-build-6cafc8f-failed.json` |
| `feb9ead7a571` | `audit/receipts/dgx-gate1-verity-modules-build-7a39316-failed.json` |
| `3e30bf622ce3` | `audit/receipts/dgx-gate1-verity-modules-build-9086119-failed.json` |
| `88655ca696c4` | `audit/receipts/dgx-gate1-verity-modules-build-e8e8511-failed.json` |
| `38990f6944ee` | `audit/receipts/dgx-gate1-verity-modules-build-ea867d2-failed.json` |
| `b4464fa210c8` | `audit/receipts/dgx-gate1-verity-modules-build.json` |
| `c12921ce9ae0` | `audit/receipts/dgx-infrastructure-syntax-failure.json` |
| `8af48b5cbef3` | `audit/receipts/dgx-initial-preflight.json` |
| `8bd9135f18f9` | `audit/receipts/dgx-mutation-M1-setApr-branch-flip-failed-as-expected.json` |
| `defa7d71bcf8` | `audit/receipts/dgx-mutation-M2-virtualPriceAux-rounding-failed-as-expected.json` |
| `9d5ef14d53da` | `audit/receipts/dgx-pinned-core-preflight.json` |
| `f33fa0d92321` | `audit/receipts/dgx-pinned-toolchain-preflight.json` |
| `29cdd76ce6cd` | `audit/receipts/dgx-source-gate1cdo-build-ca6e03a-pin-6cbcbd51-overlay.json` |
| `ecd9d15ce25e` | `audit/receipts/dgx-source-lib-build-0555927.json` |
| `09817ab2b0fb` | `audit/receipts/dgx-source-lib-build-0b88807-failed.json` |
| `1eda7d3dce4f` | `audit/receipts/dgx-source-lib-build-0b88807-overlay1-failed.json` |
| `2f8955b4a40d` | `audit/receipts/dgx-source-lib-build-0f89f4c-failed.json` |
| `1131a55e32d3` | `audit/receipts/dgx-source-lib-build-2de8d5f-failed.json` |
| `9ea56656455c` | `audit/receipts/dgx-source-lib-build-2f95c0b.json` |
| `30a54327874d` | `audit/receipts/dgx-source-lib-build-5bbc01f-failed.json` |
| `fc061f403a80` | `audit/receipts/dgx-source-lib-build-5d6ccfd.json` |
| `6c13afbe7cbf` | `audit/receipts/dgx-source-lib-build-65f3819-failed.json` |
| `644a50e37233` | `audit/receipts/dgx-source-lib-build-7477e29-failed.json` |
| `d6d1034154d8` | `audit/receipts/dgx-source-lib-build-74d9bf9-freshcheckout.json` |
| `7a916b83fdb8` | `audit/receipts/dgx-source-lib-build-893bc87-failed.json` |
| `c748019a7370` | `audit/receipts/dgx-source-lib-build-8a54937-failed.json` |
| `7401ef0d1f8c` | `audit/receipts/dgx-source-lib-build-a18c942.json` |
| `c91b4624a44d` | `audit/receipts/dgx-source-lib-build-a83eccc.json` |
| `f74348156b94` | `audit/receipts/dgx-source-lib-build-a865c3a-failed.json` |
| `9d4a28eb05db` | `audit/receipts/dgx-source-lib-build-b1f469a-failed.json` |
| `ea9cdf422d79` | `audit/receipts/dgx-source-lib-build-b28dbb9-failed.json` |
| `6bdc3a53c5a6` | `audit/receipts/dgx-source-lib-build-b59551a.json` |
| `471845728bb3` | `audit/receipts/dgx-source-lib-build-b9344ff.json` |
| `a049b212b39e` | `audit/receipts/dgx-source-lib-build-bbce2e1.json` |
| `e684e439737e` | `audit/receipts/dgx-source-lib-build-c9bf107-b04.json` |
| `fa2e09359a67` | `audit/receipts/dgx-source-lib-build-c9bf107.json` |
| `50f7f5f44454` | `audit/receipts/dgx-source-lib-build-ca6e03a-pin-6cbcbd51-overlay-failed.json` |
| `0f42984c62c3` | `audit/receipts/dgx-source-lib-build-ce987dd.json` |
| `92fe7ca76629` | `audit/receipts/dgx-source-lib-build-cfa573e-failed.json` |
| `b23ead20fe30` | `audit/receipts/dgx-source-lib-build-d1bd2ef.json` |
| `d19ff92776f6` | `audit/receipts/dgx-source-lib-build-d5ae666.json` |
| `cae07f42f5c8` | `audit/receipts/dgx-source-lib-build-d8789c1.json` |
| `54e092396549` | `audit/receipts/dgx-source-lib-build-ed1f30f.json` |
| `e421efc24665` | `audit/receipts/dgx-source-lib-build-fa45311-failed.json` |
| `da1f653b87a9` | `audit/receipts/dgx-spec-modules-build.json` |
| `b04acb82f17b` | `audit/receipts/local-forge-replay-6fc5bd2.json` |
| `501f9eedee11` | `audit/receipts/local-gate1parity-build.json` |
| `ef9fc5cbc344` | `audit/receipts/local-source-cdo-build.json` |
| `5e08e9d85a6f` | `audit/receipts/local-source-strategy-build-failed.json` |
| `94eaf399c509` | `audit/receipts/local-source-strategy-build.json` |

### Lean — independent domain (Spec)

| blob | path |
|---|---|
| `d5b6357233de` | `ParetoCreditVault/Audit/Spec/Apr0Arithmetic.lean` |
| `4a752e69f049` | `ParetoCreditVault/Audit/Spec/ClaimArithmetic.lean` |
| `6a32468fa731` | `ParetoCreditVault/Audit/Spec/LossArithmetic.lean` |
| `ea32fc8c5205` | `ParetoCreditVault/Audit/Spec/Predicates.lean` |
| `f4c42dd55c7c` | `ParetoCreditVault/Audit/Spec/PriceArithmetic.lean` |
| `b2c695622e61` | `ParetoCreditVault/Audit/Spec/RecoveryArithmetic.lean` |
| `0e6567f0fbeb` | `ParetoCreditVault/Audit/Spec/Units.lean` |

### Lean — generated model (Verity/Source)

| blob | path |
|---|---|
| `968d915dbd5e` | `ParetoCreditVault/Audit/Verity/Source/Apr0.lean` |
| `f13182bb9815` | `ParetoCreditVault/Audit/Verity/Source/Apr1.lean` |
| `7c451d702f7b` | `ParetoCreditVault/Audit/Verity/Source/Axioms.lean` |
| `9e9a8b8b813e` | `ParetoCreditVault/Audit/Verity/Source/CheckContracts.lean` |
| `f00479f396dc` | `ParetoCreditVault/Audit/Verity/Source/Claim1.lean` |
| `ad7760680c84` | `ParetoCreditVault/Audit/Verity/Source/Gate1ParityCdo.lean` |
| `3eaf6e07f3a1` | `ParetoCreditVault/Audit/Verity/Source/Interest1.lean` |
| `737ca5d47142` | `ParetoCreditVault/Audit/Verity/Source/Loss1.lean` |
| `3400cdedbfdd` | `ParetoCreditVault/Audit/Verity/Source/MutationWitness.lean` |
| `5cf5d355b33a` | `ParetoCreditVault/Audit/Verity/Source/Price1.lean` |
| `cb62de6d91bb` | `ParetoCreditVault/Audit/Verity/Source/Recovery1.lean` |

### Solidity replay

| blob | path |
|---|---|
| `327327370915` | `tests/solidity/Apr1Counterexample.t.sol` |
| `2e1a22453d57` | `tests/solidity/Claim1Invariants.t.sol` |
| `2520b9dc1a7a` | `tests/solidity/README.md` |
| `627f0f7a8900` | `tests/solidity/fixtures/ParetoVaultFixture.sol` |
| `bea2bb75bb66` | `tests/solidity/forge-test-run.log` |

### Other audit artifacts

| blob | path |
|---|---|
| `7ff698d63cb7` | `audit/repro/lean-do-mut-order.lean` |


---

## 12. What this report does not claim

Stated plainly, so that no reader has to infer it:

1. **No guarantee is closed.** All seven are OPEN. Five have a start fragment;
   two have a counterexample against the guarantee as stated. None has a
   complete proof.
2. **No claim of deployment identity.** The Solidity build profile is a source
   harness (solc 0.8.10, london, runs 1). Bytecode equivalence with any deployed
   contract is not asserted and was not checked.
3. **The generated model is not verified against the compiler.** Faithfulness to
   the pinned Solidity rests on the review in `audit/SOURCE-REVIEW.md` (blob
   `bcfe6ad6cc75`, 151 functions `TRANSLATED_UNPROVED`, 22 unmapped
   init-only/unused), on `#check_contract` passing 17/17, and on the two
   mutation checks. It is not a machine-checked correspondence.
4. **T5 results are arithmetic, not verification.** Where a guarantee's evidence
   is T5 only — APR0-1's rounding-residue clause is the clearest case — the
   implementation has not been checked for that clause at all.
5. **Liveness is untouched.** CLAIM-1's liveness half ("every eligible
   entitlement has a successful claim path") is not addressed anywhere in the
   tree.
6. **The Forge replay discharges nothing.** It corroborates two findings on the
   real source. It is not a substitute for any OPEN Lean obligation.
7. **No fix is assessed.** The client intends to add a running-epoch APR guard.
   That guard does not exist at the pinned commit and nothing here speaks to it.
8. **No independent review has occurred.** The four standing open obligations of
   §9 — independent specification, differential coverage, foundational-only
   trust inspection, independent exact-commit review — remain open for all seven
   guarantees.

---

*Prepared at `078ec57fd994b43bd331a3948cef2539092f0f73` on branch
`assessment/source-faithful-accounting` of
`lfglabs-dev/pareto-credit-vault-proof-closure`. Documentation only: no Lean
proof, pin or build was changed in producing it.*
