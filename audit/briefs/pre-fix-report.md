# Mission brief: pre-fix audit report

Goal: write the pre-fix audit report for the Pareto Credit Vault
source-faithful accounting assessment — the last item under "Open items" of
the closure PR checklist — covering the seven mandatory guarantees
(PRICE-1, APR-1, INTEREST-1, APR0-1, LOSS-1, RECOVERY-1, CLAIM-1) at a pinned
SHA, and fix the registry metadata mismatches the exercise surfaces.

Deliverable: `audit/PRE-FIX-REPORT.md`. Client: Thomas Marchand, LFG Labs.
Repository `lfglabs-dev/pareto-credit-vault-proof-closure`, branch
`assessment/source-faithful-accounting`, PR #1.

Predecessors: the seven guarantee briefs `audit/briefs/guarantee-*.md`, the
build track `audit/briefs/closure-source-model-builds.md`, the translation and
Gate-1 parity briefs `closure-source-model.md` / `closure-gate1-parity.md`.

## Scope and constraints

Documentation only. No Lean proof change, no `lakefile.lean` / pin change, no
merge, no force-push, no secret, no `native_decide`. The Lean tree
`ParetoCreditVault/` is deliberately left byte-identical to the tree validated
by Spark builds 28 and 29 (git tree `f9232a3f898ea593b1b56229eb0d5053b66da96b`),
so every axiom line and `#check_contract` result quoted in the report stays
backed by an existing receipt and nothing needs re-running on the Spark node.
All seven guarantees stay OPEN; the report does not change any status.

## Method

Evidence-first. Every statement in the report is traced to one of:

- a Spark build receipt under `audit/receipts/` (commit, job id, exit code,
  timestamps, `log_tail`);
- an axiom line read out of the `log_tail` of the most recent green
  full-library receipt;
- a Lean declaration read at the head of this branch;
- the local Forge replay log `tests/solidity/forge-test-run.log` and its
  receipt `audit/receipts/local-forge-replay-6fc5bd2.json`;
- `audit/guarantees.yaml`, `audit/PROPERTIES.md`, `audit/artifacts.lock.json`,
  `audit/VERITY-GAPS.md`, `audit/assumptions.yaml`.

Anything not backed that way is reported as an open obligation, not as a
result. Where a registry entry described a declaration in stronger terms than
the declaration actually carries, the report states the elaborated statement
and the registry entry was corrected (below).

Three checks were run against the artifacts rather than taken on trust:

1. **Head identity.** `git ls-remote` resolves
   `refs/heads/assessment/source-faithful-accounting` to
   `5e16aefa2aac467925bad722950262ff6e6539b4`, unchanged since the previous
   dispatch; the report is written from that head.
2. **Build coverage of the head.** The `ParetoCreditVault/` git tree at
   `ed1f30f` (build 28), `74d9bf9` (build 29), `6687e58` and the head
   `5e16aef` are the same object,
   `f9232a3f898ea593b1b56229eb0d5053b66da96b`. The commits after `74d9bf9`
   touch only `audit/` and `tests/solidity/`. So the build-29 fresh-checkout
   receipt validates the head's Lean tree verbatim.
3. **Receipt arithmetic.** The 131 `#print axioms` lines of
   `Source/Axioms.lean` were re-read out of the build-29 `log_tail`: 61
   declarations list axioms, 70 list none, no `sorryAx`, no
   `Lean.ofReduceBool`, no project axiom. The four sha256 digests recorded in
   `audit/receipts/local-forge-replay-6fc5bd2.json` were recomputed against the
   committed files and match.

## Claim-strength classification

The exercise needed a vocabulary the registry did not have, because
"THEOREM" was being used for declarations of very different strength. The
report classifies every machine-checked declaration into five tiers (T1-T5,
defined in its §3) — from quantified theorems over all states of the generated
model down to concrete numeric witnesses on the independent domain — and gives
the per-guarantee tier profile. This is the report's main analytic
contribution and the basis for its residual lists.

## Registry metadata mismatches surfaced and fixed

All fixes are in `audit/`, all are documentation.

| # | artifact | mismatch | fix |
|---|---|---|---|
| 1 | `audit/guarantees.yaml` | PRICE-1 was the only guarantee with no `evidence_note`; the PR checklist recorded it as "to be updated with the build 10 receipt" | added `evidence_note` with build 10 (`cfa573e`, job `2761f67d`, exit 1) and build 11 (`b9344ff`, job `9ce49f65`, exit 0), both receipts, the axiom lines and the claim-strength note |
| 2 | `audit/PROPERTIES.md` | RECOVERY-1 evidence was the bare string "OPEN." while `guarantees.yaml` carried a full evidence note | filled in to the format used by the other six, with builds 23/24 and the OPEN residual |
| 3 | `audit/PROPERTIES.md` | PRICE-1 evidence named build 11 without job id or receipt, unlike the other six | added job `9ce49f65`, both receipts, build 10, the CE-1 witness names and the residual |
| 4 | `audit/artifacts.lock.json` | no `recovery1` key under `verity_source_model` (the only guarantee missing one) | added, matching the shape of `loss1` / `claim1` |
| 5 | `audit/artifacts.lock.json` | five receipts present under `audit/receipts/` were absent from `spark_receipts`: `d1bd2ef` (build 24), `65f3819-failed` (build 23), `0f89f4c-failed`, `0b88807-overlay1-failed`, `0b88807-failed` | all five added in build order |
| 6 | `audit/artifacts.lock.json` | the Verity pin note ended with "G1 fix PR #2430 is open and NOT pinned", true of the previous pin `bfe9fb34` but contradicting the head of the same note | rewritten to attribute the sentence to the previous pin explicitly |
| 7 | `audit/briefs/guarantee-apr0-1.md` | the "Result 1" table named five declarations that do not exist (`storedRate_of_positive_principal`, `per_user_interest`, `rounded_sum_le_bucket`, `claim_basis_ne_burn_of_positive_interest`, `residue_witness`) and stated them as quantified lemmas; the real declarations are numeric witnesses | table replaced with the actual names and elaborated statements, plus an explicit note that none is quantified |
| 8 | `audit/briefs/guarantee-apr0-1.md` | the "Result 2" table presented `apr0_once_generated`, `apr0_positive_realized` and `claim_basis_distinct_from_burn` as generated-model results; their proof terms are the independent-domain witnesses and they mention no generated body | annotated per row; added the consequence that APR0-1 has no kernel evaluation of a generated APR0 body |
| 9 | `audit/briefs/closure-source-model-builds.md` | heading "Status (2026-09-20)" over a table running to build 29 of 2026-09-21 | retitled to the covered range |

## Surfaced and reported, deliberately not fixed

- `ParetoCreditVault/Audit/Verity/Source/Axioms.lean` — the module docstring
  enumerates "PRICE-1, APR-1, INTEREST-1, APR0-1, LOSS-1 and RECOVERY-1" and
  omits CLAIM-1, although the file carries 26 CLAIM-1 `#print axioms` lines.
  Editing it would change the Lean tree and cost the head its identity with the
  build-28/29 receipts for a comment. Recorded in the report's §7 as a
  documentation residual for the next Lean-touching slice.
- The doc comments of `Spec/RecoveryArithmetic.lean` gloss numeric witnesses in
  implication form (for example "Subprecision recovery: `R0 < T ⇒ r < 1e18`"
  above `recoveryMultiplier 270 300 < recoveryFull`). Same reason; recorded in
  §7.

## Pinning

The registry fixes and this brief are committed first; the report is then
written against that SHA and pins it in its header, so the report describes a
tree that exists and that a reader can check out. The report's own commit adds
only `audit/PRE-FIX-REPORT.md`.
