# Delegated missions: common rules

Every mission in this directory produces **one pull request** against `main`
of `lfglabs-dev/pareto-credit-vault-proof-closure`. The mission never merges;
the controller reviews and merges.

## Fixed inputs (do not change)

- Source under audit: Idle-Labs/idle-tranches `54502d1` (vendored, see
  `audit/source-map.yaml` for function -> source line -> Lean line).
- Verity pin: `600014d5be3ece57be639d8ec617b9c4736d02cd` (`lakefile.lean`,
  `lake-manifest.json`). Do not repin.
- Scope (client answers): AA-only vaults primary, BB secondary;
  prefunded and programmable-borrower vaults excluded
  (`isProgrammableBorrower = 0`).
- Status and gaps: `audit/STATUS-2026-09-29.md`; per-guarantee briefs in
  `audit/briefs/guarantee-*.md`; registry `audit/guarantees.yaml` (JSON);
  named assumptions `audit/assumptions.yaml`.

## Hard rules

1. No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`,
   `unsafe`, `set_option debug.skipKernelTC`, or `decide := true` tricks.
   `grep -rnE "sorry|admit|native_decide|^axiom" ParetoCreditVault` must not
   show anything new outside comments.
2. Every new theorem is listed with `#print axioms` in the track file
   `ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/<Track>.lean` (add the
   imports it needs). Its build output must list only `propext`,
   `Classical.choice`, `Quot.sound`. Do not edit `Source/Axioms.lean`.
3. Statements are about the **generated** model
   (`Source/Cdo/*.lean`, `Source/Strategy/*.lean`, `Source/Tokens/*.lean`)
   for **every** state satisfying explicitly named hypotheses. No
   hand-written replacement of a generated body. Any new hypothesis that is
   not a scope/wiring fact goes into `audit/assumptions.yaml` with an id.
4. Stay inside your track's files (listed in your mission file). Shared
   files you may touch: `Common/Exec.lean` (append-only, new lemmas at the
   end), your guarantee's entry in `audit/guarantees.yaml`, your brief. Do not
   reformat or reorder anything else.
5. Build before opening the PR:
   `lake exe cache get && lake build ParetoCreditVault 2>&1 | tee build.log`.
   The build takes 35-60 min (`Cdo/IdleCDOEpochVariant` alone 20-30 min);
   while iterating, build only your modules
   (`lake build ParetoCreditVault.Audit.Verity.Source.<Module>`).
6. Commit the receipt `audit/receipts/mission-<id>-<shortsha>-build.json`:
   `{"commit", "command", "exit_code", "duration_s", "jobs", "final_line",
   "sorry_warnings", "error_lines", "build_log_sha256", "axiom_lines"}` plus
   the `#print axioms` output of your track file. Do not commit `build.log`.
7. Commit often (small commits, clear messages). Push your branch early.
8. PR: title `[<id>] <summary>`, body = what is proved (theorem names and
   plain-language statements), hypotheses used, what remains open, build
   receipt path, `#print axioms` output. Open it as ready for review.
9. If you find a real counterexample on the source, stop proving the false
   statement: formalize it (a kernel-checked witness on the generated model
   and, if possible, a Forge replay in `tests/solidity/`) and report it in the
   PR as a finding.
10. If blocked for more than ~2 hours on the same obligation, push what you
    have, open the PR as a draft, and describe precisely what is blocking.

## Missions

| id | file | depends on |
|---|---|---|
| M1 | `M1-forge-ce4-fuzz.md` | - |
| M2 | `M2-findings-and-fixes.md` | - |
| M3a | `M3a-steps-deposit-request.md` | - |
| M3b | `M3b-steps-stop-epoch.md` | - |
| M3c | `M3c-steps-claims-default.md` | - |
| MV | `MV-verity-ci-mutation.md` | - (Verity repo) |
| M4 | `M4-invariant.md` | M3a, M3b, M3c |
| M5 | `M5-interest-stop.md` | M3a, M3b |
| M6 | `M6-loss.md` | M3b |
| M7 | `M7-recovery.md` | M3c |
| M8 | `M8-apr0.md` | M3b |
| M9 | `M9-claim.md` | M3c, M4 |
| MI | `MI-initialize-progress.md` (PR #21) | M4 part 3 |
