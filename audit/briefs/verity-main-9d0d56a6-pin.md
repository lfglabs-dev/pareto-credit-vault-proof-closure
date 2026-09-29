# Verity pin: main 9d0d56a6 (2026-09-27)

Repin of `lfglabs-dev/verity` from `3e08b8dc` (merge of PR #2441) to the main
head `9d0d56a67e91cba1775cbf7fd709fb117d020ecf` (merge of PR #2455,
2026-09-26T12:25:29Z, tree `a403ca1a`), 64 commits later.

- Toolchain unchanged (`leanprover/lean4:v4.31.0`); Verity's own
  `lake-manifest.json` unchanged, so the transitive packages are the same.
- Closure change: `lakefile.lean` and `lake-manifest.json` rev only (`bfe9266`).
  No Lean proof or generated model edited.
- Upstream range: mostly `solidity_import` lowering and tests (#2445-#2455),
  CI warning hygiene (#2447), error declarations threaded through the denote
  equivalence, and #2438 ("Remove dead, broken and unused code"); none of the
  modules the closure imports was removed.

## Build

Spark clean-clone `lake build ParetoCreditVault` of `bfe9266` (runner pid
3611952, lake pid 3616504, 2026-09-27T09:37:33Z-10:10:43Z): exit 0, 1990 s,
1269 jobs, 17/17 `#check_contract`, 0 `sorry`, 0 errors, 79 axiom lines on
`propext`/`Quot.sound`/`Classical.choice` only. The `Source/Axioms.lean`
report (149 lines, declaration + axiom set) is identical line for line to the
build of `8d5f327` at the previous pin. `build.log` sha256
`8f7cb77af59a59be3805e39c496b17f9a25d6317b5f72343ff0136f14ba87110`; receipt
`audit/receipts/spark-pin-9d0d56a6-bfe9266-build.json`.

Guarantee statuses are unchanged by the repin.
