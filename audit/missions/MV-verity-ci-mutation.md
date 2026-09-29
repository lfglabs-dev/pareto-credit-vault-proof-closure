# MV: Verity CI mutation positive control

Repo `lfglabs-dev/verity`, branch `fix/ci-denote-panic-selector`, PR against
`main`.

The CI step "Check Solidity slice imports and mutation regressions" fails on
main (`HARNESS ERROR: mutation positive control failed:
denote-panic-selector`, run 36517887598, command
`scripts/check_solidity_differential.sh --mutations --mutant
denote-panic-selector`). Because the `build` job fails, the Foundry and
compiler-audit jobs are skipped on every PR. Find the root cause (the mutant
no longer being detected, or the harness), fix it without weakening the
mutation check (a positive control must still fail when the mutant is
applied), and show the step passing in CI. Also review open PR #2461 (mutant
build-copy release) for interaction with your fix and mention it in your PR.
Do not merge.
