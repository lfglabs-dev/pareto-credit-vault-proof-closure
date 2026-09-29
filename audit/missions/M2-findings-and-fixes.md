# M2: Client findings document and fix candidates

Track: Findings. Branch `m2/findings`. No Lean changes except, optionally,
`AxiomsTrack/Findings.lean`.

## Deliverable
1. `audit/FINDINGS.md`, client-facing, one section per finding: CE-1
   (management fee accrual lowers saved AA price), CE-4 (mid-epoch deposit
   breaks A-P1, forced accounting lowers `priceAA`; rounding variant and the
   1-10 bp junior-adjustment variant), CE-APR-1 (APR setters move the APR of
   a running epoch), CE-INTEREST-2 (`_stopEpoch` interest override on a
   fixed-APR vault, guard reads the NEXT epoch's `_newApr`). For each: source
   lines, impact in plain words, severity with justification, Lean
   declaration names (from `Source/Price1.lean`, `Source/Apr1.lean`, the
   briefs) and Forge replay test names, recommended fix.
2. Fix candidates as minimal Solidity patches in
   `tests/solidity/fixes/<finding>.patch` against the vendored `54502d1`
   source, and Forge tests `tests/solidity/fixes/<Finding>Fixed.t.sol`
   that apply the same scenario to a patched copy and show the
   counterexample disappears while the normal behaviour is unchanged.
   Fixes to evaluate: CE-APR-1 `require(!isEpochRunning)` on every setter
   feeding the running epoch (`setApr`, `setAprs`, `setAprsWithBuffer`, and
   any strategy setter read during the epoch; list them); CE-INTEREST-2 guard
   on the APR of the epoch being closed; CE-4 credit `lastNAVAA/BB`
   consistently with the minted shares in `depositDuringEpoch`; CE-1 is
   likely intended: propose the restated property instead of a fix.
3. Do not modify the vendored source used by the existing tests.
4. Run all Forge tests; commit the log.
