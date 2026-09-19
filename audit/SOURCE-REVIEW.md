# Source-faithfulness review of the `verity_contract` translation (2026-09-19)

Three independent function-by-function comparisons of the pinned Solidity
(`54502d1`) against `ParetoCreditVault/Audit/Verity/Source/`, one per in-scope
contract, checking: function coverage, branch order / polarity /
short-circuit order, revert conditions and error types, storage reads/writes
and their order relative to external calls, arithmetic (checked vs unchecked,
rounding, operand order, constants), cached locals, storage slot layout
(solc 0.8.10, C3 linearization). Accepted deviations of `audit/VERITY-GAPS.md`
were excluded.

| contract | behavioral findings | cosmetic findings | action |
|----------|--------------------|-------------------|--------|
| `IdleCDOCreditVault` (+ storage, GuardedLaunch, OZ parents) | none | `Initializable._disableInitializers`/`_isInitializing` untranslated and not named in the header | header note added |
| `IdleCDOEpochVariant` | none | `_checkOnlyOwnerOrManager` read `manager()` unconditionally (Sol L94 short-circuits); `_stopEpoch` read `_pendingInstant()` before the `isEpochRunning`/`epochEndDate` disjuncts (Sol L338-351); `depositDuringEpoch` cached `epochEndDate` where Sol L692 re-reads it | all three rewritten to the Solidity evaluation order (nested `if`, fresh read) |
| `IdleCreditVault` (+ OZ parents) | none | `cdo.defaulted()` read eagerly at Sol L930 (`_ensureDefaultRecoveryInitialized`) and L666 (`finalizeDefaultRecovery`) where Solidity short-circuits; same `Initializable` note | both rewritten as nested `if`; header note added |

Slot layouts were recomputed independently for both chains and agree with the
Lean declarations (CDO chain 0/51/101/151/201-202/203-242, packed members at
logical slots 1000001, 1211020-1211023, 1232001; strategy chain
0/51/101-103/151/201-231, packed member at 1225001).

The short-circuit rewrites matter only when the skipped external view itself
reverts (a different revert payload); they do not change any state write. They
were applied anyway because the brief requires reads and branch order to match
the Solidity one-to-one.
