# Source-faithfulness review of the `verity_contract` translation (updated 2026-11-12 for PR #112 / `2ac4eab34d`)

Function-by-function comparison of the pinned Solidity (`2ac4eab34d` on `Idle-Labs/idle-tranches` PR #112, updated from `440fe500bf` and `54502d1`)
against `ParetoCreditVault/Audit/Verity/Source/`, one per in-scope
contract, checking: function coverage, branch order / polarity /
short-circuit order, revert conditions and error types, storage reads/writes
and their order relative to external calls, arithmetic (checked vs unchecked,
rounding, operand order, constants), cached locals, storage slot layout
(solc 0.8.10, C3 linearization). Accepted deviations of `audit/VERITY-GAPS.md`
were excluded.

PR #112 (`54502d1..2ac4eab34d`) updates translated 1-to-1 into `Source/{Cdo,Strategy}`:
- `IdleCDOStorage`: append-only `uint256 public pendingManagementFees;` at physical slot `243`.
- `IdleCDOCreditVault`: `_accrueManagementFee` epoch-0 waiver (`epochNumber() == 0`) and `pendingManagementFees` accumulation; 5-parameter `_virtualPriceAux` pro-rata `AA`/`BB` management-fee split (`bbFee = _managementFees * bbNav / _lastNAV`, `bbMaxLoss = bbNav - bbFee`, `_lastTrancheNAV == 0` guard); exact `lastNAV * ONE_TRANCHE_TOKEN` share conversion in `_mintShares` and `_trancheToUnderlyings`; default check `((_lastNAVBB != 0 && lastNAVBB == 0) || (_lastNAV != 0 && nav == 0))`; `_projectedTrancheNAV` replacing `_netGainAfterFees`.
- `IdleCDOEpochVariant`: `_stopEpoch` clears `pendingManagementFees = 0`, enforces zero-interest settlement (`expectedEpochInterest = _pendingWithdrawFees`, skipping `_updateAccounting` and performance-fee minting) when `_lossAmount != 0`, and sets `isEpochRunning = false` before `_setScaledApr(_newApr)`; `depositDuringEpoch` uses `_projectedTrancheNAV`; `writeOffDeposit` prorates `interest` against `expectedInterest - feeFloor` over `lastNAVAA + lastNAVBB + unclaimedFees - openingUnclaimedFees` and clamps `expectedEpochInterest` at `feeFloor`; `maxWithdrawable` deducts pro-rata accrued management fees.
- `IdleCreditVault`: public `setApr` is replaced by `internal` `_setApr` (`L224-236`), called only by `setAprs` and `setAprsWithBuffer` after updating `unscaledApr`, and checks `if (_cdo != address(0) && msg.sender != _cdo && IIdleCDOEpochVariant(_cdo).isEpochRunning()) revert NotAllowed()`.

| contract | behavioral findings | cosmetic findings | action |
|----------|--------------------|-------------------|--------|
| `IdleCDOCreditVault` (+ storage, GuardedLaunch, OZ parents) | none | `Initializable._disableInitializers`/`_isInitializing` untranslated and not named in the header | header note added |
| `IdleCDOEpochVariant` | none | `_checkOnlyOwnerOrManager` read `manager()` unconditionally (Sol L94 short-circuits); `_stopEpoch` read `_pendingInstant()` before the `isEpochRunning`/`epochEndDate` disjuncts (Sol L338-351); `depositDuringEpoch` cached `epochEndDate` where Sol L692 re-reads it | all three rewritten to the Solidity evaluation order (nested `if`, fresh read) |
| `IdleCreditVault` (+ OZ parents) | none | `cdo.defaulted()` read eagerly at Sol L929 (`_ensureDefaultRecoveryInitialized`) and L665 (`finalizeDefaultRecovery`) where Solidity short-circuits; same `Initializable` note | both rewritten as nested `if`; header note added |

Slot layouts were recomputed independently for both chains and agree with the
Lean declarations (CDO chain 0/51/101/151/201-202/203-243 including append-only `pendingManagementFees` at slot 243, packed members at
logical slots 1000001, 1211020-1211023, 1232001; strategy chain
0/51/101-103/151/201-231, packed member at 1225001).

The short-circuit rewrites matter only when the skipped external view itself
reverts (a different revert payload); they do not change any state write. They
were applied anyway because the brief requires reads and branch order to match
the Solidity one-to-one.
