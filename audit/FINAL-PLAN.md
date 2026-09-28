# Final closure plan (2026-09-28 → 2026-10-12)

Branch `final/full-closure`. Source stays idle-tranches `54502d1`. Verity pin moves to include the
gap fixes below. Done = clean-clone Spark build, 0 `sorry`, `#print axioms` = propext /
Classical.choice / Quot.sound only, every property PROVED in `guarantees.yaml`, AA and BB.

## Verity prerequisites
| id | fix | why |
|----|-----|-----|
| V1 (G2 residual) | hashed nested/struct mappings in a symbolic channel (no `solidityMappingSlot_injective`) | APR0-1, CLAIM-1, LOSS-1 read `apr0Users`, `withdrawsRequestsByEpoch`, `instantWithdrawsRequestsByEpoch` |
| V2 (G27) | typed calls dispatch at the runtime target (same-callee multi-binding) + mutable deferred links | real `IdleCDOTranche.mint/burn/totalSupply` (A-P1, PRICE-1, LOSS-1, CLAIM-1, RECOVERY-1) |

## Proof architecture
1. **Step summaries** (`Source/Steps/<Contract>/<fn>.lean`): for every public entry point, a
   success-characterization theorem: `fn.run s = success v s'` ⇒ explicit post-values of the
   accounting slots/channels read by any property, plus a frame lemma for the rest. Reverts roll
   back (`Contract.run`). Summaries are stated for an arbitrary `ExecutableCallContext` refining
   `paretoCtx` (deployment wiring hypotheses explicit: distinct addresses, bindings).
2. **Deployment invariant** `Inv s` (`Source/Invariant.lean`): wiring (tranche/strategy/token
   addresses, minter = CDO, strategy.idleCDO = CDO), A-P3 (fee ≤ FULL_ALLOC via `setFeeParams`),
   A-P1 (saved price × supply ≤ saved NAV × 1e18, both tranches), accounting identities
   (pendingWithdraws / pendingInstantWithdraws = Σ receipts, reserve ≤ strategy balance, …).
   `Inv` holds after initialization and is preserved by every step summary.
3. **A-P2** reduced to the environment assumption E-ERC20: the underlying and strategy tokens
   are the modeled standard ERC-20 bodies and only the vault contracts move vault balances.
   Proved: every CDO/strategy entry point other than registered loss / default keeps
   observed NAV ≥ checkpoint (+ accrued fee). Fallback: named assumption + forge invariant fuzz.
4. **Properties** from summaries + `Inv`, AA and BB:
   PRICE-1 (revised), INTEREST-1, INTEREST-2, APR0-1, LOSS-1 (non-default), RECOVERY-1, CLAIM-1.
5. **Findings**: Lean CE on generated code + forge replay (F1 fee drop, F2 APR setters, F3 override).

## Order
D1-2 Verity V1/V2 PRs + wiring/invariant skeleton · D2-5 step summaries + `Inv` ·
D4-7 PRICE-1, LOSS-1 · D6-9 INTEREST-1/2 · D7-11 RECOVERY-1, CLAIM-1, APR0-1 ·
D12 findings/registry · D13-14 clean-clone Spark build + receipts.
Cut order if late: APR0-1 → CLAIM-1 sequences → BB corner cases.
