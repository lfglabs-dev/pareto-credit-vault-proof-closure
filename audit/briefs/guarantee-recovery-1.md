# Mission brief: RECOVERY-1 on the generated model

Goal: prove or falsify RECOVERY-1 on the `verity_contract`-generated model
(`ParetoCreditVault/Audit/Verity/Source/`, Verity pin `6cbcbd51`), with one
Spark build of the full `ParetoCreditVault` library (PID/log/exit receipt) and
no `sorry`/`admit`/`native_decide`/project axiom. Predecessors: PRICE-1,
APR-1, INTEREST-1, APR0-1, LOSS-1; the generated model is unchanged since
`d8789c1`.

## Owner statement (`audit/guarantees.yaml`, RECOVERY-1)

> Requires default, cannot finalize twice. Counts each eligible
> contribution/basis once, establishes reserve/common multiplier, updates
> active NAV/prices. Include active gross backing, applicable interest,
> current normal/APR0 receipts, applicable instant receipts, already reserved
> eligible funds, partially funded instant claims. Exclude old funded claims
> from recovery basis while preserving backing. r=floor(R0*10^18/T), T>0.
> Actual AA/BB basis and rounding/remainder assignment, not independently
> rounding both. Zero/subprecision/par/above-par recovery and waived fees.
> Equal ratio means shared multiplier over defined bases, not identical
> original-deposit percentages.

Domain (client answers 3/4): primary AA-only vaults; BB path modeled and
proved separately; prefunded and programmable-borrower variants excluded.

Independent predicates (`Audit/Spec/Predicates.lean`):
`Spec.OneTimeDefaultFinalization cdoDefaulted finalizedBefore finalizedAfter
externalRecoveryR0 totalBasisT recordedMultiplier` :=
`cdoDefaulted = true ∧ finalizedBefore = false ∧ finalizedAfter = true ∧
 totalBasisT > 0 ∧ recordedMultiplier = externalRecoveryR0 * 1e18 / totalBasisT`;
and `Spec.RecoveryMultiplier externalRecoveryR0 totalBasisT`, defined only for
`totalBasisT > 0` and equal to `some (floor(R0 * 1e18 / T))` there.

## Recovery surface in the pinned source (idle-tranches `54502d16`)

| item | where | generated model |
|---|---|---|
| default gate | `finalizeDefaultRecovery` L666-672: revert `NotAllowed` if `defaultRecoveryFinalized ≠ 0`; else revert unless `cdo.defaulted()` | L981-991 (`finalized` read, then `_cdoDefaulted` only when not finalized) |
| initialize | `_ensureDefaultRecoveryInitialized` L924-935: returns early once `defaultRecoveryInitialized ≠ 0` | L279-308 (early return, no CDO read when initialized) |
| active gross backing | `balanceOf(idleCDO)` (`_balances[idleCDO]`) | `getMapping _balances cdo` (L997) |
| applicable interest | `_defaultActiveInterestBasis` L728-736: `expectedInterest − pendingFees`, then performance fee `* fee / FULL_ALLOC` subtracted (waived when `fee == 0`) | `_defaultActiveInterestBasis` (unbound `IIdleCDOEpochVariant`, G23) |
| BB basis | `_defaultBBBasis` L744-755: `savedBB==0 ∨ activeBasis==0 ⇒ 0`; `savedAA==0 ⇒ activeBasis`; else `activeBalance*savedBB/(savedAA+savedBB) + activeInterest*(FULL_ALLOC−split)/FULL_ALLOC` | `_defaultBBBasis` (G23) |
| pending basis | `defaultPendingClaimBasis` L644-649: `pendingWithdraws + (pendingInstant≠0 ? instantWithdrawClaimsByEpoch[epoch] : 0)` | `defaultPendingClaimBasis` (storage only) |
| prefunded instant | `_defaultPrefundedInstantReserve` L716-723: `pendingInstant==0 ⇒ 0`; else `max(instantClaims[epoch] − pendingInstant, 0)` | `_defaultPrefundedInstantReserve` (storage only) |
| total basis `T` | `activeBasis + pendingBasis`; revert `NotAllowed` if `T == 0` | L999-1006 (`addPanic`, `== 0` guard) |
| reserve `R0` | `_recoveredAmount + prefundedReserve + heldReserve` (`defaultRecoveryReserve`) | L1008-1011 (`addPanic` chain) |
| multiplier `r` | `recoveryPrice = R0 * RECOVERY_FULL / T = floor(R0 * 1e18 / T)` | `mulPanic R0 RECOVERY_FULL`, `divPanic .. T` (L1012-1013) |
| one-time writes | set `defaultRecoveryFinalized=1`, `defaultRecoveryReserve=R0`, `defaultRecoveryPrice=r`, `defaultRecoveryEpoch=epoch` | L1015-1019 |
| active/BB NAV | `activeFinalNAV = floor(activeBasis * r / 1e18)`, `defaultBBNav = floor(BBbasis * r / 1e18)` — the SAME `r` | L1026-1029 |
| reserve accrual lock | `reserveDefaultRecovery` L629-633: revert `NotAllowed` if finalized, else `defaultRecoveryReserve += _amount` | L965-974 |
| exclude old funded | funded claims have already left `pendingWithdraws`/the instant buckets; `defaultPendingClaimBasis` reads only the current pending state (LOSS-1 `pendingWithdraws` haircut) | `pendingWithdraws` slot 211 / instant slots |

Replaying the owner clauses on the pin: `r` is computed ONCE at the total-basis
level (`R0 * 1e18 / T`) and then applied to the AA and BB bases (`* r / 1e18`),
i.e. equal ratio via a shared multiplier, not two independently rounded
percentages. `T == 0` reverts; the guard `defaultRecoveryFinalized ≠ 0` makes
finalization one-time and is checked before any CDO read. Waived fees are the
`fee == 0` branch of `_defaultActiveInterestBasis`. Already-funded claims are
not in the pending/instant buckets read by `defaultPendingClaimBasis`.

## Result 1: independent-domain arithmetic (`Spec/RecoveryArithmetic.lean`)

| name | statement |
|---|---|
| `multiplier_defined_w1` | `RecoveryMultiplier 270 300 = some 9e17` |
| `multiplier_undefined_zero` | `RecoveryMultiplier 5 0 = none` (the `T>0` restriction) |
| `recovery_multiplier_w1` | `floor(270 * 1e18 / 300) = 9e17` |
| `multiplier_zero_recovery` | `R0 = 0 ⇒ r = 0` |
| `multiplier_subprecision` | `R0 < T ⇒ r < 1e18` (`270,300`) |
| `multiplier_par` | `R0 = T ⇒ r = 1e18` (`300,300`) |
| `multiplier_above_par` | `R0 > T ⇒ r > 1e18` (`600,300`) |
| `total_basis_w1` | `500 + 300 = 800` |
| `reserve_amount_w1` | `100 + 30 + 20 = 150` |
| `shared_multiplier_par` | at `r=1e18` both AA(200) and BB(100) bases preserved |
| `shared_multiplier_half` | `r = floor(300*1e18/600) = 5e17`; AA 200→100, BB 100→50 (one `r`) |
| `one_time_finalization_w1` | `Spec.OneTimeDefaultFinalization true false true 270 300 9e17` |

No theorem here claims RECOVERY-1 of the generated model.

## Result 2: generated-model witnesses (`Source/Recovery1.lean`)

| name | statement |
|---|---|
| `slots_of_recovery_surface` | reserve 222, price 223, epoch 224, finalized 225, initialized 231, pending 211, pendingInstant 212, idleCDO 205, epoch# 216 |
| `recovery_full_is_1e18` | `IdleCreditVault.RECOVERY_FULL = 1e18` |
| `one_time_finalization_generated` | `Spec.OneTimeDefaultFinalization true false true 270 300 9e17` |
| `recovery_multiplier_generated` | `RecoveryMultiplier 270 300 = some 9e17` |
| `recovery_multiplier_undefined_generated` | `RecoveryMultiplier 5 0 = none` |
| `finalize_twice_reverts` | generated `finalizeDefaultRecovery` reverts once `defaultRecoveryFinalized=1`, before any CDO read (cannot finalize twice) |
| `reserve_accumulates` | generated `reserveDefaultRecovery(50)` adds to `defaultRecoveryReserve` (100→150) while not finalized |
| `reserve_locked_after_finalize` | generated `reserveDefaultRecovery` reverts once finalized (no post-finalization contribution) |
| `pending_basis_no_instant` | generated `defaultPendingClaimBasis` returns `pendingWithdraws` when `pendingInstant=0` |
| `prefunded_reserve_no_instant` | generated `_defaultPrefundedInstantReserve` returns 0 when `pendingInstant=0` |

Kernel `decide` of the full success path of `finalizeDefaultRecovery`
(`_defaultActiveInterestBasis`, `_defaultBBBasis`, `_cdoDefaulted`) is not in
this slice: those read the CDO through the unbound `IIdleCDOEpochVariant`
views (G23 stub), the LOSS-1 `_stopEpoch` / `_lossActiveBasis` pattern. The
double-finalization guard reverts before any of them, so it is kernel-witnessed
here; the multiplier arithmetic itself is captured on the independent domain.

## Not covered (OPEN obligations)

- Kernel/`simp` evaluation of generated `_defaultActiveInterestBasis`,
  `_defaultBBBasis` and the full `finalizeDefaultRecovery` success path
  (G23 unbound CDO views; `_safeTransferFrom` ERC-20 hop, G14)
- Cash-mode vs minted-interest active backing on the generated compilation
  model; the AA/BB split ratio (`trancheAPRSplitRatio`) inside `_defaultBBBasis`
- Instant-claim basis (`instantWithdrawClaimsByEpoch`, keccak mapping slot; G2)
  in `defaultPendingClaimBasis` / `_defaultPrefundedInstantReserve`
- APR0 open principal inside the pending basis; interaction with the LOSS-1
  loss-adjusted epoch haircut on the same buckets
- Post-finalization claim conservation (CLAIM-1): `_claimDefaultedWithdrawRequest`
  / `_claimDefaultedInstantWithdrawRequest` pay `basis * price / 1e18` once

## Status

RECOVERY-1: OPEN, start fragment machine-checked: independent-domain
multiplier / zero-subprecision-par-above-par / basis-and-reserve-composition /
shared-multiplier lemmas and the `OneTimeDefaultFinalization` instantiation
(`Spec/RecoveryArithmetic.lean`), plus generated-model slot layout,
named-assumption / `RecoveryMultiplier` instantiations and kernel witnesses of
the double-finalization guard, the reserve accrual lock, and the two pure
basis readers on their no-instant branch (`Source/Recovery1.lean`). The full
generated `finalizeDefaultRecovery` success path (`_defaultActiveInterestBasis`
/ `_defaultBBBasis`, G23; ERC-20 hop, G14) remains OPEN.

Spark build 24 at `d1bd2ef` (job `0bd63358`, exit 0, receipt
`audit/receipts/dgx-source-lib-build-d1bd2ef.json`). The independent-domain
`RecoveryArithmetic` theorems are axiom-free; the generated-model slot layout
and `OneTimeDefaultFinalization` / `RecoveryMultiplier` instantiations are
axiom-free; `recovery_full_is_1e18` on `propext`; the reserve/basis kernel
witnesses on `propext`; `finalize_twice_reverts` on `propext` /
`Classical.choice` / `Quot.sound`. No `sorryAx`, no `native_decide`, no
`Lean.ofReduceBool`, no project axiom.

## Build table

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| 23 | `ParetoCreditVault` (first attempt; `one_time_finalization_w1` decided the predicate def) | `65f3819` (RECOVERY-1) | `e2cf9946` | 1 (`RecoveryArithmetic` `Decidable` synthesis over the `OneTimeDefaultFinalization` def; INTEREST-1 build-16 class) | `dgx-source-lib-build-65f3819-failed.json` |
| 24 | `ParetoCreditVault` (full library incl. `Spec/RecoveryArithmetic`, `Source/Recovery1`) | `d1bd2ef` | `0bd63358` | 0 (05:57:56Z-06:38:51Z; 1267 jobs; CDO 236 s, strategy 442 s, epoch variant 1090 s; `Source/Recovery1` 1.0 s; 17/17 `#check_contract`; RecoveryArithmetic axiom-free; kernel witnesses `propext`(/`Classical.choice`/`Quot.sound` for `finalize_twice_reverts`); mission b04d2e08, durable job aedeb7bb, runner pid 2725715) | `dgx-source-lib-build-d1bd2ef.json` |

## M7 results on merged M3c (branch m7/recovery)

`Source/Recovery1Full.lean` lifts the merged success summaries to arbitrary
successful generated calls under `RefinesPareto` and distinct strategy/CDO
and strategy/token addresses. Local wrappers extract missing success gates
and checked arithmetic facts; `Steps/Claims.lean` is unchanged.

Proved: actual CDO default, initially clear finalized flag, impossibility of a
second successful call, nonzero source for nonzero external recovery,
positive total basis, checked recovery-price multiplication, natural-number
floor multiplier, and both independent predicates instantiated with actual
pre/post flags and recorded price. Active NAV and BB NAV use that recorded
price; the BB basis uses the saved NAVs and `trancheAPRSplitRatio`. Zero,
true subprecision (`R0*1e18<T`), below-par, par, and above-par regimes are
covered for successful calls. Above-par gives at least par; integer flooring
can erase a small excess. Waived fees retain positive net interest.

The natural-number total-basis sum contains active gross balance, applicable
interest, and the pending basis once each. The pending basis reads normal
pending withdrawals plus the full current instant bucket only when instant
withdrawals remain pending; prefunding is the positive excess of that bucket
over pending instant withdrawals. Funded/APR0 receipt words in maps 209,
227, 228 and every mapChain-219 offset remain unchanged on finalization.

Channel correction: in this exact generated model, the instant bucket at
slot 229 is read by `getMappingUint` / `readMapUint`, hence `StorageKey.mapUint`.
`mapChain` is a distinct channel used for mapping-struct receipts (such as
APR0 at slot 219). No alias from mapChain-229 to mapUint-229 is assumed or
proved. The requested mapChain instant coverage therefore needs an explicit
model/source channel reconciliation; it is not established by these lemmas.

The natural-number reserve sum also contains external recovery, partial
instant prefunding and the held reserve once each, without wraparound.

`old_funded_receipt_excluded` proves that changing an old-funded normal
receipt does not change pending basis, recovery reserve or recovery price.
These are generated aggregate-bucket statements, not a proof that arbitrary
per-user receipt maps equal those aggregates: that requires a preserved
receipt accounting invariant across the prior episode. No new receipt
consistency assumption is silently introduced. The unrestricted cash-backing
clause is falsified by the witness below. RECOVERY-1 remains OPEN rather than
being marked fully proved. The mapping-channel discrepancy above is disclosed.
All new theorems have #print axioms entries in AxiomsTrack/Recovery.lean and
use only propext, Classical.choice and Quot.sound.

## M7 finding: arbitrary-state incoming cash overflow

`Recovery1Full.BackingOverflowWitness.generated_backing_overflow` kernel-checks
the entire generated finalizeDefaultRecovery path under the faithful Pareto
context. Initial active basis is one, interest and pending basis are zero,
external recovery is one, and there is a preserved postDefaultRequests receipt
of one. Underlying cash at the strategy is MAX_UINT256 and the recovery source
has one token with unlimited allowance. Finalization succeeds, records the par
multiplier, returns BB NAV zero, and leaves the receipt at one while cash wraps
to zero. `before_cash_and_receipt` checks the initial cash, receipt and wiring.

The pinned OpenZeppelin ERC20 `_transfer` uses unchecked recipient addition
and relies on the global sum-of-balances/totalSupply invariant to prevent this
case. That token reachability invariant is absent from the all-state wiring
hypotheses. This is an admissibility finding, not a reachable-token exploit.
No unconditional old-funded cash-backing theorem is claimed.

Forge replay: `tests/solidity/M7RecoveryBackingOverflow.t.sol`, command
`forge test --match-contract M7RecoveryBackingOverflowTest` on Spark: one passed,
zero failed. It uses the pinned vault through its proxy, faithful zero-interest
CDO views, and the pinned underlying ERC20; vm.store explicitly injects the
inconsistent token balance. The test does not claim to reach it by public calls.

## M7 full-library build receipt

Spark `lake exe cache get` and full `lake build ParetoCreditVault` at proof
commit `fa20016ae89432b81753e3a69f5e4d4d87c91353` both exited zero.
The full command completed with 1372 jobs in 4 seconds using the warm build
artifacts after an initial full-library build completed in 401 seconds.
Receipt: `audit/receipts/mission-M7-fa20016-build.json`. All 21 M7 axiom
outputs are embedded; zero error lines and zero sorry warnings. The receipt
records the exact log SHA-256. Build logs are retained on Spark, not committed.

## Public price composition and channel witness

`public_finalization_prices` composes only the merged M3c summaries for
`finalizeDefault`, recovery accounting and forced AA/BB accounting. It exposes
the actual public-entry NAV and price writes together with the strategy BB NAV
computed from its common recovery price. It uses existing `CdoInv` and
`CdoWired` hypotheses and faithfully retains the forced-zero AA price branch.

`instant_channel_separation` kernel-checks the discrepancy in the requested
channel: a mapChain-229 bucket of two with pending instant withdrawals gives
zero generated pending basis when mapUint-229 is zero. The task's mapChain
spelling cannot be proved as an alias. This is a model-channel finding, not a
claim that source Solidity ignores its actual uint-keyed instant mapping.

Final M7 full-library verification after public-price composition:
`ff1e0b6a96ca8ba7291fe8f7a5677d607335debc`, exit 0, 1372 jobs, 12 seconds
(warm artifacts); `lake exe cache get` also exit 0. Receipt
`audit/receipts/mission-M7-ff1e0b6-build.json` supersedes the earlier receipt
for the final proof set and embeds all 23 Recovery axiom outputs. No errors
or sorry warnings; only propext, Classical.choice and Quot.sound.
