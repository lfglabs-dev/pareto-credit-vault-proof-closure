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
| exclude old funded | the generated successful recovery formula reads pending aggregate 211 and current instant mapUint 229 only; funded normal aggregate 209, per-user epoch receipts mapChain 226, and noncurrent instant buckets do not enter T or R0 | revised `Recovery1Full.old_funded_receipt_excluded`; prior receipt accounting/reachability is not inferred |

Replaying the owner clauses on the pin: `r` is computed ONCE at the total-basis
level (`R0 * 1e18 / T`) and then applied to the AA and BB bases (`* r / 1e18`),
i.e. equal ratio via a shared multiplier, not two independently rounded
percentages. `T == 0` reverts; the guard `defaultRecoveryFinalized ≠ 0` makes
finalization one-time and is checked before any CDO read. The helper's
`fee == 0` branch is separate from the public CDO fee waiver: the latter
sets fee 227, managementFee 241 and unclaimedFees 225 to zero after recovery,
before forced accounting. Revised generated-step statements and their
non-vacuity witnesses are listed in the controller-review table below.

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
can erase a small excess. `active_interest_fee_waived` is only a conditional
calculator lemma; the generated CDO fee writes are covered separately by
`public_finalization_fee_waiver`.

The natural-number total-basis sum contains active gross balance, applicable
interest, and the pending basis once each. The pending basis reads normal
pending withdrawals plus the full current instant bucket only when instant
withdrawals remain pending; prefunding is the positive excess of that bucket
over pending instant withdrawals. Funded normal aggregate 209 and post-default map 227 remain unchanged;
normal/instant per-user mapChain 226/228 receipts are preserved for every
epoch, as is every mapChain-219 APR0 offset. The proof uses those generated
channels rather than treating map 228 as an equivalent channel.

Channel note: in this generated model the current-epoch instant bucket read by finalization (`instantWithdrawClaimsByEpoch`) lives on the mapUint-229 channel, and every generated reader and writer uses that channel; the per-user historical words 226/228 live on `mapChain [user, epoch]` and are covered for every epoch by `successful_preserves_claim_receipts`.

Fee-basis note: the strategy computes the active interest basis while the CDO `fee` is still nonzero (Solidity EpochVariant L199 runs before the waiver at L202-204, and IdleCreditVault L735 applies the fee), so the recovery basis is net of fees; the waiver only zeroes the CDO fee words afterwards (`public_finalization_fee_waiver`).

The natural-number reserve sum also contains external recovery, partial
instant prefunding and the held reserve once each, without wraparound.

`old_funded_receipt_excluded` now starts from successful generated
`finalizeDefaultRecovery`. It exposes the recorded recovery price from the
current aggregate basis and the reserve from external recovery, current
instant prefunding and the held reserve. It also preserves funded normal
aggregate 209, epoch receipt mapChain 226, instant receipt mapChain 228 and
old mapUint 229 buckets. These formulas do not read the old funded fields.
No assertion equates arbitrary per-user maps with the pending aggregates or
establishes an episode invariant from initialization.

## M7 obstruction: inconsistent token state

`Recovery1Full.TokenConsistencyStress.generated_cash_wrap_in_inconsistent_state`
is a kernel witness on the entire generated path. It has active basis one,
zero interest/pending basis, external recovery one, and an old funded normal
aggregate 209 and epoch receipt 226 of one (epoch one, current epoch two).
Strategy token cash is MAX_UINT256, source cash is one and allowance is
unlimited; finalization succeeds at par while cash wraps to zero. This
violates A-TOK-1's full-domain balance/supply consistency, so it is recorded
as an obstruction to an unrestricted arbitrary-state proof, not a
RECOVERY-1 counterexample under the selected token assumption.

The source ERC20 uses unchecked recipient addition. The corrected backing
preservation proof uses A-TOK-1, the token-consistency component of the named
A-DEPLOY-1 candidate from M4-3. Its local statement repeats M4-3 exactly:
the natural-number sum of all balances over Fin (2^160) is at most the token's
contract-slot totalSupply, which is below 2^256. The generated balance
summary and successful source-availability extraction then rule out incoming
cash overflow. This does not prove establishment or inductive preservation
of A-DEPLOY-1; those remain M4 obligations.

Forge replay: `tests/solidity/M7RecoveryBackingOverflow.t.sol`, command
`forge test --match-contract M7RecoveryBackingOverflowTest` on Spark: one passed,
zero failed in the predecessor run. It uses the pinned vault through its
proxy, faithful zero-interest CDO views, and **MockERC20**; vm.store injects
inconsistent token cash. It does not establish public-call reachability and
does not execute the pinned OpenZeppelin underlying implementation.

## M7 full-library build receipt

Spark `lake exe cache get` and full `lake build ParetoCreditVault` at proof
commit `fa20016ae89432b81753e3a69f5e4d4d87c91353` both exited zero.
The full command completed with 1372 jobs in 4 seconds using the warm build
artifacts after an initial full-library build completed in 401 seconds.
Receipt: `audit/receipts/mission-M7-fa20016-build.json` (historical, superseded by the d866f10 receipt; file removed). All 21 M7 axiom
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
`audit/receipts/mission-M7-ff1e0b6-build.json` (historical, superseded; file removed) supersedes the earlier receipt
for the final proof set and embeds all 23 Recovery axiom outputs. No errors
or sorry warnings; only propext, Classical.choice and Quot.sound.


## Controller review closure (2026-09-30)

All six requested corrections are covered by generated-step theorems or
corrected documentation. These statements preserve the owner statement and
retain successful execution, faithful links and the named state hypotheses.

| item | result | generated-step evidence |
|---|---|---|
| 1: old funded claims excluded | PROVED | `old_funded_receipt_excluded` states the actual recorded price from the active/current pending basis and the reserve from external recovery/current prefunding/held reserve; neither formula reads funded normal aggregate 209, receipt mapChain 226, or noncurrent mapUint 229. These old fields are preserved. |
| 2: public CDO fee waiver and gross backing | PROVED | `public_finalization_fee_waiver` gives post-step fee 227, managementFee 241 and unclaimedFees 225 equal to zero. `public_finalization_prices` exposes zero fee words at the accounting seed, whose backing is the gross strategy-token map-101 `balanceOf(CDO)`; it does not subtract unclaimed fees. |
| 3: AA remainder before forced accounting | PROVED | `public_finalization_prices` states seed lastNAVAA = gross strategy-token `balanceOf(CDO)` minus returned BB NAV, and retains the actual later forced-accounting NAV/price equations. AA is the subtraction remainder, not a second independent basis division. |
| 4: old funded cash backing | PROVED under A-TOK-1 | `successful_cash_backing` says strategy underlying cash never decreases; `successful_funded_backing_preserved` preserves every initially covered funded cash budget. A-TOK-1 is the full-address token-consistency component of the named A-DEPLOY-1 candidate. The inconsistent-token overflow witness is an obstruction note. The Forge replay uses MockERC20. |
| 5: per-user epoch receipts | PROVED | `successful_preserves_claim_receipts` frames mapChain 228 and 226 at `[user.toNat, epoch.val]`, offset zero, for every user and every Uint256 epoch. |
| 6: brief/PR scope | CORRECTED | Exclusion is now a generated-success formula/frame theorem; public fee writes are distinguished from the conditional `active_interest_fee_waived` calculator fact. |

`FundedWitness.generated_success` kernel-checks a one-word external recovery
with an old funded normal entitlement of one in aggregate 209 and receipt 226
(epoch one, current epoch two). `FundedWitness.token_consistent` proves the
full token balance sum is two, covered by actual totalSupply two.
`FundedWitness.composition_nonvacuous` provides all strategy-composition
hypotheses together, including positive initially backed funded budget one.
`public_composition_nonvacuous` reuses the merged kernel witness for generated
public `finalizeDefault` with its actual CDO invariant and wiring; it covers
both public compositions. No successful-path assumption is vacuous.

The new backing proof composes the merged generated balance summary and
extracts only the missing source-availability guard from generated success.
The other new compositions use the merged recovery and CDO accounting
summaries. `Steps/Claims.lean` and generated contracts are unchanged.

RECOVERY-1 remains OPEN for independent acceptance. MISSING: establishing
and preserving A-DEPLOY-1 from initialization, and proving episode receipt
accounting that identifies per-user eligible receipts with the aggregate
pending buckets. No such reachability or aggregate-ledger claim follows
from these review fixes. The earlier mapUint/mapChain instant-channel
obstruction remains disclosed above.


Full controller-review verification: proof commit `d866f108f1cda54d09312ecbfe63a75f80b667aa`,
Spark `lake exe cache get` exit 0 and `lake build ParetoCreditVault` exit 0,
1431 jobs in 87.429 seconds with warm build artifacts. Receipt
`audit/receipts/mission-M7-d866f10-build.json` supersedes the predecessor
receipt for this proof set. It embeds all 33 Recovery `#print axioms`
reports and the exact log SHA-256; every new theorem is tracked, only
propext/Classical.choice/Quot.sound appear, and error/sorry lists are empty.
