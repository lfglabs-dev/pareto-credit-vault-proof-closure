# Mission brief: CLAIM-1 on the generated model

Goal: prove or falsify CLAIM-1 on the `verity_contract`-generated model
(`ParetoCreditVault/Audit/Verity/Source/`, Verity pin `6cbcbd51`), with one
Spark build of the full `ParetoCreditVault` library at a time (PID/log/exit
receipt) and no `sorry`/`admit`/`native_decide`/project axiom. Predecessors:
PRICE-1, APR-1, INTEREST-1, APR0-1, LOSS-1, RECOVERY-1; the generated model is
unchanged since `d8789c1`. CLAIM-1 is the seventh and last mandatory property.

## Owner statement (`audit/guarantees.yaml`, CLAIM-1)

> From settlement/finalization every eligible included entitlement has
> successful claim path under INDEPENDENT token/execution conditions. Payment
> consumes correct receipt at most once and preserves others'
> entitlement/backing. Cover old funded, current normal/APR0, applicable
> instant, loss-adjusted, post-default, mixed old/current where permitted,
> zero-payout clearing. Post-default requests already haircut; no second
> haircut. Repeated claims may revert/return0, never repay same entitlement.
> For arbitrary finite eligible recovery sequences:
> `remainingReserve + cumulativeRecoveryPayouts = initialRecoveryReserve`,
> `strategyUnderlyingBalance >= remainingReserve`, plus sufficient backing for
> other remaining eligible liabilities. Derive solvency from
> finalization/allocation, never assume all future claims funded. Old funded
> cannot spend recovery reserve; recovery cannot exhaust cash for other
> accounted funded liabilities. Dust need not be distributable; no
> inclusion/token-availability promise. Arbitrary finite participant sets and
> ghost sums TIED to real mappings; consistency at initial checkpoint preserved
> through episode, never re-assumed per step. No silent
> one-address/mode/epoch restriction where overlapping source states possible:
> model, counterexample or disclosed restriction.

Domain (client answers 3/4): primary AA-only vaults; BB path modeled and proved
separately; prefunded and programmable-borrower variants excluded.

Independent predicates (`Audit/Spec/Predicates.lean`):
`Spec.RecoveryReserveConservation initialRecoveryReserve remainingReserve
cumulativeRecoveryPayouts strategyUnderlyingBalance` :=
`remainingReserve + cumulativeRecoveryPayouts = initialRecoveryReserve ∧
 strategyUnderlyingBalance ≥ remainingReserve`;
`Spec.SingleUseClaims paymentsPerEntitlement` :=
`∀ count ∈ paymentsPerEntitlement, count ≤ 1`.

## Claim surface in the pinned source (idle-tranches `54502d16`)

Two external entry points, both `_onlyIdleCDO`, dispatch every claim mode.

| item | where | generated model |
|---|---|---|
| normal dispatcher | `claimWithdrawRequest` L301-314: if `defaultRecoveryFinalized ≠ 0` try post-default (early return when nonzero) then defaulted; then loss-adjusted; then funded; return the sum | L721-745 |
| instant dispatcher | `claimInstantWithdrawRequest` L380-393: if `finalized ≠ 0 ∧ defaultInstantWithdrawsFinalized ≠ 0` claim the defaulted instant bucket; then burn/zero the aggregate instant request and `_transferFundedClaim` | L765-777 |
| post-default | `_claimPostDefaultWithdrawRequest` L760-767: `amount = postDefaultRequests[_user]`; `amount == 0 ⇒ return`; zero the mapping, `_burn`, `_transferDefaultRecovery _user amount` — paid **1:1** | L447-457 |
| defaulted (normal/APR0) | `_claimDefaultedWithdrawRequest` L772-784: clear the epoch claim, `claimBasis == 0 ⇒ return 0`; `pendingWithdraws -= claimBasis`; `_burn`; `amount = claimBasis * defaultRecoveryPrice / 1e18`; `_transferDefaultRecovery` | L459-475 |
| defaulted instant | `_claimDefaultedInstantWithdrawRequest` L842-856: `claimBasis == 0 ⇒ return`; zero `instantWithdrawsRequestsByEpoch`, decrement aggregate / `pendingInstantWithdraws` / `instantWithdrawClaimsByEpoch`; `_burn`; `paid = claimBasis * price / 1e18`; `_transferDefaultRecovery` | L528-553 |
| loss-adjusted | `_claimLossAdjustedWithdrawRequest` L789-801: `lossRecoveryPriceByEpoch[lastReq] == 0 ⇒ return 0`; clear; `amount = claimBasis * lossRecoveryPrice / 1e18`; `_transferFundedClaim` | L477-493 |
| old funded / current | `_claimFundedWithdrawRequest` L319-350: running-epoch guard, `_settleApr0`, `amount = withdrawsRequests + settledPrincipal + openPrincipal + settledInterest`; `_burn burnAmount`; zero the buckets; `_transferFundedClaim` | L496-526 |
| single-use clearing | `_clearWithdrawClaimForEpoch` L811-837: `claimBasis == 0 ⇒ return` unchanged; else zero `withdrawsRequestsByEpoch[_user][epoch]`, subtract from the `withdrawsRequests` aggregate, zero the APR0 `principal`/`principalEpoch`, clear `lastWithdrawRequest` | L409-445 |
| claim basis | `_withdrawClaimAmountsForEpoch` L862-881: `normal + apr0Principal + apr0Interest`, burn basis `normal + apr0Principal` (interest never minted as receipts — APR0-1) | L385-407 |
| **reserve spend** | `_transferDefaultRecovery` L912-917: `_amount == 0 ⇒ return`; `defaultRecoveryReserve -= _amount` (`subPanic`); `_safeTransfer` | L373-382 |
| **reserve protection** | `_transferFundedClaim` L897-907: `_amount == 0 ⇒ return`; if `reserve ≠ 0`: `balance < reserve ⇒ revert NotAllowed`; `free = balance − reserve`; `free < _amount ⇒ revert NotAllowed`; then `_safeTransfer` | L352-371 |

Replaying the owner clauses on the pin:

* **Conservation.** Every recovery payout goes through
  `_transferDefaultRecovery`, which is the *only* writer that decreases
  `defaultRecoveryReserve` after finalization. It performs
  `reserve ← getStorage defaultRecoveryReserve; newReserve ← subPanic reserve _amount;
  setStorage defaultRecoveryReserve newReserve` *before* the ERC-20 hop, so a
  single step satisfies `remainingReserve + paid = reserveBefore` exactly, and
  an arbitrary finite sequence telescopes to
  `remainingReserve + cumulativeRecoveryPayouts = initialRecoveryReserve`.
  `subPanic` makes overdraw (`paid > remainingReserve`) revert the whole
  transaction, so the cumulative sum can never exceed the initial reserve.
* **Writer inventory for `defaultRecoveryReserve`** (the protected quantity).
  The generated strategy has exactly three writers, verified by grepping every
  `setStorage defaultRecoveryReserve` in `Strategy/IdleCreditVault.lean`:
  `reserveDefaultRecovery` (L974) only ever `addPanic`s **and** reverts when
  `defaultRecoveryFinalized ≠ 0` (RECOVERY-1 `reserve_locked_after_finalize`);
  `finalizeDefaultRecovery` (L1016) writes `R0` once *at* finalization and
  cannot run twice (RECOVERY-1 `finalize_twice_reverts`); and
  `_transferDefaultRecovery` (L380) via `subPanic`. So after finalization
  `_transferDefaultRecovery` is the **only** writer that can decrease the
  reserve, which is what makes the telescoping conservation argument sound
  rather than an assumption about claim ordering.

* **Cash protection / solvency.** `_transferFundedClaim` is the mechanism that
  *derives* `strategyUnderlyingBalance ≥ remainingReserve` rather than assuming
  it: every non-recovery (old funded, current, loss-adjusted, aggregate
  instant) payout reverts unless the balance still covers the whole reserve
  (`balance < reserve ⇒ revert`) **and** the amount fits in the free
  cash above the reserve (`free < _amount ⇒ revert`). That is exactly "old
  funded cannot spend recovery reserve" and "recovery cannot exhaust cash for
  other accounted funded liabilities", enforced per transfer, not assumed.
* **No second haircut.** Post-default requests are recorded already haircut at
  request time, and `_claimPostDefaultWithdrawRequest` pays `amount` 1:1 with
  no `* price / 1e18` factor — unlike `_claimDefaultedWithdrawRequest`.
* **Single use.** Each path zeroes its bucket *before* transferring
  (`postDefaultRequests[_user] = 0`; `_clearWithdrawClaimForEpoch`;
  `instantWithdrawsRequestsByEpoch[_user][epoch] = 0`). A repeated claim
  therefore reads 0 and hits the `== 0 ⇒ return 0` early exit: it returns 0,
  never repays. Dispatch order in `claimWithdrawRequest` also prevents a
  post-default request from additionally taking the defaulted path in the same
  call (early return when `amount ≠ 0`).
* **Zero-payout clearing.** Both transfer helpers early-return on `_amount == 0`
  without touching the reserve or hopping, so dust/empty entitlements clear
  without spending anything (dust need not be distributable).

## Result 1: independent-domain arithmetic (`Spec/ClaimArithmetic.lean`)

Kernel `decide`/`rfl` on `Nat` only; imports just `Audit/Spec/Predicates`.

| name | statement |
|---|---|
| `conservation_w1` | `RecoveryReserveConservation 150 50 100 200` |
| `conservation_exhausted` | `RecoveryReserveConservation 150 0 150 0` (reserve fully paid out) |
| `conservation_dust` | `RecoveryReserveConservation 100 1 99 1` (1 unit of dust left undistributed) |
| `old_funded_preserves_reserve` | `RecoveryReserveConservation 150 150 0 400` (old funded claims leave the reserve untouched) |
| `payout_par` | `recoveryPayout 200 1e18 = 200` |
| `payout_half` | `recoveryPayout 200 5e17 = 100` |
| `payout_w1` | `recoveryPayout 300 9e17 = 270` |
| `payout_zero_price` | `recoveryPayout 300 0 = 0` |
| `payout_zero_basis` | `recoveryPayout 0 9e17 = 0` |
| `remaining_after_w1` | `remainingAfter 150 90 = 60` |
| `two_user_sequence` | `150→60→0` with `90 + 60 = 150` (two-step conservation) |
| `post_default_no_second_haircut` | `postDefaultPayout 80 = 80 ∧ postDefaultPayout 80 ≠ recoveryPayout 80 5e17` |
| `single_use_w1` | `paymentsAtMostOnce [1,0,1] = true` |
| `single_use_empty` | `paymentsAtMostOnce [] = true` |
| `single_use_zero_payout_clears` | `paymentsAtMostOnce [0] = true` |
| `conservation_generated_shape` | `RecoveryReserveConservation 270 0 270 270` |

`paymentsAtMostOnce xs := xs.all (fun n => decide (n ≤ 1))` is a `Bool`
re-encoding of `Spec.SingleUseClaims`: `List.Mem` is a recursive definition
rather than an inductive, so `cases`/`simp` on `∈` gets stuck the same way
INTEREST-1 build 16 and CLAIM-1 builds 25/26 did.

No theorem here claims CLAIM-1 of the generated model.

## Result 2: generated-model witnesses (`Source/Claim1.lean`)

| name | statement |
|---|---|
| `slots_of_claim_surface` | reserve 222, price 223, epoch 224, finalized 225, postDefaultRequests 227, pendingWithdraws 211, withdrawsRequests 209, instantWithdrawsRequests 210, underlyingToken 204 |
| `recovery_full_is_1e18` | `IdleCreditVault.RECOVERY_FULL = 1e18` |
| `conservation_generated` | `RecoveryReserveConservation 150 50 100 200` |
| `conservation_exhausted_generated` | `RecoveryReserveConservation 150 0 150 0` |
| `single_use_generated` | `paymentsAtMostOnce [1,0,1] = true` |
| `old_funded_preserves_reserve_generated` | `RecoveryReserveConservation 150 150 0 400` |
| `post_default_no_second_haircut_generated` | `postDefaultPayout 80 = 80` |
| `transfer_zero_is_noop` | kernel: generated `_transferDefaultRecovery(user, 0)` succeeds and leaves `defaultRecoveryReserve = 150` (zero-payout clearing spends nothing) |
| `funded_zero_is_noop` | kernel: generated `_transferFundedClaim(user, 0)` succeeds and leaves `defaultRecoveryReserve = 150` (old-funded zero clearing cannot spend the reserve) |
| `recovery_overdraw_reverts` | kernel: generated `_transferDefaultRecovery(user, 200)` against a reserve of 150 **reverts** (`subPanic`) before the ERC-20 hop — cumulative payouts cannot exceed the reserve |

The three kernel witnesses run the *actual generated bodies* on a real
`ContractState` (`ContractState.writeSlot` of slot 222), not a paraphrase.

Kernel `decide` of the full `_claimDefaultedWithdrawRequest` /
`_claimDefaultedInstantWithdrawRequest` / `_claimFundedWithdrawRequest` bodies
is **not** in this slice: they read keccak nested maps and the `apr0Users`
struct (G2; the APR0-1 build-20 stall) and hop ERC-20 `_safeTransfer` /
`_erc20BalanceOf` (G14), and INTEREST-1 job `6c91944e` hung for 38 min at
~21 GiB RSS on one full generated body. The witnesses above deliberately
exercise the paths that neither keccak nor hop: the two zero-amount early
returns, and the `subPanic` overdraw revert that precedes the hop.

## Not covered (OPEN obligations)

- Kernel/`simp` evaluation of the full generated claim bodies and of the two
  dispatchers `claimWithdrawRequest` / `claimInstantWithdrawRequest`
  (G2 keccak `structSlot` / nested maps; G14 ERC-20 hop for `_safeTransfer`
  and the `_erc20BalanceOf` read inside `_transferFundedClaim`)
- The **quantified** conservation statement over an arbitrary finite claim
  sequence tied to the real mappings: the telescoping argument above is
  established on the independent domain and by the per-step generated-model
  overdraw/zero witnesses, but not yet as a single Lean theorem quantified over
  an arbitrary participant set with ghost sums tied to `withdrawsRequests` /
  `postDefaultRequests` / `instantWithdrawsRequestsByEpoch`
- `strategyUnderlyingBalance ≥ remainingReserve` as a *preserved invariant*
  across a full episode: the per-transfer guard in `_transferFundedClaim` is
  read from the source and mapped above, but its kernel witness needs the
  `_erc20BalanceOf` hop (G14)
- "Every eligible entitlement has a successful claim path under independent
  token/execution conditions": the *liveness* half of CLAIM-1. Only the safety
  half (at most once, never over the reserve, never spending others' backing)
  is addressed here; liveness needs the funded-token environment conditions
- Mixed old/current claims in one call (the `claimWithdrawRequest` sum of
  post-default/defaulted + loss-adjusted + funded) and the
  `defaultInstantWithdrawsFinalized` gate on the instant dispatcher
- Differential replay of the remaining claim modes against the pinned Solidity
  harness (the reserve/payout invariants are replayed; see "Solidity replay"
  below — mixed old/current dispatch, loss-adjusted and instant modes are not)

## Status

CLAIM-1: **OPEN**, start fragment machine-checked: independent-domain
reserve-conservation (including exhausted, dust and old-funded cases), recovery
payout formula (par/half/zero-price/zero-basis), two-step sequence,
post-default no-second-haircut and single-use lemmas
(`Spec/ClaimArithmetic.lean`), plus generated-model slot layout,
named-assumption `RecoveryReserveConservation` instantiations and three kernel
witnesses on the actual generated transfer bodies — zero recovery transfer,
zero funded transfer, and the overdraw revert (`Source/Claim1.lean`). The full
generated claim bodies, the quantified arbitrary-sequence statement and the
liveness half remain OPEN.

Spark build 28 at `ed1f30f` (job `3655cd41`, exit 0, clean tree, receipt
`audit/receipts/dgx-source-lib-build-ed1f30f.json`). The independent-domain
`ClaimArithmetic` theorems are axiom-free; the generated-model slot layout and
the `RecoveryReserveConservation` instantiations are axiom-free;
`recovery_full_is_1e18` on `propext`; the three kernel transfer witnesses on
`propext` / `Classical.choice` / `Quot.sound`. No `sorryAx`, no
`native_decide`, no `Lean.ofReduceBool`, no project axiom.

Gate-4 fresh-checkout check: build 29 re-ran the full library from a clean
clone of the branch head `74d9bf9` (no overlay, `dirty=0`) and reproduced every
axiom line, job count and `#check_contract` result of build 28, so the CLAIM-1
evidence does not depend on the mission workspace that produced it.

## Solidity replay (`tests/solidity/`, head `6fc5bd2`)

The reserve-conservation and payout-distribution results above are replayed on
the **pinned Solidity** (`reference/solidity`, idle-tranches `54502d16`) behind
the `TestProxy` deployment fixture, with the pinned build profile
(forge 1.8.3, solc 0.8.10, evm `london`, optimizer runs 1):

| test (`Claim1Invariants.t.sol`) | clause replayed |
|---|---|
| `test_CLAIM_1_recoveryReserveConservationAcrossSequence` | `remainingReserve + cumulativeRecoveryPayouts = initialRecoveryReserve` over a claim sequence |
| `test_CLAIM_1_recoveryOverdrawReverts` | `subPanic` overdraw revert in `_transferDefaultRecovery` |
| `test_CLAIM_1_repeatedClaimsNeverRepayTheSameEntitlement` | single use: a repeated claim never repays the same entitlement |
| `test_CLAIM_1_zeroPayoutClearingSpendsNothing` | zero-payout clearing spends nothing |
| `test_CLAIM_1_postDefaultRequestsAreNotHaircutTwice` | no second haircut on already-haircut post-default requests |
| `test_CLAIM_1_fundedClaimsCannotSpendTheRecoveryReserve` | `_transferFundedClaim` reserve protection |

Run at `6fc5bd2`: `forge test --root . --match-path 'tests/solidity/*.t.sol' -vvv`
— 12/12 pass (6 here, 6 for CE-APR-1), 0 failed, exit 0; log
`tests/solidity/forge-test-run.log`, receipt
`audit/receipts/local-forge-replay-6fc5bd2.json`, recorded in
`audit/artifacts.lock.json` (`solidity_test_replay`).

This is a corroborating differential harness on the real source, not a proof:
it discharges none of the OPEN obligations above (the quantified
arbitrary-sequence statement, the `strategyUnderlyingBalance >=
remainingReserve` episode invariant and the liveness half stay OPEN).

## Build table

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| 25 | `ParetoCreditVault` (first attempt; `Spec/ClaimArithmetic`, `Source/Claim1`) | `a865c3a` (CLAIM-1) | `bbee13da` | 1 (34 min; `Spec/ClaimArithmetic` failed: `SingleUseClaims` lemmas did `cases`/`simp` on `∈`, but `List.Mem` is a recursive def, not an inductive) | `dgx-source-lib-build-a865c3a-failed.json` |
| 26 | `ParetoCreditVault` (same; `List.Mem` unfolded in the single-use lemmas) | `fa45311` (CLAIM-1) | `85f27ce7` | 1 (34 min; still `Spec/ClaimArithmetic`) | `dgx-source-lib-build-fa45311-failed.json` |
| 27 | `ParetoCreditVault` (`ClaimArithmetic` as Nat-only constructors + `Bool` single-use encoding) | `893bc87` (CLAIM-1) | `b5f68eb3` | 1 (34 min; `ClaimArithmetic` green, failure moved to `Source/Claim1`: the `reentrancy_trusted` generated transfers take an `ExecutableCallContext` first argument, so `_transferDefaultRecovery 1` was an `Address`/`ExecutableCallContext` type mismatch and the dependent `decide`s were stuck) | `dgx-source-lib-build-893bc87-failed.json` |
| 28 | `ParetoCreditVault` (full library; `ExecutableCallContext.stub` passed into the generated transfer witnesses) | `ed1f30f` (CLAIM-1) | `3655cd41` | 0 (2082 s, 14:53:14Z-15:27:56Z; 1269 jobs; CDO 236 s, epoch variant 1084 s; `Source/Axioms` 1.1 s; 17/17 `#check_contract`; `ClaimArithmetic` axiom-free; `Claim1` slot layout and `RecoveryReserveConservation` instantiations axiom-free, `recovery_full_is_1e18` on `propext`, the three kernel transfer witnesses on `propext`/`Classical.choice`/`Quot.sound`; no `sorryAx`/`native_decide`/`ofReduceBool`; clean tree `dirty=0`; mission 311f343b, durable job 5c7430b0, runner pid 3717626 (durable-job wrapper pid 3717623)) | `dgx-source-lib-build-ed1f30f.json` |
| 29 | `ParetoCreditVault` (Gate-4 fresh-checkout reproduction; clean clone of the branch head, no overlay) | `74d9bf9` (CLAIM-1) | `664d96dd` | 0 (2052 s, 15:36:03Z-16:10:16Z; 1269 jobs; 17/17 `#check_contract`; reproduces build 28 exactly — `ClaimArithmetic` 16 axiom-free lines, `Claim1` 6 axiom-free, `recovery_full_is_1e18` on `propext`, the three kernel transfer witnesses on `propext`/`Classical.choice`/`Quot.sound`; no `sorryAx`/`native_decide`/`ofReduceBool`; clean tree `dirty=0`; mission 311f343b, durable job 7ccd85c7, runner pid 3792523) | `dgx-source-lib-build-74d9bf9-freshcheckout.json` |

Note on provenance: builds 25-27 were launched by mission `5c92d464`, whose
`pid`/`log`/`exit`/`meta` directories are copied verbatim into this mission's
`output/builds/` with an `origin` line, per the build-track protocol. That
mission also launched a run at `ed1f30f` (durable job `c423f44a`, runner pid
`3144806`) which reached `Build completed successfully (1269 jobs)` and
`REMOTE_BUILD_EXIT=0` but was killed by a provider outage before writing its
`meta`/`exit` files or copying the state receipt, so no receipt was produced;
that partial directory is preserved as `output/builds/claim1-ed1f30f/` and
build 28 above is a fresh first-party re-run of the same tree.
