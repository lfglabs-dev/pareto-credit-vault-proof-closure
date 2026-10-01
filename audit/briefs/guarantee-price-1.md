# Mission brief: PRICE-1 on the generated model

Goal: a machine-checked PRICE-1 result on the `verity_contract`-generated
model under `ParetoCreditVault/Audit/Verity/Source/` (Verity pin `6cbcbd51`),
delivered as a theorem, a labeled counterexample, or a named-assumption
theorem, with one Spark build (PID/log/exit receipt) and no
`sorry`/`admit`/`native_decide`/project axiom. Predecessors:
`closure-gate1-parity.md` (16 Gate-1 lemmas on the generated model, hand-written
world deleted at `a18c942`), `closure-source-model-builds.md` (build route).

## Owner statement (`audit/guarantees.yaml`, PRICE-1)

> For initialized nonempty tranches, included epoch/accounting transitions do
> not reduce tranche prices except manager-registered loss or hard-default
> finalization. NAV updates, saved prices and virtual observations follow
> share/NAV and rounding policy. Distinguish saved/virtual, empty/wiped,
> ordinary/forced accounting, supply changes. Include relevant
> fees/deposits/write-offs. Derive coherent checkpoint relationship rather than
> unjustified exact NAV/price equality. Prove useful non-loss lemmas on
> independent domain, but if other reductions exist reproduce them and retain
> primary counterexample; weaker lemmas do not establish original exception
> restriction.

Independent predicate: `Spec.PricePreservation` (`Audit/Spec/Predicates.lean`),
parametric in the step relation, the "initialized nonempty" observation, the
price observation and the two permitted-reduction relations.

## Where prices move in the pinned source (idle-tranches `54502d1`)

Saved prices `priceAA`/`priceBB` (IdleCDOStorage slots 220/221) are written
only by `IdleCDOCreditVault._updateAccounting` (L222-249). Tranche NAVs
`lastNAVAA`/`lastNAVBB` (slots 222/223) are written by `_updateAccounting`,
`_mintShares` (L355-363), `_withdrawOps` (L369-382) and
`IdleCDOEpochVariant.finalizeDefault` (L209-210). The recomputation is
`_virtualPriceAux` (L287-337), whose L336 formula is
`uint256(int256(_lastTrancheNAV) + _totalTrancheGain) * ONE_TRANCHE_TOKEN / trancheSupply`.

| entry point (epoch variant) | accounting call | ordinary / forced | exception in the owner statement |
|---|---|---|---|
| `_deposit` (L644-650, parent L191-212) | `_updateAccounting` | ordinary | none |
| `depositDuringEpoch` (L654-720) | `_updateAccounting` | ordinary | none |
| `requestWithdraw` (L724-...) | `_updateAccounting` | ordinary | none |
| `startEpoch` (L233-304) | `_updateAccounting` | ordinary | none |
| `_stopEpoch` success path (L436) | `_updateAccounting` | ordinary | none |
| `_stopEpoch` with `_lossAmount != 0` (L496-500) | `burnStrategyTokens` then `_forceUpdateAccounting` | forced | manager-registered loss |
| `finalizeDefault` (L194-224) | NAV rewrite then `_forceUpdateAccounting` | forced | hard-default finalization |
| `updateAccounting()` (L157-161, owner/guardian) | `_forceUpdateAccounting` | forced | none |

Inside `_updateAccounting` the order is: `_accrueManagementFee()` (L552-555:
`unclaimedFees += _managedContractValue() * managementFee * (block.timestamp - latestHarvestBlock) / 3153600000000`),
then `nav = getContractValue()` (L125-128: strategy-token balance + token
balance `- unclaimedFees`), then the two `_virtualPriceAux` calls. So the
management fee accrued since the last harvest is subtracted from `nav`
before the gain `nav - lastNAV` is computed. On an AA-only vault
(`lastNAVBB = 0`, hence `_lastNAV == _lastTrancheNAV` for AA, L321-322) the
whole signed gain goes to AA, and a negative gain lowers `priceAA`.

## Result: primary counterexample (management-fee accrual)

CE-1: an ordinary accounting step reduces the saved AA price with no
manager-registered loss and no default finalization. On the generated model,
`Source/Price1.lean` builds a concrete pre-state `preState` (AA-only vault:
`trancheAPRSplitRatio = FULL_ALLOC`, `lastNAVBB = 0`; `managementFee = 2000`
= 2%/year, the maximum allowed by `setFeeParams`; `skipDefaultCheck = 0`;
`latestHarvestBlock = 0`; `block.timestamp = 365 days`; `lastNAVAA` equal to
the model's own `getContractValue` reading, so the vault is at a zero-delta
checkpoint before the fee; `priceAA` equal to the floor NAV per share of that
checkpoint) and runs the generated `IdleCDOCreditVault._updateAccounting`.
The witnesses (kernel evaluation by `decide`, the pattern already used by
`Source/MutationWitness.lean`) establish:

- `ce1_step_succeeds_without_shutdown`: the step returns `success false`
  (no `Default()` revert, `shutdown = false`);
- `management_fee_reduces_priceAA`: the post-state `priceAA` is strictly
  below the pre-state `priceAA`;
- `ce1_exists_reduction`: the same fact as an existential over the post-state;
- `price1_exception_restriction_refuted`: `¬ Spec.PricePreservation step
  initializedNonemptyAA priceAAOf noLossInStep noDefaultInStep`, where `step`
  is the generated `_updateAccounting` transition, `initializedNonemptyAA` is
  "saved AA price nonzero" (the tranche supply read by the model is nonzero),
  the price observation is the `priceAA` word, and the two exception relations
  are `False` because a bare `_updateAccounting` step neither burns strategy
  tokens (the manager-registered loss path, `_stopEpoch` L496-500) nor runs
  `finalizeDefault`.

The pinned Solidity has the same order of operations (L222-236, L552-555,
L125-128), so the counterexample transfers to the source: any
`requestWithdraw`, `depositDuringEpoch`, `_deposit` or `updateAccounting()`
after time has elapsed since `latestHarvestBlock` on a vault with a nonzero
`managementFee` lowers `priceAA` by the accrued fee. This is a fee, not a
loss or a default, so the exception restriction as stated does not hold.
Per the owner statement it is retained as the primary counterexample; the
refined restriction (reductions only by registered loss, default
finalization, or management-fee accrual) is the target of a future theorem.

Domain remarks: the AA-only path is the primary domain (client answer 3).
The tranche supply and the token balances come from the executable adversary
stub (`AdversaryModel.stub`: response word = linked name length + calldata
words); with `thisAddress = 10^12` the stub balances are about 10^12
underlying units and the stub supply is 26, which keeps the arithmetic in
range. The counterexample does not depend on those values: `preState` is
built from the model's own readings, and the reduction is the floor of
`(lastNAVAA - accrued) * 1e18 / supply` against the floor of
`lastNAVAA * 1e18 / supply` with `accrued * 1e18 ≥ supply`
(`Spec.PriceArithmetic.virtualPrice_lt_saved_of_loss`).

## Non-loss lemmas on the independent domain (`Audit/Spec/PriceArithmetic.lean`)

Imports only `Audit/Spec/Units`; no implementation body is mentioned.

| lemma | statement |
|---|---|
| `virtualPrice_ge_saved_of_nonneg_gain` | from a coherent checkpoint `saved * supply ≤ lastTrancheNAV * 1e18` and `0 < supply`, `saved ≤ (lastTrancheNAV + gain) * 1e18 / supply` for every gain (the L336 formula in the non-loss branch never goes below the saved price) |
| `virtualPrice_lt_saved_of_loss` | if `saved = lastTrancheNAV * 1e18 / supply` and a deduction `loss ≤ lastTrancheNAV` is worth at least one price unit (`supply ≤ loss * 1e18`), then `(lastTrancheNAV - loss) * 1e18 / supply < saved` (the reduction mechanism of CE-1) |
| `savedPriceCoherent_mint` | minting `amount * 1e18 / saved` shares against `amount` underlyings (`_mintSharesAtCurrPrice`, `_mintShares`) preserves the checkpoint relation |
| `savedPriceCoherent_burn` | burning `shares` against `shares * saved / 1e18` underlyings (`_withdrawOps`, `_trancheToUnderlyings`) preserves the checkpoint relation |

The checkpoint relation is the "coherent checkpoint relationship" asked for
by the owner statement: saved price times supply is at most NAV times 1e18;
`_updateAccounting` re-establishes it by construction (floor division), and
the two supply-changing operations preserve it. Exact price-times-supply
equality is not assumed anywhere.

## Generated-model witnesses of the non-loss behaviour (`Source/Price1.lean`)

- `positive_gain_keeps_or_raises_priceAA`: on `preState`, `_virtualPriceAux`
  with `nav > lastNAV` returns a price at or above the saved price;
- `zero_delta_keeps_saved_price`: with `nav = lastNAV` and ordinary
  accounting (`skipDefaultCheck = 0`) it returns the saved price unchanged
  (L309);
- `no_management_fee_keeps_priceAA`: the CE-1 step with `managementFee = 0`
  leaves `priceAA` unchanged.

These are concrete evaluations of the generated bodies, not general
theorems; the general non-loss theorem on the generated `_virtualPriceAux`
(symbolic, under a named no-fee-accrual assumption) is the next slice.

## Revised statement (client proposal, 2026-09-23)

Client direction: change PRICE-1 to "prices only go down after a registered
loss, a default, or management-fee accrual". Declared as
`Spec.PricePreservationWithFees` (`Audit/Spec/Predicates.lean`): the
`PricePreservation` shape with a third permitted reduction. The original
predicate and its refutation stay on record.

On the generated model (`Source/Price1.lean`, PR #2441 pin `d16df159`; the
two token balance reads of `getContractValue` / `_managedContractValue` are
now answered by the real ERC-20 model and the strategy's own `balanceOf`,
`Links.paretoTokenCtx`):

- the management-fee exception is an observation of the generated body, not
  a free clause: `managementFeeAccruedOf s` is the `unclaimedFees` increment
  of the generated `_accrueManagementFee` run on the step's pre-state (the
  first statement of `_updateAccounting`, L223). The performance fee on a
  positive gain (L230-232) is not counted, so it cannot excuse a reduction;
- `price1RevisedStatement` instantiates the revised predicate with the
  generated `_updateAccounting` step (stated, not proved);
- `ce1_is_management_fee_accrual` (T3): CE-1 accrues a positive management
  fee; `ce1_within_revised_exceptions` (T3): the CE-1 reduction is covered by
  the revised exception list, so CE-1 is no counterexample to the revised
  statement;
- `no_management_fee_no_accrual` (T3) with `no_management_fee_keeps_priceAA`:
  with the fee at zero nothing accrues and the same step keeps `priceAA`.

The revised PRICE-1 is OPEN: no general theorem over `_updateAccounting` for
all states yet. Remaining obligations: the symbolic non-loss theorem on the
generated `_virtualPriceAux` (the positive-gain and AA/BB split branches,
Int256 arithmetic), checkpoint coherence (`SavedPriceCoherent`) as an
invariant through mint/burn/accounting on the generated bodies, the BB path,
forced accounting (`updateAccounting()` by owner/guardian with
`skipDefaultCheck = 1`) and the wiped-tranche branch. The tranche supply read
(`_trancheSupply`) is still the fixed adversary stub word (lowered without the
threaded context), which a general theorem must replace by the tranche
model.

## Revised statement PROVED under named assumptions (2026-09-24, `Source/Price1Proof.lean`)

Saved prices are written only by `_updateAccounting` (`_forceUpdateAccounting`
calls it with `skipDefaultCheck = 1`), so the accounting step is the transition
the property constrains.

| declaration | tier | content |
|---|---|---|
| `virtualPriceAux_ge_saved` | T1 (every state, every tranche) | the generated `_virtualPriceAux` returns a price ≥ the saved price when `lastNAV ≤ nav`, NAVs < 2^255, fee ≤ FULL_ALLOC, coherent checkpoint; all branches (zero delta, fee cut, `lastTrancheNAV = 0`, single-tranche gain, AA/BB split, BB-first loss branch with zero gain, `lastNAV = nav = 0`) |
| `updateAccounting_priceAA_ge` | T1 (every state, every call context) | a successful generated `_updateAccounting` keeps or raises `priceAA`, or accrues a positive management fee, under A-P1/A-P2/A-P3; static-call frames proved from `denoteCallJournaled_staticcall_world` (any adversary) |
| `price1_revised_under_assumptions` | T1 | `Spec.PricePreservationWithFees stepUpdateAccounting (initializedNonemptyAA ∧ PriceAssumptions) priceAAOf noLossInStep noDefaultInStep managementFeeAccrualInStep` |
| `epochUpdateAccounting_priceAA_ge` | T1 (every state, every call context) | the same statement for the DEPLOYED accounting step `IdleCDOEpochVariant._updateAccounting`. Note the scope correction this carries: `updateAccounting_priceAA_ge` and `price1_revised_under_assumptions` above are about `IdleCDOCreditVault._updateAccounting`, the PARENT's constant, which is not the program the deployed contract runs. The child overrides `_emergencyShutdown` (pause, clear the withdraw flags, set `skipDefaultCheck`), which the shutdown branch calls, so it is a different program from the parent's and the row above does not transport to it |
| `erc20_transfer_nonMap` | T1 | the generated `Tokens.ERC20.transfer` writes only its `_balances` mapping channel: every `.slot` and `.contractSlot` word is unchanged |
| `hopCall_erc20_transfer_slotAgree` | T1 | a CALL-shaped hop into the generated ERC-20 leaves every scalar slot of the caller unchanged (the hop parks them under `.contractSlot`); both the distinct-address and the same-address (`selfCall`) branch |
| `contractTokenBalance_slotAgree`, `transferUnderlyings_slotAgree`, `compositeEntry_slotAgree` | T1 | the guard, the balance read and the skim change no scalar slot of the CDO, so a `compositeEntry` state is the caller's pre-state on every scalar slot with `skipDefaultCheck := 1` |
| `publicUpdateAccounting_factors` | T1 | a successful public `IdleCDOEpochVariant.updateAccounting` (source L157-161) factors through its inner accounting step started from the `compositeEntry` state, and the composite's final `priceAA` is the one that step wrote |
| `publicUpdateAccounting_priceAA_ge` | T1 | the revised PRICE-1 step conclusion for the public composite, under A-P1/A-P3 on the caller's pre-state and A-P2 on the states its inner step can start from |
| `price1_source_entrypoints_under_assumptions` | T1 | four arms: the internal accounting step, the public accounting composite, successful public `stopEpochWithDuration` with nonzero loss, successful public `finalizeDefault`. The domain carries A-P1/A-P3 only; A-P2 is a side condition of the two accounting arms |
| `ce1_satisfies_assumptions`, `noFee_satisfies_assumptions` | T3 | non-vacuity: the CE-1 pre-state and its no-fee variant satisfy every named assumption |

Named assumptions (`audit/assumptions.yaml`): **A-P1** checkpoint coherence
`priceAA * 26 ≤ lastNAVAA * 1e18` (26 = the stub tranche-supply word of the
model); **A-P2** no unregistered NAV drop: the value the step observes plus the
fee it accrues is ≥ `lastNAVAA + lastNAVBB` and < 2^255; **A-P3** fee ≤
FULL_ALLOC, `lastNAVBB < 2^255`. A registered loss or a default is exactly what
violates A-P2.

**A-P2 scoping (2026-09-25).** In Lean the assumptions are split:
`PriceBounds` is A-P1 and A-P3, `NoUnregisteredNavDrop` is A-P2, and
`PriceAssumptions` is their conjunction (so
`price1_revised_under_assumptions` is unchanged in content). The domain of
`price1_source_entrypoints_under_assumptions` now carries `PriceBounds` only;
A-P2 rides on the two accounting arms as a side condition. A-P2 constrains
what an accounting step observes at the state it starts from; the loss and
default arms are classified by the successful public call itself and their
proofs never use it. The previous version put A-P2 in the domain of every arm,
which restricted those arms to pre-states satisfying an assumption their
conclusion does not need -- and, whenever the write-down is already visible at
the entry point's own pre-state, excluded exactly the transitions the
exception exists for. After the split the loss and default arms hold on the
whole A-P1/A-P3 domain, so the new statement is strictly stronger. Counterexample search on the source before the proof: donations
cannot inflate then deflate the price (`_skimDonatedAssets` precedes every
accounting entry point); the post-default `requestWithdraw` path burns the net
amount but subtracts the principal from `lastNAV`, which is inside the default
exception.

**Public accounting composite (2026-09-25).** The deployed public entry point
`IdleCDOEpochVariant.updateAccounting` (source L157-161) is now a second
accounting arm. It is a composite: `_checkOnlyOwnerOrGuardian`, the inlined
`_skimDonatedAssets` (L794-796), then `_forceUpdateAccounting`
(`skipDefaultCheck := 1`, the accounting step, and a conditional restore of
that word). The skim is a real interaction, not a stub: `IERC20Detailed` is a
bound link, so `_safeTransfer` lowers to
`Contract.hopCall token (Tokens.ERC20.transfer ..)` and does move underlying
tokens in the token contract's own world. What is proved is that it cannot
touch the CDO's scalar slots (`erc20_transfer_nonMap`,
`hopCall_erc20_transfer_slotAgree`). Because it does change the NAV the inner
step observes, A-P2 on this arm is imposed on the state that step starts from
(`compositeEntry` / `compositeNoUnregisteredNavDrop`), not on the caller's
pre-state. `compositeEntry` spells out the literal chain of generated calls
the entry point runs before the accounting step, rather than "any state
agreeing with the caller's pre-state on the scalar slots": the skim leaves the
token balances free and A-P2 bounds the observed NAV by `2^255`, so an
over-approximating class of entry states would make the side condition
unsatisfiable and the arm vacuous. `compositeEntry_slotAgree` then recovers
what the price argument needs (scalar-slot agreement plus
`skipDefaultCheck := 1`). The side condition itself is not discharged on a
concrete state here, unlike `ce1_satisfies_assumptions` for the bare step.

Open: A-P1/A-P2 as invariants over episodes of the generated entry points
(multi-step), a BB saved-price step theorem (the virtual-price lemma is
per-tranche), replacement of the fixed model supply stub (26) by state supply,
a concrete non-vacuity witness for `compositeNoUnregisteredNavDrop`, and the
remaining accounting entry points (`_deposit`, `depositDuringEpoch`,
`requestWithdraw`, `startEpoch`, the `_stopEpoch` success path), which reach
`_updateAccounting` through prefixes that are not yet factored.

Build: Spark clean-clone `lake build ParetoCreditVault` of 66a829c at Verity
pin 3e08b8dc (runner pid 2796506, lake pid 2797165,
2026-09-24T19:34:24Z-20:12:02Z): exit 0, 2258 s, 1269 jobs, 17/17
`#check_contract`, 0 sorry, 0 errors; the five `Price1Proof` declarations
depend only on propext/Classical.choice/Quot.sound. `build.log` sha256
f55f65e75a9e0ed8984d11cf09e4b2e5f9f20cc6bdc2844a66d494255634f5eb; receipt
`audit/receipts/spark-price1-66a829c-build.json`.

## Fuzz coverage (M1, `tests/solidity/PriceInvariants.t.sol`)

Forge invariant fuzzing of A-P1/A-P2/A-P3 on the pinned Solidity, 1000 runs x
500 calls per campaign. The handler's actions are deposits (AA and BB), a
bounded mid-epoch deposit, `startEpoch`, `stopEpoch`,
`stopEpochWithDuration` with a registered loss, withdraw requests, claims and
owner `updateAccounting`; each is wrapped in `try/catch`, so sequences the
source rejects are skipped rather than reported.

| suite | domain | what it shows |
|---|---|---|
| `PriceInvariantsTest` | eight actions, `depositDuringEpoch` disabled | `invariant_AP1_withoutMidEpochDeposit`, `invariant_AP2_noUnregisteredNavDrop`, `invariant_AP3_feeBound` all hold |
| `PriceMidEpochInvariantsTest` | all nine actions, mid-epoch deposits enabled | A-P2 and A-P3 still hold; A-P1 is not asserted here because CE-4 refutes it. The campaign's `depositDuringEpoch` counter (55662 calls, 0 reverts, 0 discards in `tests/solidity/forge-test-run.log`) counts handler invocations (attempted calls), not successful deposits; per-run execution of the action is guaranteed only by the dedicated non-vacuity campaign (`afterInvariant` guard) |
| `PriceMidEpochNonVacuityTest` | deposit actions only, inside one running epoch | up to ~500 consecutive mid-epoch deposits per run preserve A-P2/A-P3; `afterInvariant` requires every run to have executed at least one `depositDuringEpoch` |
| `PriceCE4FuzzTest` | bounded four-parameter search | CE-4 for **every** input in the stated range, not one witness |

The mid-epoch-deposit action is bounded as
`depositDuringEpoch(seed, amt, bb)`: amounts in `[1e18, 1e24]`, both tranches,
attempted only while `isEpochRunning` and before `epochEndDate`, and only when
the vault's own `isDepositDuringEpochDisabled` gate is open. The gate is read,
never written, by the handler; the handler variant's own switch is `immutable`
so the fuzzer cannot flip it.

**A-P1 is not weakened.** The relation is unchanged
(`priceAA * supplyAA <= lastNAVAA * 1e18 + supplyAA`, and the same for BB); the
invariant was renamed `invariant_AP1_checkpointCoherence` ->
`invariant_AP1_withoutMidEpochDeposit` to name the handler domain it holds on.
A-P1 therefore remains a **named assumption, not a source invariant**: on the
domain that includes `depositDuringEpoch` it is false, which is why
`price1_revised_under_assumptions` and
`price1_source_entrypoints_under_assumptions` carry it as a hypothesis. The
open obligation "A-P1/A-P2 as invariants over episodes of the generated entry
points" cannot be discharged for A-P1 as stated while `depositDuringEpoch` is
in the episode alphabet.

`test_CE4_fuzzFindsAP1Break(nAA, bbPart, amt, dt)` is the refutation as a
search rather than a witness. It puts the run in the regime where the break is
material rather than rounding-scale: a junior holder requests its whole
position before the epoch, so `interestForOverUnderPerformance` is negative
(its 20% interest share exceeds its <= 6% share of TVL) and `startEpoch` sets
`expectedEpochInterest` about 8-9% below `_calcInterest(lastNAVAA)`. The
mid-epoch deposit is then credited at a higher rate than the one baked into
`trancheExpected`, so
`trancheInterest * lastNAVAA > amount * trancheExpected`, the minted shares are
worth more than `amount` at the saved price, and A-P1 fails. `dt <= 2 days`
keeps the prorating factor `(remaining + buffer) / (epochDuration + buffer)`
above that gap. Fees are zero throughout, so the `priceAA` reduction the next
forced `updateAccounting` produces is none of the three permitted exceptions.
All 1000 runs exhibit both the mismatch and the reduction.

Scope: empirical evidence on the pinned Solidity over the sequences the
handler can build, not a proof. The concrete replays stay in
`tests/solidity/Price1DepositDuringEpoch.t.sol` (CE-4, including the 1-10 bp
material variant) and `tests/solidity/Price1FeeAccrual.t.sol` (CE-1). Not
covered by the fuzz: prefunded and programmable-borrower vaults, AYS vaults,
nonzero `managementFee` (A-P2 is asserted with the fee term at zero),
`writeOffDeposit`, and the instant-withdraw claim modes.

## Status

PRICE-1: OPEN with a machine-checked primary COUNTEREXAMPLE on the generated
model (CE-1, management-fee accrual; Spark build 11, job `9ce49f65`, exit 0) and machine-checked non-loss lemmas on
the independent domain. The exception restriction "except manager-registered
loss or hard-default finalization" does not hold for the pinned source; a
refined statement adding management-fee accrual is the candidate theorem.
Not covered yet: BB path (secondary domain), forced accounting after a loss
(`_forceUpdateAccounting` with `skipDefaultCheck = 1`), the wiped-tranche
`priceAA = 0` branch (L244), and the symbolic non-loss theorem.

Update 2026-09-24: the revised statement (management-fee accrual added to the
exceptions) is PROVED on the generated `_updateAccounting` step under the named
assumptions A-P1/A-P2/A-P3 (`price1_revised_under_assumptions`, build 32). The
original statement stays REFUTED by CE-1. Still open: A-P1/A-P2 as episode
invariants, BB instantiation, the stub tranche supply.

Update 2026-09-25: the theorem statement now includes the actual generated
registered-loss/default entry points (`stopEpochWithDuration` with nonzero
loss and `finalizeDefault`) and names the fixed-26 supply lowering explicitly.
It does not establish an episode reachability invariant or a BB saved-price
step theorem. Its fresh full-library build is pending because this workspace's
remote-build transport cannot send the 426 MB immutable source pack through
its 32 MiB archive limit.

## Build table

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| 10 | `ParetoCreditVault` (full library incl. `Spec/PriceArithmetic`, `Source/Price1`) | `cfa573e` | `2761f67d` | 1 (34 min; parse error `Source/Price1.lean:136`: a `cases` alternative named `revert`, a tactic keyword; every other module green) | `dgx-source-lib-build-cfa573e-failed.json` |
| 11 | `ParetoCreditVault` (same, alternative rewritten as a term-level `match`) | `b9344ff` | `9ce49f65` | 0 (34 min; 1259 jobs; 17/17 `#check_contract`; CE-1 witnesses, `price1_exception_restriction_refuted` and the four `PriceArithmetic` lemmas listed in `Source/Axioms.lean` with `propext`/`Quot.sound`/`Classical.choice` only) | `dgx-source-lib-build-b9344ff.json` |
| 30 | `ParetoCreditVault` (full library at Verity PR #2441 head `220fefea` (Lean tree of `b51e5b72`); revised PRICE-1 / extended APR-1, `HopWitness`) | branch `verity-pin/pr2441-hop-fidelity` | manual Spark run `~/work/pareto-pr2441-b51e5b72` | 0 (2086 s, 1267 jobs, 17/17 `#check_contract`, 0 `sorry`; incremental rebuild after the `HopWitness` axiom lines exit 0; 67 axiom lines, `propext`/`Quot.sound`/`Classical.choice` only) | `spark-pr2441-b51e5b72-build.json` |
| 31 | `ParetoCreditVault` (clean clone, Verity main merge `3e08b8dc`) | `decf48a` | manual Spark run `~/work/pareto-main-3e08b8dc-decf48a`, runner pid 2672147, lake pid 2672781 | 0 (2088 s, 1267 jobs, 17/17 `#check_contract`, 0 `sorry`, 67 axiom lines `propext`/`Quot.sound`/`Classical.choice` only) | `spark-main-3e08b8dc-build.json` |
| 32 | `ParetoCreditVault` (clean clone, Verity main merge `3e08b8dc`; `Source/Price1Proof`, revised PRICE-1 under A-P1/A-P2/A-P3) | `66a829c` | manual Spark run `~/work/pareto-price1-66a829c`, runner pid 2796506, lake pid 2797165 | 0 (2258 s, 1269 jobs, 17/17 `#check_contract`, 0 `sorry`, 0 errors, 72 axiom lines `propext`/`Quot.sound`/`Classical.choice` only) | `spark-price1-66a829c-build.json` |
| 33 | `ParetoCreditVault` (clean clone of the pushed commit, full tracked `.cache/`, no source substitution; A-P2 scoping split + public `updateAccounting` composite) | `8d5f327` | manual Spark run `~/work/pareto-ap2-clean`, runner pid 2936914, lake pid 2937642, 2026-09-25T07:09:53Z-07:46:03Z | 0 (2102 s, 1269 jobs, 17/17 `#check_contract`, 0 `sorry`, 0 errors, 79 axiom lines `propext`/`Quot.sound`/`Classical.choice` only; no `sorryAx`/`ofReduceBool`/`nativeDecide`; epoch variant 1276 s, strategy 452 s, CDO 235 s, `Price1Proof` 22 s; `build.log` sha256 `ced891d9…`) | `spark-ap2-scope-8d5f327-build.json` |

## M4 partial invariant evidence (2026-09-30)

`Source/Invariant.lean` observes the real parked tranche supply. The wiring
bridges `deployment_cdoWired` and `deployment_cdoFrm` discharge the merged
step summaries' deployment predicates. Six `*_preserves_deployment` theorems
preserve CDO/strategy/token addresses and tranche minters for both variants'
AA/BB deposits, CDO requestWithdraw and depositDuringEpoch. Six
`*_preserves_fee` theorems preserve the performance-fee bound for both variants'
AA/BB deposits, the CDO withdrawal request and the mid-epoch deposit. The
strategy request frame corollaries preserve every parked CDO/tranche scalar
and address word. These statements use the merged summaries only, with
`RefinesPareto`, `CdoWired` and the keyring scope restriction where required.
They do **not** establish the full M4 receipt-accounting invariant.

`depositDuringEpoch_can_break_AP1` is a kernel witness of a successful generated
mid-epoch deposit from a coherent nonempty AA checkpoint to an incoherent one.
The theorem exports full `DeploymentWiring`, real tranche supply, a refining
call context, positive post-state AA supply, and the strict failure of the
checkpoint inequality. It does not assert reachability from deployment; the Solidity replay
in `tests/solidity/Price1DepositDuringEpoch.t.sol` remains the episode replay.

`requestWithdraw_can_empty_AA` is a separate kernel witness: a successful
withdrawal burns all AA shares at a previously coherent nonempty checkpoint.
Consequently the nonemptiness conjunct in the existing PRICE-1 domain cannot
be preserved by every withdrawal. This is a domain obstruction, not a
counterexample to preservation of the checkpoint inequality. Empty BB at an
AA-only deployment likewise prevents asserting nonemptiness for both tranches
at initialization. No invariant statement has been weakened to hide this.

The part-1 open-obligation list is superseded by the controller's part-2
scope below. Initialization is outside part 2 because the generated model
omits it. No initializer or replacement generated program is introduced.
The composed stop frame and claims/default summaries remain deferred until
M3b-2 and M3c merge; no episode theorem is claimed.
G28 still limits fidelity: generated CDO requestWithdraw can revert on
executions which succeed in Solidity; preservation on generated successful
executions is sound but does not cover those extra Solidity executions.


### Additional all-state reserve obstruction

`Invariant.depositDuringEpoch_can_break_reserveBound` starts with full
`DeploymentWiring`, both `PriceConjuncts`, `ReserveBound`, zero normal/instant
pending totals, and `ReceiptWordsZero` (every generated receipt amount channel
is zero for every user and epoch). A successful generated deposit breaks the
reserve bound. The strategy is the caller, has approved the CDO to transfer
1,000,000 underlying units, and starts with 2,000,000 underlying units and a
1,500,000 recovery reserve. The deposit transfers strategy underlying through
the CDO to the borrower; the resulting balance is below the unchanged reserve.
This is an arbitrary-state obstruction to deriving preservation from the listed
conjuncts alone. It does not assert reachability of the caller/approval/reserve
configuration from deployment or a Solidity exploit. A reachability/caller or
allowance condition would need to be proved or explicitly authorized; none is
silently added to the preservation statements.

Review corrections: CE-4 now seeds strategy slot 201 and exports full deployment
wiring. It explicitly concludes positive post-state supply and a strict
checkpoint-inequality violation, rather than only negating the conjunction.
The PRICE-1 registry no longer lists the historical fixed-26 supply replacement
as an open obligation; the existing Fidelity theorem establishes real supply.


## M4 part 2: full candidate and closure obstructions

Branch `m4/invariant-2` starts at merged main `bb833a0`; it includes the three
CE-4 review corrections that were not present in the externally merged PR #10
head. `checkpoint_realSupply_BB` is the BB twin of the real-supply bridge.

`Inv s` contains `DeploymentWiring`, `FeeBound`, AA and BB
`EmptyOrCheckpoint` (`supply = 0 ∨ Checkpoint`), `ReceiptAccounting`, and
`ReserveBound`. `InvWithoutCheckpoint` contains every component except the
two A-P1 fields. `CE4.before_inv` checks every field, including empty BB and
strategy token slot 201. `inv_cdoWired` / `inv_cdoFrm` discharge the merged
summary wiring hypotheses. `inv_priceBounds` discharges PRICE-1's strict AA
checkpoint and fee hypotheses on its nonempty domain; the separate int256
BB bound and A-P2 observation assumption remain named hypotheses.

### Precise accounting scope

The state-only epoch receipts are `normalReceipt` (strategy mapChain 226)
and `instantReceipt` (228). `normalEpochBucket` and `instantEpochBucket`
sum them in **Nat**, over every address in `Fin (2^160)`, without a hidden
finite participant list. `ReceiptAccounting` records normal aggregate 209
as the sum of 226 over all epochs (`Fin (2^256)`); instant total 229 for each
epoch as the sum of 228 over users; and APR-zero principal 218 as the sum
of principal channel 219/offset 0 over users. These are candidate ledger
identities for the selected entries, not an assertion that the funded claim
paths preserve them. In particular generated `_claimFundedWithdrawRequest`
clears 209 without clearing historical 226. That known distinction must be
resolved with M3c before promoting this predicate to an episode invariant.
No identity between pending totals and **all unclaimed** receipts is claimed.

`FundingCE` runs the generated `collectInstantWithdrawFunds` under the faithful
linked context: one recorded instant receipt is 200; funding 100 succeeds;
the resulting pending total is 100 while the receipt remains 200 and every
other user receipt in that epoch is zero. `no_whole_unfunded_predicate` proves,
for **every** predicate `P : ContractState → Address → Uint256 → Prop`, that
the sum of the whole recorded receipt amounts selected by `P` cannot equal
that remaining pending total. Each summand is divisible by 200; 100 is not.
This refutes even a predicate inspecting the entire state, including journals,
so an unstored funding allocation cannot repair the whole-receipt set identity.
It does not rule out a different specification assigning partial amounts or
using an external allocation history. Generated claim code also retains
historical epoch channels in the ordinary funded-claim path; a nonzero recorded
epoch word alone does not mean an open, unfunded receipt.

### Results and limits

Five `*_preserves_receipts` theorems prove all three candidate ledger identities
for both variants' AA/BB deposits and `depositDuringEpoch`, using only the
merged summary frames. The existing six fee and deployment proofs remain.
These do not establish full `Inv` preservation.

`depositDuringEpoch_can_break_Inv` strengthens CE-4 to start from full `Inv`.
`depositDuringEpoch_can_break_InvWithoutCheckpoint` starts from full `Inv`
and refutes even the requested target with A-P1 removed: reserve 1,500,000
exceeds the resulting strategy balance 1,000,000. It uses a strategy caller
and allowance; no reachability or Solidity exploit is asserted.

`TokenOverflowCE.before_inv` supplies another precise all-state obstruction.
The strategy's underlying balance and reserve both start at `2^256 - 1`,
while the user has deposit funds. The generated standard ERC-20 transfer uses
unchecked balance addition; adding 1,000,000 wraps the strategy balance to
999,999. All four deposit entries succeed and violate `Inv` through reserve
coverage (`depositAA_can_break_Inv`, `depositBB_can_break_Inv`,
`epochDepositAA_can_break_Inv`, `epochDepositBB_can_break_Inv`). This pre-state
is deliberately inconsistent with reachable ERC-20 total-balance conservation,
which the listed `Inv` fields do not assert. The witness establishes an
all-state proof obstruction, not a source exploit. No conservation, caller,
allowance or initialization hypothesis is silently added to the target.

`RequestResetCE.before_inv` checks the remaining three request targets.
The epoch is closed; `defaultRecoveryInitialized` is zero; pending normal
and APR-zero principal are both 200; one user principal is 200. The existing
lazy-recovery path inside an authorized strategy request clears aggregate
principal 218, leaving principal receipt 219/offset 0 unchanged. Zero strategy
requests succeed, and CDO `requestWithdraw` with input zero (withdraw the user's
AA balance) also succeeds. `strategy_requestInstantWithdraw_can_break_Inv`,
`strategy_requestWithdraw_can_break_Inv` and `cdo_requestWithdraw_can_break_Inv`
transport the merged summaries to a CDO view and refute the APR-zero ledger
identity. This is a legacy-state obstruction, not a deployment-reachability
claim; it invokes the existing request code and introduces no initializer.

Full closure under the listed components is therefore false for every merged
entry-point target requested in part 2. Under README rule 9 the false full
preservation targets are replaced by kernel witnesses. The five receipt
frame proofs and the existing fee/deployment frame proofs remain useful
positive components. Ordinary deposit/checkpoint lemmas, nonzero request
ledger update lemmas under a suitably established recovery state, int256 NAV
episode closure, and the PRICE-1 episode consequence remain unproved.
Stop/claims preservation waits for M3b-2/M3c; initialization is explicitly
outside scope. PRICE-1 and A-P1 retain their existing statuses. Repairing
closure would require an explicit strengthened state/episode domain or a
revised ledger predicate; no such repair is silently assumed here.

The stale 34-theorem receipt `mission-M4-f28e0c6-build.json` is removed.
The merged part-1 40-theorem receipt `mission-M4-5c4474c-build.json` remains
historical evidence; part 2 has its own exact-commit full-build receipt.


## M4 part 3: corrected deployment predicate and preservation progress

The PR #17 controller corrections supersede the original part-3 recovery
specification. `DeployState` requires the strategy flag 231 to be nonzero;
terminal `epochEndDate = 0` states are allowed. Strategy initialize sets the
flag at Solidity L147; EpochVariant additional initialization sets the end
date to timestamp minus five days at L75. False-flag upgraded legacy proxies
are excluded, with client confirmation pending in A-DEPLOY-1. No initializer
is transcribed in this mission.

`OpenAPR0Accounting` sums only principal whose principalEpoch equals the
current epochNumber. Older principal settles lazily after stop-time aggregate
reset. This accounting identity and `NoOrphanReceipts` are proof obligations
in `Inv'`, outside the deployment assumption. `LegacyReset.excluded_only_by_flag`
checks the reviewer's coherent principal/pending/share state and shows the
zero flag alone excludes its actual generated reset. The prior finalization
refutation was a specification artifact and is removed; the positive
`TerminalStateWitness` permits closing the epoch and retains the flag.

`strategy_requestWithdraw_preserves_DeployState` and
`strategy_requestInstantWithdraw_preserves_DeployState` universally prove
all corrected deployment components around enterHop/exitHop. Their public
hypotheses are the input DeployState and actual generated successful request.
The token lemmas prove full-address-domain Nat conservation for strategy
mint/burn and underlying transfer/transferFrom. Successful checked minting
supplies the required supply bound, and aggregate consistency supplies the
recipient no-wrap bound. Zero/MAX allowances survive successful transferFrom,
including aliased roles. Full deployment preservation also covers strategy
deposit, mint/burn, both claims, both fund collections, default recovery,
APR0 stop preparation, reserve accumulation and sendInterestAndDeposits.
Both CDO claim wrappers compose that preservation around the actual generated
strategy call. Their public hypotheses are only the input DeployState and
generated success. Normal collection uses the merged generated-body CPS
equality to split the proof, with every segment kernel checked. CDO accounting
and token-transfer helpers preserve all deployment components. The complete CDO finalizeDefault also preserves DeployState, including
its successful terminal epochEndDate zero state. EpochVariant accounting,
pause, skim, and scaled-APR composition are checked explicitly against the
generated child body. Both variants of CDO depositAA/depositBB also preserve
full DeployState from input DeployState and actual successful generated
execution. These proofs compose the liquidity-sink/user tranche mints,
underlying transferFrom, NAV/split-ratio updates and strategy deposit, plus
EpochVariant donation skimming. Tranche aliases with underlying or strategy
are handled by the affected token-world conservation proof. No separation
assumption is added. The full deployment proofs handle the generated
credential check's read-only state frame, so they do not require A-M3a-1 or
responder refinement. The older ledger/checkpoint component summaries retain
their stated assumptions. `cdo_depositDuringEpoch_preserves_DeployState`
also composes the generated epoch-interest/fee allocation and strategy mint.
Its only public hypotheses are DeployState and generated success; tranche
validity follows from the entry's successful check. This deployment result
retains the A-P1 counterexample and does not establish remaining InvD fields.
`cdo_requestWithdraw_preserves_DeployState` now covers the complete generated
normal/instant CDO request paths, deriving tranche validity from successful
execution and composing the actual strategy request, tranche burn, fees and
NAV/split-ratio updates. Its only public hypotheses are input DeployState
and generated success; G28 still limits the generated-success coverage.
`cdo_stopEpoch_preserves_DeployState` and
`cdo_stopEpochWithDuration_preserves_DeployState` now prove full deployment
preservation by the complete generated entries for arbitrary APR, interest,
duration and loss inputs. The proof composes actual APR0 preparation, loss
preview/collection, strategy mint/burn/deposit, underlying and fee transfers,
fee-share minting, accounting, closing updates, self-call and default rollback.
The zero programmable-borrower flag follows from input DeployState. Neither
borrower readiness nor a successful-funding-path premise is added. The same
full-entry deployment statements cover unsummarized argument combinations.
InvD closure remains open/refuted as the PR table records.

`ReceiptAlias.before_InvDBeforeRepair` is a coherent historical pre-state with the CDO holding one
billion strategy shares and an instant receipt of one billion. All corrected
deployment fields, current-epoch APR0 accounting, receipt backing, instant
epoch sum, checkpoint/empty-supply conditions, fee and reserve bounds hold.
The generated CDO-gated strategy instant request for another billion shares
to that same CDO succeeds. Its sequential burn/mint restores the CDO balance
to one billion while the receipt increases to two billion. The post-state
still satisfies DeployState (`ReceiptAlias.after_deployState`), but fails
NoOrphanReceipts and InvDBeforeRepair. `strategy_requestInstantWithdraw_can_break_InvDBeforeRepair`
checks the complete existential statement on the generated body.

This refutes all-state preservation of the historical InvDBeforeRepair candidate
for that strategy entry point; it does not establish that an external end user can
make the CDO issue this call or that the entire pre-state is reachable from
initialize. No recipient or caller restriction is added. It is a ledger
closure obstruction, separate from the removed finalization artifact.

Controller review (PR #17): the pre-state is unreachable in the Solidity
source. The only strategy request calls are in
`IdleCDOEpochVariant.requestWithdraw` (L765, L788) and pass the CDO's own
`msg.sender`; the CDO never calls its own `requestWithdraw` (its only `this.`
calls are `sendFundsToBorrower`/`getFundsFromBorrower`), and strategy share
transfers are CDO-only (L939). So the CDO is never `_user` and never holds a
receipt. This is a flaw in the InvD statement (NoOrphanReceipts quantifies
over the CDO, whose shares back tranche NAV, not receipts), not a protocol
finding. The controller-requested repair (implemented in part 4 below): add `CdoNoReceipts` (receipt basis of the CDO = 0) to
`Inv'`, state strategy-level preservation under `user != CDO`, and discharge
it at the CDO level from `msgSender != thisAddress` for `requestWithdraw`.
Pending-funding identities and full closure for the remaining merged entries
remain open. No PRICE-1/A-P1 status is upgraded.

`invDBeforeRepair_strategyInstant_preservation_impossible` negates the historical
universally quantified pre-InvDBeforeRepair/success/post-InvDBeforeRepair proposition. It follows
from the generated-body receipt-alias witness; no reachability or exploit
claim is added. Thus full all-state preservation of that historical candidate cannot be claimed,
even though full DeployState preservation now
covers every merged entry in the table.


## M4 part 4 work in progress (2026-09-30)

`Inv'` now extends the previous clauses with `CdoNoReceipts`, the full
burn-backed receipt basis of the CDO address equal to zero. `NoOrphanReceipts`
is unchanged. The previous candidate is named `InvBeforeRepair` and its
combined deployment predicate `InvDBeforeRepair`; the alias counterexample
and impossibility theorem now explicitly concern that historical predicate.
`ReceiptAlias.before_not_InvD` excludes its pre-state from the repaired domain.
`CE4Deployed.before_InvD` and `LegacyReset.before_inv'` still hold for the
repaired predicate. Recovery1Full and Invariant now abbreviate the same
shared A-TOK-1 definition in `Source/TokenConsistency.lean`.

A-CDO-SELF-1 is the narrow source call-graph premise
`CdoDoesNotRequestItself`: the CDO entry's `msgSender` observation, represented
by `ContractState.sender`, differs from `thisAddress`. The executable call
context contains the linked responder, rather than the caller observation.
The generated single-entry body does not derive caller reachability. Source
L765/L788 forward the caller as strategy recipient; the only CDO `this.`
calls at L295/L408/L566 target borrower-funding helpers. Strategy token
transfers are CDO-only at L939-L941. This is not an added Solidity guard.

The request frame summaries preserve the new receipt clause for a distinct
recipient (`strategy_requestWithdraw_preserves_ActiveCdoNoReceipts` and
`strategy_requestInstantWithdraw_preserves_ActiveCdoNoReceipts`). This is
component closure. Full instant-request InvD preservation is now proved by
`InstantRequestClosure.strategy_requestInstantWithdraw_preserves_InvD` under
`user ≠ CDO`; normal strategy and CDO request closure remain open. Nonzero witnesses
are named `RequestNonvacuity.instant_nonvacuous`,
`RequestNonvacuity.normal_nonvacuous` and `CdoRequestNonvacuity.nonvacuous`.

Two additional arbitrary-state domain obstructions are kernel witnesses on
the generated strategy bodies, with pre-InvD, successful execution and
post-DeployState retained:

- `ReserveDefaultCE.breaks_InvD`: `reserveDefaultRecovery 1` succeeds on
  `CE4Deployed.before`, with no underlying funds at the strategy, and records
  reserve 1. The source only CDO gate does not itself enforce funding. Its
  CDO source call at L301 follows funds returned after the borrower-transfer
  failure; that history is not asserted by the strategy-entry precondition.
- `SendReserveCE.breaks_InvD`: the strategy holds 100,000,000 underlying,
  its reserve is 100,000,000, both token worlds satisfy full-domain A-TOK-1,
  and all receipt amounts are zero. `sendInterestAndDeposits 100000000`
  succeeds and transfers the backing to the CDO while retaining the reserve.
  The source CDO calls this helper only from `startEpoch` L274; its L238 guard
  rejects `defaulted`, and the normal lifecycle creating the reserve leads
  to default. The witness does not establish that lifecycle reachability.

These are candidate-invariant/call-domain findings, not Solidity exploit
claims. No reserve clause is weakened and no PRICE-1/A-P1 upgrade follows.
Client question for the PR: should strategy closure be stated over the
actual CDO-issued call relation (including funding and recovery lifecycle),
or should a stronger reachable-state predicate and explicit argument
premises be specified for these two entry points? The unconditional
strategy-entry statements under the current InvD are false.

Full entry-point preservation, a nonzero InvD witness for each remaining
entry, episode composition, and the final full-build receipt remain open.


M4 part-4 verified preservation increment: `mintStrategyTokens_preserves_InvD`
and `burnStrategyTokens_preserves_InvD` prove the complete repaired predicate,
for arbitrary input InvD states and actual successful generated entries. No
recipient restriction, postcondition assumption, or numeric hypothesis is
added. The proof composes the merged mint/burn summaries with checked
DeployState preservation and `CdoNoReceipts`; decreasing the CDO's balance
cannot orphan its receipts because their basis is zero. Both entries have
nonzero amount-1 witnesses (`StrategyShareNonvacuity.mint_nonvacuous` and
`burn_nonvacuous`) on `CE4Deployed.before`. All other closure obligations
listed above remain open; this does not establish episode PRICE-1/A-P1.

M4 part-4 non-vacuity increment: `DepositNonvacuity` establishes full repaired
InvD pre-states and generated successes of nonzero amount 1,000,000 for parent
and epoch `depositAA`/`depositBB`. `FundedStopNonvacuity.stop_nonvacuous` proves
the actual public `stopEpoch` succeeds from full repaired InvD, using the
merged stage factorizations. The witness has underlying supply 1,000, strategy
supply and CDO shares 100, expected interest 100 and pending withdrawals 20;
the real borrower transfer funds 120. Its physical AA/BB supplies are empty,
which `EmptyOrCheckpoint` allows. This is a funded successful-entry witness;
it does not prove nonempty-tranche preservation or source reachability.

Remaining closure obligations for the repaired predicate (not completed):

| entry family | full repaired InvD result | nonzero InvD success evidence |
|---|---|---|
| parent and epoch depositAA/depositBB | OPEN | DepositNonvacuity (all four) |
| CDO requestWithdraw | unconditional statement under A-CDO-SELF-1 REFUTED by FutureCdoRequestCE.breaks_InvD; receipt component preserved | CdoRequestNonvacuity |
| CDO depositDuringEpoch | OPEN for other InvD clauses; existing CE-4 refutes A-P1 | cdo_depositDuringEpoch_nonvacuous (amount 1,000,000) |
| CDO claimWithdrawRequest | unconditional statement REFUTED by ClaimPhaseCE.cdo_breaks_InvD | ClaimNonvacuity.normal_cdo_nonvacuous; ClaimPhaseCE pays 200 |
| CDO claimInstantWithdrawRequest | PROVED by InstantClaimClosure.cdo_claimInstantWithdrawRequest_preserves_InvD | ClaimNonvacuity.instant_cdo_nonvacuous |
| CDO stopEpoch | unconditional statement REFUTED by StopPhaseCE.breaks_InvD (APR0 borrower-failure branch) | FundedStopNonvacuity, empty physical tranches |
| CDO stopEpochWithDuration | unconditional statement REFUTED by StopPhaseCE.duration_breaks_InvD (same default branch) | `FundedDurationNonvacuity.duration_nonvacuous`: full repaired InvD pre-state, borrower pull 120, new duration 1 and scaled APR 7; physical tranche supplies empty |
| CDO finalizeDefault | unconditional statement REFUTED by FinalizeReserveCE.cdo_breaks_InvD | FinalizationNonvacuity.cdo_nonvacuous |
| strategy requestWithdraw | unconditional statement under user ≠ CDO REFUTED by FutureAprRequestCE.breaks_InvD; receipt component preserved | RequestNonvacuity.normal_nonvacuous; FutureAprRequestCE amount/principal 1 |
| strategy requestInstantWithdraw | PROVED under user ≠ CDO by InstantRequestClosure.strategy_requestInstantWithdraw_preserves_InvD | RequestNonvacuity.instant_nonvacuous |
| strategy deposit | unconditional statement REFUTED by EpochAdvanceCE | FundingNonvacuity.deposit_nonvacuous (amount 1) |
| strategy mintStrategyTokens / burnStrategyTokens | PROVED | StrategyShareNonvacuity (both) |
| strategy claimWithdrawRequest | unconditional statement REFUTED by ClaimPhaseCE.breaks_InvD | ClaimNonvacuity.normal_strategy_nonvacuous; ClaimPhaseCE pays 200 |
| strategy claimInstantWithdrawRequest | PROVED by InstantClaimClosure.strategy_claimInstantWithdrawRequest_preserves_InvD | ClaimNonvacuity.instant_strategy_nonvacuous |
| strategy collectInstantWithdrawFunds | PROVED by CollectionClosure.strategy_collectInstantWithdrawFunds_preserves_InvD, including amount zero | FundingNonvacuity.instant_nonvacuous (amount 1) |
| strategy collectWithdrawFunds | PROVED by CollectionClosure.strategy_collectWithdrawFunds_preserves_InvD, including amount zero | FundingNonvacuity.normal_nonvacuous (amount 1) |
| strategy prepareStopEpochWithApr0 | unconditional statement REFUTED by AprPrepareCE | AprPrepareCE |
| strategy sendInterestAndDeposits | unconditional statement REFUTED by SendReserveCE | SendReserveCE |
| strategy reserveDefaultRecovery | unconditional statement REFUTED by ReserveDefaultCE | ReserveDefaultCE |
| strategy finalizeDefaultRecovery | unconditional statement REFUTED by FinalizeReserveCE.strategy_breaks_InvD | FinalizationNonvacuity.strategy_nonvacuous |

Every DeployState-only theorem remains a component result. Full repaired InvD
is proved for mint, burn and the distinct-recipient strategy instant request.
The instant proof derives the checked burn/aggregate bounds from successful
execution and the unchecked recipient-addition bound from shared token
consistency. It preserves the complete finite address-domain epoch sum and
unchanged NoOrphanReceipts; no sampled receipt domain or new premise is used. Episode composition and
PRICE-1/A-P1 discharge remain OPEN, including the appropriate client-approved
strategy call domain for the refuted unconditional rows.

M4 part-4 additional checked domain obstruction: `AprPrepareCE.breaks_InvD`
starts with current-epoch APR0 principal 200, matching aggregate principal,
200 backing user strategy shares, the remaining 999,999,800 CDO shares, both
full-domain token conditions, initialized recovery, deployment approvals and
zero CDO receipts. The generated `prepareStopEpochWithApr0 2` succeeds and
retains DeployState. It sets `apr0TotalPrincipal` to zero while leaving the
user's 200 principal in the current epoch. A single-term lower bound on the
complete finite-address Nat sum proves post-`OpenAPR0Accounting` false.

Source assessment: strategy L540 clears the aggregate; it does not increment
the epoch number or settle that user's principal. The CDO `_stopEpoch` calls
this preparation at L362 before the later strategy `deposit` increments the
strategy epoch (strategy L607-611). Thus an invariant required at every
strategy subcall boundary must accommodate this phase; the witness does not
establish a deployed Solidity trace or exploit. The client call-domain
question also covers whether InvD should hold only at complete CDO public
boundaries, or whether a checked phase predicate should govern intermediate
preparation states. No clause is weakened to hide the obstruction.

`FinalizationNonvacuity.cdo_nonvacuous` and `.strategy_nonvacuous` establish
actual nonzero recovery amount 1,000,000 successes from repaired InvD states
for CDO `finalizeDefault` and strategy `finalizeDefaultRecovery`. Their full
InvD preservation remains OPEN.


M4 part-4 further checked domain obstruction: `EpochAdvanceCE.breaks_InvD`
uses the same fully repaired APR0 pre-state as `AprPrepareCE`. The generated
strategy `deposit 0` succeeds, retains DeployState, and increments `epochNumber`
from 0 to 1 because the CDO epoch is running. The aggregate APR0 principal
remains 200 while every per-user principal epoch is 0, so the complete Nat
sum of current-epoch principal is zero. Post-OpenAPR0Accounting therefore
fails. The argument is zero, but the accounting transition and principal
are nonzero; this is separate from the nonzero amount-1 successful deposit
witness. Source L607-610 assumes the preparation phase has already closed
the bucket. A source-reachable deployed trace is not established. Together
with preparation, this exposes both sides of the missing phase invariant.

`ClaimNonvacuity` gives full repaired InvD pre-states and actual generated
successes for both CDO and both strategy claims, with receipt and backing
shares 200 and real funded underlying. `FundingNonvacuity` gives full InvD
pre-states and successful amount-1 strategy deposit, instant collection and
normal collection. These are satisfiability witnesses, with no upgrade to
the OPEN preservation rows.

M4 part-4 checked public-boundary obstruction: `ClaimPhaseCE.breaks_InvD` and
`ClaimPhaseCE.cdo_breaks_InvD` start from the full repaired InvD with initialized
recovery, current-epoch APR0 principal 200, aggregate principal 200, user
strategy shares 200, and actual strategy underlying funds 100,000,000. The
CDO epoch end date is zero. The generated strategy normal claim pays 200,
burns the receipt shares, and clears the user's principal, while leaving
aggregate principal 200 unchanged. The complete finite-address Nat sum of
current-epoch principal is then zero, so OpenAPR0Accounting fails. The public
CDO `claimWithdrawRequest` executes the same strategy call and has the same
post-state. Both results retain DeployState; neither weakens InvD.

Source strategy L319-L350 clears principal in the funded-claim path without
changing aggregate principal. CDO claim L967-L971 forwards msg.sender. The
witness is closed-epoch but still has current-epoch open principal: InvD has
no phase condition excluding it. Normal stop preparation clears the aggregate
before claims, and a later strategy deposit advances the epoch. No deployed
Solidity trace or reachable exploit is established. Client question: should
closed CDO boundaries require no current open APR0 principal, with a separate
checked phase predicate during preparation and strategy calls? The unconditional
normal-claim preservation laws on the present InvD domain are false.

M4 part-4 checked default-stop obstruction: `StopPhaseCE.breaks_InvD` and
`StopPhaseCE.duration_breaks_InvD` start with full repaired InvD, initialized
APR0 aggregate/user principal 200, user strategy shares 200, an authorized
owner caller, epochRunning = 1, and epochEndDate = blockTimestamp = 1,000.
The generated public stop with new APR 7 succeeds through borrower failure
and sets defaulted = 1. APR0 preparation has cleared aggregate principal,
but user principal 200 still has the current epoch stamp. The complete
address sum is at least 200 while the aggregate is zero. DeployState holds
after both public entries; OpenAPR0Accounting fails. The duration wrapper
with duration 1 skips its parameter update on the default branch and has
the same post-state. The separate funded normal-stop witnesses remain valid.

Source strategy L540 clears the aggregate. Successful CDO stop invokes
strategy deposit at L467, which advances the epoch and closes the current
principal sum. The borrower-failure catch at CDO L503-L505 calls default
handling and skips that deposit/epoch advance. This explains why the
intermediate APR0 mismatch survives the public default boundary. No
deployed Solidity trace is established, and no loss-of-funds claim is made.
Client question: must the APR0 bucket invariant distinguish the default
phase (where current stamped receipts remain eligible for default claims)
from the ordinary open-bucket phase? The requested unconditional InvD
stop laws are false on the present domain; no clause is silently weakened.


`FutureAprRequestCE.breaks_InvD` checks a nonzero strategy normal request with
`user ≠ CDO` from full repaired InvD. Initially, user principal 200 is stamped
at future epoch 1, the current epoch is 0, and aggregate principal is 0.
NoOrphanReceipts still counts the 200 principal against 200 user shares,
while the open bucket excludes it. A successful request of amount/principal
1 leaves principal 201 stamped at epoch 1, increments aggregate to 1, and
keeps the complete current-epoch sum zero. Post-DeployState is proved.

This is an arbitrary-domain obstruction, without a reachable Solidity trace.
Source strategy L553 skips settlement when the stamp is at least the current
epoch; L572 replaces the stamp only when old principal is zero. The source
writes principal stamps with the current epoch or zero (L564, L572, L830),
and increments the epoch at L610. Those writes suggest that future stamps
should be excluded by reachability, but that induction is not proved here.
Client question: should the checked domain include a proved epoch-stamp
range invariant, or should normal-request closure explicitly assume that
nonzero APR0 principal has no future stamp? The existing InvD is unchanged,
and no new assumption is silently registered. The corresponding public CDO request law under A-CDO-SELF-1 is separately
refuted below by FutureCdoRequestCE. Closure on a checked reachable epoch-stamp
domain remains OPEN for both requests.


`CollectionClosure.strategy_collectInstantWithdrawFunds_preserves_InvD`
preserves full repaired InvD for every successful generated instant collection,
including amount zero. The nonzero branch derives the actual token-transfer
source-balance guard and uses full-address Nat token consistency to prevent
recipient balance wrap. Backing grows by the transferred amount; reserve is
unchanged. All receipt kinds, the complete instant epoch sum, APR0 accounting,
tranche supplies and CDO checkpoint fields are framed. No new public premise
is added. `FundingNonvacuity.instant_nonvacuous` is the existing nonzero
full-InvD entry witness.


`CollectionClosure.strategy_collectWithdrawFunds_preserves_InvD` now also
preserves full repaired InvD for every successful ordinary collection,
including amount zero. It uses the merged loss-collection factorization:
its accounting prefix changes only pending withdrawals and the per-epoch
loss recovery price (slot 230), followed by the actual token inflow. The
complete receipt and APR0/instant epoch accounting fields are unchanged;
backing cannot decrease. No new public premise is added.
`FundingNonvacuity.normal_nonvacuous` supplies the nonzero full-InvD success
witness. These two collection results do not discharge the remaining CDO
entries, claim/finalization entries, phase domains or episode guarantees.


`InstantClaimClosure.strategy_claimInstantWithdrawRequest_preserves_InvD` and
`cdo_claimInstantWithdrawRequest_preserves_InvD` preserve full repaired InvD from
actual generated success, with no extra public premise. The checked default
receipt subtraction yields basis ≤ aggregate; both burn phases preserve the
unchanged NoOrphanReceipts inequality. Clearing the default epoch receipt and
subtracting its aggregate preserve the complete Fin (2^160) Nat sum. Actual
recovery subtraction and funded-payment reserve guards preserve backing,
including self-transfer recipients. All CDO receipt kinds remain zero, and
APR0/tranche/checkpoint fields are framed. The existing nonzero witnesses are
`ClaimNonvacuity.instant_strategy_nonvacuous` and `instant_cdo_nonvacuous`, each
with receipt/burn basis 200 and underlying backing 100,000,000. Full normal
claims remain refuted on the unqualified phase domain; PRICE-1/A-P1 remain OPEN.


`FinalizeReserveCE` kernel-checks full pre-InvD, actual successful finalization,
post-DeployState and failure of ReserveBound for both strategy and public CDO
entries. The pre-state has epoch claims 200, pending funding 1 and zero strategy
underlying backing. With recovered amount zero, `_defaultPrefundedInstantReserve`
(source strategy L716-L723) returns 199, which finalization adds to the reserve
(L685-L693). The zero-recovery branch skips the token transfer at L706-L709.
Both post-states therefore record reserve 199 backed by zero. No Solidity
reachable trace or exploit is established: the candidate lacks a proved link
between the bookkeeping prefunded portion and actual token backing. The separate
nonzero recovery success witnesses remain `FinalizationNonvacuity.cdo_nonvacuous`
and `strategy_nonvacuous` (recovery 1,000,000). Client question: should a reachable
funding/backing invariant prove this prefunded coverage, or should finalization
closure name an explicit checked funding-phase domain? InvD is unchanged and
no new assumption is silently registered.


`FutureCdoRequestCE.breaks_InvD` extends the future-stamp obstruction to the
actual public CDO `requestWithdraw` entry. It proves full pre-InvD and the
registered A-CDO-SELF-1 no-self-call premise, actual successful request of
1,000,000,000,000,000,000 AA tranche units, post-DeployState and failure of
OpenAPR0Accounting. The pre-state retains future-stamped principal 200 at
stamp 1 while the current epoch is 0; the requester has sufficient AA shares.
After the call the aggregate is 1,000,281, but the complete current-epoch Nat
principal sum remains zero. The source APR0 helper accumulates the net request
amount, and the nonzero previous principal leaves its future stamp unchanged.
The no-self-call premise therefore cannot establish the requested public
closure law by itself. The epoch-stamp range/reachability client question
applies to both strategy and CDO requests. No Solidity reachable trace or
exploit is established, InvD is unchanged, and no new premise is silently
registered. `CdoRequestNonvacuity.nonvacuous` remains the separate successful
nonzero full-InvD request witness.
