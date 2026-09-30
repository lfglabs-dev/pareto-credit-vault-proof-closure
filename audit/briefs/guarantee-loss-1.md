# Mission brief: LOSS-1 on the generated model

Goal: prove or falsify LOSS-1 on the `verity_contract`-generated model
(`ParetoCreditVault/Audit/Verity/Source/`, Verity pin `6cbcbd51`), with one
Spark build of the full `ParetoCreditVault` library (PID/log/exit receipt) and
no `sorry`/`admit`/`native_decide`/project axiom. Predecessors: PRICE-1,
APR-1, INTEREST-1, APR0-1; the generated model is unchanged since `d8789c1`.

## Owner statement (`audit/guarantees.yaml`, LOSS-1)

> Successful registered-loss stop: pending+active loss=L. Pending allocation
> floor(L*Q/(A+Q)) for actual eligible active A and pending Q; remainder
> active, BB first. Old funded receipts not charged again. Establish actual
> computed bases/updates, not free helper inputs. Preserve zero-basis,
> rejected-loss and zero-price cases.

Independent predicate (`Audit/Spec/Predicates.lean`):
`Spec.ExplicitLossAllocation loss pendingQ activeA pendingAllocation
activeAllocation` :=
`activeA + pendingQ > 0 ∧
 pendingAllocation = loss * pendingQ / (activeA + pendingQ) ∧
 pendingAllocation + activeAllocation = loss`.
The zero-basis case is excluded because the source rejects it.

## Loss surface in the pinned source (idle-tranches `54502d16`)

| item | where | generated model |
|---|---|---|
| pending basis `Q` | `pendingWithdraws` (IdleCreditVault slot 211) | `getStorage pendingWithdraws` |
| active basis `A` | `_lossActiveBasis` L468-484: minted mode `balanceOf(idleCDO) + expectedEpochInterest`; cash mode `getContractValue` ± net expected interest, then performance fee on gain above saved AA+BB NAV | `_lossActiveBasis` (unbound `IIdleCDOEpochVariant`, G23 stub) |
| split | `previewLossAdjustedWithdrawFunds` L440-460: `L==0` returns `(Q,0)`; `Q==0` reverts if `L>A` else `(0,L)`; else requires `defaultRecoveryInitialized`, reverts if `L ≥ A+Q`, else `pendingLoss = L*Q/(A+Q)`, `pendingToFund = Q - pendingLoss`, `activeLoss = L - pendingLoss` | `previewLossAdjustedWithdrawFunds` |
| stop wiring | `_stopEpoch` L393: `(_pendingWithdraws, _lossAmount) = previewLossAdjustedWithdrawFunds(_lossAmount)`; L410 `collectWithdrawFunds(_pendingWithdraws)`; L496-500 if active loss ≠ 0, `burnStrategyTokens` then `_forceUpdateAccounting` | `_stopEpoch` (`tryExternalCall` G14) |
| recovery price | `collectWithdrawFunds` L411-430: if funded `< Q`, `price = funded * 1e18 / Q`, revert if `price==0`, `pendingWithdraws=0`, `lossRecoveryPriceByEpoch[epochNumber]=price` | `collectWithdrawFunds` |
| BB first | `_virtualPriceAux` L330-332: `totalBBLoss = max(-lastNAVBB, totalGain)` (totalGain negative), AA gets the remainder | `_virtualPriceAux` |
| old funded | already-funded receipts have left `pendingWithdraws`; the haircut writes only `lossRecoveryPriceByEpoch` for the current epoch's pending bucket | `lossRecoveryPriceByEpoch` slot 230 |
| claim | `_claimLossAdjustedWithdrawRequest` L789-801: pay `claimBasis * price / 1e18` | `_claimLossAdjustedWithdrawRequest` |

Replaying the owner clauses on the pin: pending allocation is exactly
`floor(L * Q / (A + Q))` with `A = _lossActiveBasis` (not a free helper
input of the CDO) and `Q = pendingWithdraws`. The remainder `L - pendingLoss`
is the active loss burned at L496-500 and then priced BB-first. `L == 0`
does not haircut. `L ≥ A+Q` and `Q==0 ∧ L>A` revert (`NotAllowed`). A
recovery price that rounds to 0 reverts (indistinguishable from "no
loss-adjusted epoch"). Already-funded receipts are not in `pendingWithdraws`
and are not rewritten by the haircut.

## Result 1: independent-domain arithmetic (`Spec/LossArithmetic.lean`)

| name | statement |
|---|---|
| `pending_split_w1` | `floor(100 * 300 / 1000) = 30` |
| `remainder_w1` | pending 30 + active 70 = 100 |
| `explicit_loss_w1` | `Spec.ExplicitLossAllocation 100 300 700 30 70` |
| `pending_zero_all_active` | `Q = 0` ⇒ pending 0, active `L` (source still requires `L ≤ A`) |
| `residue_floor` | `floor(10 * 1 / 3) = 3`, remainder 7 |
| `bb_first_absorbed` | BB NAV 40 absorbs active loss 30; AA 0 |
| `bb_first_overflow` | BB NAV 40, active loss 70 ⇒ BB 40, AA 30 |
| `recovery_price_w1` | `270 * 1e18 / 300 = 9e17` |
| `recovery_price_zero` | `0 * 1e18 / 300 = 0` (the rejected zero-price word) |
| `aa_only_absorbs_all` | `lastNAVBB = 0` ⇒ AA takes the whole active loss |

No theorem here claims LOSS-1 of the generated model.

## Result 2: generated-model helpers (`Source/Loss1.lean`)

| name | statement |
|---|---|
| `slots_of_loss_surface` | pending 211, recovery-price map 230, initialized 231, epoch 216, idleCDO 205, lastNAVAA/BB 222/223 |
| `recovery_full_is_1e18` | `IdleCreditVault.RECOVERY_FULL = 1e18` |
| `explicit_loss_generated` | `Spec.ExplicitLossAllocation 100 300 700 30 70` |
| `preview_zero_loss_keeps_pending` | generated `previewLossAdjustedWithdrawFunds(0)` returns `(Q, 0)` |
| `bb_first_waterfall` | generated `_virtualPriceAux`: BB gain −40, AA gain −30 on a 70 loss with `lastNAVBB = 40` |
| `aa_only_absorbs_generated` | AA-only vault: AA gain −70 |

Kernel `decide` of generated `_lossActiveBasis` / full `_stopEpoch` is not
in this slice: `_lossActiveBasis` reads the CDO through unbound
`IIdleCDOEpochVariant` (G23 stub), and full `_stopEpoch` previously hung
Spark (INTEREST-1 job `6c91944e`). Those bodies remain signature-probed.

## Not covered (OPEN obligations)

- Kernel/`simp` evaluation of generated `_lossActiveBasis` (G23 unbound CDO
  views) and of the full `_stopEpoch` loss path (`tryExternalCall` G14,
  `burnStrategyTokens`, `_forceUpdateAccounting`)
- Minted-interest vs cash-mode active-basis difference on the generated
  compilation model
- Multi-user pending bucket ghost sum tied to `withdrawsRequestsByEpoch`
  (G2 `solidityMappingSlot_injective` if distinct-key separation is used)
- Instant-withdraw pending (`pendingInstantWithdraws`) vs normal pending
- Interaction with APR0 open principal inside the pending basis
- Post-default / CLAIM-1 haircut-once of loss-adjusted receipts

## Status

LOSS-1: OPEN, start fragment machine-checked: independent-domain split /
remainder / BB-first / recovery-price / zero-price lemmas
(`Spec/LossArithmetic.lean`) plus generated-model slot layout, named-assumption
`ExplicitLossAllocation` instantiations, kernel witnesses of zero-loss
preview and BB-first `_virtualPriceAux` (`Source/Loss1.lean`). Full generated
`_stopEpoch` / `_lossActiveBasis` / `collectWithdrawFunds` remain OPEN
(G23/G14; collect needs `reentrancy_trusted` call context and an ERC-20 hop).
Spark build 22 at `ce987dd` (job `2655037d`, exit 0, receipt
`audit/receipts/dgx-source-lib-build-ce987dd.json`).

## Build table

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| 22 | `ParetoCreditVault` (full library incl. `Spec/LossArithmetic`, `Source/Loss1`) | `ce987dd` | `2655037d` | 0 (2050 s, 02:56Z-03:30Z; 1265 jobs; CDO 236 s, strategy 442 s, epoch variant 1091 s; `Source/Loss1` 1.3 s; 17/17 `#check_contract`; LossArithmetic axiom-free; `Loss1.recovery_full_is_1e18` `propext`; kernel witnesses `propext`/`Classical.choice`/`Quot.sound`; clean tree `dirty=0`; mission 948aba97, durable job cc04754e, runner pid 91752) | `dgx-source-lib-build-ce987dd.json` |

## M6 progress: registered-loss non-vacuity

`Source/Loss1Full.lean` uses the merged step summaries and PR #18 values
at `d4ce6a9`. `Witness.bases` checks actual prefix A=181, Q=20 and preview
(funded=19, active loss=19) for L=20. `Witness.explicitAllocation` instantiates
the independent predicate with those computed bases and preview values.
`Witness.composedHypotheses` establishes every cash composition hypothesis
simultaneously, including RefinesPareto, StopInv, wiring, zero APR0 principal,
cash selector, borrower pull readiness, and the successful generated stop.
The witness is kernel checked; axiom output contains only propext,
Classical.choice and Quot.sound. Spark targeted track build exited 0 (1357 jobs).

This is a concrete witness, not the universally quantified LOSS-1 closure.
Receipt ghost-sum linkage, universal split safety, full waterfall composition,
old funded receipts, rejection/zero-price cases and minted non-vacuity remain
open. Loss with interest override and loss with APR0 remain open because the
merged loss-path summaries cover interest=0 and APR0 principal=0 only.

### Collection-stage receipt and price preservation

`Loss1Full.collect_receipt` proves every successful generated
`collectWithdrawFunds` preserves each symbolic `mapChain` record.
`collect_fullDomain_sums` transports both `normalReceiptSum` and
`instantReceiptSum`, defined over the entire `Fin (2^160)` address domain
using the actual normal 226 and instant 228 mapping channels. No mapping-slot
injectivity assumption or requester list is used. `collect_oldPrice` preserves
all recovery multipliers except the current epoch's, using the generated
collection summary. These statements quantify over arbitrary successful
collection states with the existing strategy/underlying non-aliasing wiring.

`Witness.collection_nonvacuous` supplies a successful partial collection of
19 against Q=20, at the actual collection input of the L=20, A=181, Q=20
full loss stop. `collection_differentEpoch` inhabits the different-epoch
hypothesis. Spark targeted axiom-track build exited 0 (1362 jobs), with only
propext, Classical.choice and Quot.sound across all 13 new theorem entries.

These are collection-stage results. The equality between pending Q and the
open receipt ghost sum, and transport through the complete stop, remain open.
PR #18 is now merged into main at `9674a31`; M6 has merged that main commit.

### Partial collection guards

`collect_partial_nonzero` proves every successful generated partial collection
has a nonzero computed recovery price. `collect_zeroPrice_rejected` rules out
any successful poststate when that price is zero. `collect_partial_initialized`
proves the actual recovery-initialization flag is nonzero. These results use
the merged collection CPS factorization and checked stage summaries, without
reopening the generated body. `Witness.collection_partial` inhabits the
successful partial-funding selector at the concrete nonzero loss stop;
`collection_zeroPrice_case` inhabits the rejection antecedents at its
collection input by funding zero against Q=20. Spark targeted Loss track build
exited 0 (1362 jobs); all 21 theorem audits use only the three allowed axioms.

These guard results are about collection. The registered-loss preview's
zero-basis/excess-loss rejection and full-stop propagation remain open.

### Full cash-stop burn and repricing composition

`cash_repricing` proves the final AA/BB NAV and price equations for every
successful generated cash loss stop under the merged scope, wiring, refinement,
zero-interest, zero-APR0-principal and borrower-pull hypotheses, with nonzero
computed active remainder. Its accounting input is constructed from the actual
prefix, preview, borrower pull, funding and settlement states; the preview's
active remainder is burned before forced accounting. The poststate uses the
merged `uaNewNavAA`, `uaNewNavBB`, `uaAA`, `uaBB` and shutdown summaries.
`Witness.composedHypotheses` plus `cashRemainder_nonzero` inhabit every premise
simultaneously at the nonzero L=20, A=181, Q=20 full generated cash stop.
Spark targeted track build exited 0 (1362 jobs); all 23 audits use only allowed
axioms. These exact accounting equations do not yet establish the natural-number
BB-first loss inequalities or the universal independent allocation predicate.

### Nonzero minted-loss stop

`MintedWitness.run` composes the merged generated stage factorizations into
a successful minted registered-loss stop, including live borrower pull,
partial collection, strategy-interest mint, fee-share mint, active burn and
forced accounting. `MintedWitness.bases` kernel checks actual A=200, Q=20,
L=20, preview funding=19 and active remainder=19. `explicitAllocation`
instantiates the independent predicate with those actual computed values.
`composedHypotheses` establishes all minted composition premises
simultaneously (refinement, StopInv, wiring, zero APR0 principal, nonzero minted
selector, borrower pull readiness and complete generated success). Every stage
check uses kernel decision; the targeted Spark build exited 0 (1363 jobs),
with all 39 new theorem audits on the allowed axioms only.

The minted non-vacuity obligation is now discharged. Universal independent
allocation and the receipt-basis equality remain open in both representations.

### Minted repricing and actual entry pending basis

`mint_repricing` gives the four final tranche NAV/price equations after burning
the actual computed preview remainder in every successful zero-interest,
zero-APR0-principal minted loss stop under the merged refinement, StopInv,
wiring and borrower-pull hypotheses. `MintedWitness.composedHypotheses` and
`remainder_nonzero` jointly inhabit all these premises with L=20, A=200, Q=20.
`pendingBasis_entry` identifies Q with actual entry strategy pendingWithdraws
slot 211 in both cash and minted representations: the normal loss prefix
preserves that scalar and does not replace it with pendingInstantWithdraws.
Targeted Spark build exited 0 (1363 jobs); all 42 theorem audits are allowed.
The natural-number split, BB-first inequalities and receipt-basis equality
remain open; exact repricing equations are not advertised as those clauses.

### M6 full-library build receipt

Spark `lake exe cache get && lake build ParetoCreditVault` exited 0 at
`b6457af2994b46d410759e694c75396f5e103dcd` on 2026-09-30 (1455 jobs,
6.298 seconds with the warm cache, zero errors and zero sorry warnings).
All 42 new Loss-track theorem audits contain only the allowed axioms.
Receipt: `audit/receipts/mission-M6-b6457af-build.json`, including the complete
Loss axiom transcript and build-log SHA256. This receipt certifies the current
partial proof set; it does not close the remaining semantic obligations.

### Ledger linkage obstruction under the raw stop-summary premises

`Witness.entryReceipt_zero` and `entryReceiptSum_zero` prove every normal
receipt word and the full-address-domain ghost sum are zero in the existing
successful L=20, A=181, Q=20 cash-stop witness. `entryLedger_mismatch` proves
Q is unequal to that sum for every epoch. Together with
`Witness.composedHypotheses`, this is a kernel counterexample to deriving the
ledger equality from the merged stop premises alone. It is not a reachable
protocol counterexample: deployment reachability or an inductively established
open-receipt accounting invariant has not been proved for this state.
`entryReceiptSum_channel` identifies this parked-world sum with the actual
strategy mapChain view; there is no independent ghost allocation.

Exact remaining ledger goal: establish pendingWithdraws as the appropriate
open normal receipt sum (with lazy APR0 principal and already-funded buckets
classified correctly) from the permitted deployment/reachable-state facts,
and transport it through the successful generated stop. A-DEPLOY-1 is the
permitted deployment assumption; no substitute ledger assumption is introduced.

Exact remaining allocation goal: extract from successful registered-loss
preview the checked addition/multiplication bounds, loss rejection guard and
subtraction bounds, then prove Spec.ExplicitLossAllocation over Nat for the
actual A/Q and returned funding/active remainder. The merged value summary
alone does not expose those bounds; the generated body is not re-derived here.

The ledger-obstruction targeted Spark build exited 0 (1363 jobs); all 46
new theorem audits list only propext, Classical.choice and Quot.sound.

### M6 clause audit after the main merge

| Owner clause | Kernel evidence so far | Remaining obligation |
|---|---|---|
| Actual active A and pending Q | `activeBasis`, `pendingBasis`, `pendingBasis_entry`; cash/minted `bases` witnesses; `cash_explicitAllocation`, `minted_explicitAllocation` | Nonzero APR0 and override paths remain outside the merged summaries |
| Pending floor and pending + active = L | `preview_explicitAllocation`, `cash_explicitAllocation`, `minted_explicitAllocation`; both `allocationNonvacuous` witnesses | Proved on the zero-override, zero-APR0-principal summary domain |
| Active remainder burned and repriced | `cash_repricing`, `mint_repricing`, simultaneous cash/minted witnesses | BB-first inequalities for the actual net negative accounting gain |
| Old funded receipts not charged again | `cash_receipts`, `mint_receipts` preserve all mapChain records through complete stops; `collect_oldPrice` preserves old multipliers at collection | Full-stop old recovery-price preservation and open/funded classification remain open |
| Full-domain mapChain ledger | `cash_fullDomain_sums`, `mint_fullDomain_sums` preserve both sums through complete stops; `entryReceiptSum_channel` identifies real mapping | Establish Q equality to the correct open-bucket sum on permitted reachable states |
| Normal versus instant pending | `pendingBasis_entry`; distinct full-domain normal/instant channels | Normal open-bucket ledger classification, including previously funded epochs |
| APR0 open principal | Stop compositions explicitly require principal slot 218 = 0 | Nonzero APR0 stays open; no summary-backed loss+APR0 closure claimed |
| Zero-price rejection | `collect_zeroPrice_rejected`, `collection_zeroPrice_case` | Propagate rejection through the complete stop |
| Zero-basis and excessive-loss rejection | `preview_zeroBasis_rejected`, `preview_excessLoss_rejected`; `Witness.zeroBasisHypotheses`, `excessBasisHypotheses` inhabit every guard premise | Preview rejection is proved; complete-stop guard propagation remains open |
| Loss with override | No composed theorem | Remains open |

The salvaged `DualWitness` proofs passed the Spark Loss-track build (1363
jobs). `run` and `composedHypotheses` establish a successful nonzero cash
loss stop with both tranche supplies nonzero. `retainedBB` and
`unconditionalBB_debit_false` show that BB NAV need not fall by the active
remainder when accounting's net gain is positive (NAV 162 versus saved NAV
100). This is a warning against an unconditional debit formula, not a claim
that the source's negative-gain waterfall is wrong or that this state is
reachable.

PR #17 is still open. Its A-DEPLOY-1 `Invariant.DeployState` predicate contains
deployment wiring, underlying/strategy token consistency, recovery
initialization and deployment allowances. It does **not** assert pending
scalar equality with open receipt buckets. The existing ledger mismatch has
not been certified as satisfying A-DEPLOY-1 or as reachable, and therefore
remains a proof-interface obstruction rather than a protocol finding. No
new ledger or reachability assumption is introduced.


### Universal allocation on the summarized registered-loss paths

`preview_explicitAllocation` extracts the checked addition, multiplication,
division and both subtraction bounds from successful generated preview. It
proves the independent Nat predicate for actual `_lossActiveBasis` A and
actual pending slot 211 Q, using Q minus returned funding as the pending
allocation and the returned remainder as active allocation. A nonzero loss
and successful zero-pending preview imply A is positive; with pending, the
checked denominator is positive. No wrapped product or subtraction is used
as a Nat identity without the source's checked-operation success evidence.

`cash_explicitAllocation` and `minted_explicitAllocation` compose this result
through the merged stop segmentation, normal preparation summaries,
management-fee accrual and actual strategy preview hop. They quantify over
all successful stops satisfying refinement, StopInv, existing wiring,
APR0 principal zero, the cash/minted selector and nonzero registered loss,
with override argument zero. Borrower-pull readiness is unnecessary for
this preview allocation clause. `Witness.allocationNonvacuous` and
`MintedWitness.allocationNonvacuous` supply every premise simultaneously
and apply the universal theorems to the nonzero full-stop witnesses.

`preview_lossBound` also exposes the source's rejection guard: with Q zero,
L is at most A; with Q nonzero, L is strictly less than A+Q.

`Witness.entryToken_words` and `entryToken_inconsistent` exclude the raw
ledger-mismatch witness by the A-DEPLOY-1 underlying-token component
(already available as `Recovery1Full.TokenConsistency`, copied verbatim
from PR #17): borrower balance 1000, totalSupply zero. This is not a
reachable counterexample. Excluding that witness does not prove the
ledger equality for deployment-consistent reachable states; the open
receipt invariant still needs establishment and preservation.

### Universal-allocation full build receipt

Spark `lake exe cache get && lake build ParetoCreditVault` exited 0 at
`8baaff11aa09f1cf53113204f6c9f978abddb3ec` (1457 jobs, 73.470 seconds,
zero error lines and zero sorry warnings). All 78 Loss-track audits were
present in the full build transcript and used only propext,
Classical.choice and Quot.sound. Receipt:
`audit/receipts/mission-M6-8baaff1-build.json`. This certifies the universal
allocation, guard bounds, non-vacuity and witness-exclusion proof set;
it does not certify the still-open ledger and full-path receipt clauses.


### Complete-stop receipt transport and preview rejection

`cash_receipts` and `mint_receipts` use the merged generated `_stopEpoch`
storage summaries to preserve every symbolic strategy mapChain word through
the entire zero-override, zero-APR0-principal registered-loss stop, under
the existing refinement, StopInv, wiring, representation selector and
borrower-pull-readiness premises. `ReceiptFrame` checks each summary effect,
including preparation, borrower transfers, partial collection, fee payments,
strategy/tranche mints, epoch completion, active burn and forced accounting.
The only key separation is constructor separation in the symbolic storage
model and the existing contract-address wiring; no hash or mapping-slot
injectivity axiom is used.

`cash_fullDomain_sums` and `mint_fullDomain_sums` lift pointwise preservation
to normal and instant sums over every address in `Fin (2^160)` at every epoch.
Both `receiptsNonvacuous` witnesses satisfy all composed premises together
and apply the universal receipt/sum results to successful nonzero full stops.
These theorems preserve the actual ledger. They do not establish that the
entry scalar Q equals the correctly classified open ledger sum.

`preview_zeroBasis_rejected` and `preview_excessLoss_rejected` exclude every
successful generated preview on zero actual total basis or excessive loss.
`Witness.zeroBasisHypotheses` and `excessBasisHypotheses` supply every
refinement, address-wiring, nonzero-loss and rejection selector premise in
actual generated strategy coordinates; their rejection conclusions follow
from the universal theorems. The excessive witness uses A=181, Q=20 and
L=201; the zero-basis witness uses the empty normal-stop world and L=1.
Targeted Spark Loss-track build: exit 0, 1396 jobs, allowed axioms only.
