# Pareto Credit Vault mandatory properties

Status: all seven properties OPEN. The sole machine-readable guarantee registry is `guarantees.yaml`; its original statements are copied exactly from the SHA-checked owner brief. Independent formal predicates for all seven properties are DECLARED in `ParetoCreditVault/Audit/Spec/{Units,Predicates}.lean` (declared only: no theorem claims any of them for any implementation). Gate-1 APR setter/live-reader and finalizeDefault/claim rollback bodies exist under `ParetoCreditVault/Audit/Verity/` as infrastructure; they do not discharge any property clause.

## Client-fixed domain (answers of 2026-09-18, see `audit/assumptions.yaml`)

AA-only vaults are the PRIMARY domain (no live vault has a junior tranche; all
live vaults except Bastion are upgraded to the pinned code). The BB path is
still modeled faithfully and every result is also stated for it as a
SECONDARY result. The prefunded and programmable-borrower variants are out of
scope and results do not transfer to them. `isInterestMinted` only ever
changes from cash to minted (A6); `bufferPeriod` is fixed after the first
epoch (A5); the strategy rescue is never used (A4). APR-1 is delivered as a
counterexample on the pinned source plus a theorem under A7 (no APR setter
call during a running epoch); the client intends to add that guard later.
All seven properties stay OPEN until machine-checked.

## Units and domain under development

Underlying balances and NAV use underlying smallest units. Tranche supplies use 18 decimal units. Strategy receipts use underlying decimals. APR uses `1e18` per percentage point (100e18 denotes 100%); allocation percentages use 100000 and recovery/APR0 rates use 1e18. Epoch indices remain full uint256 keys and participant identities remain full addresses.

The domain begins at a well-formed initialized accounting checkpoint and covers the included episode and resulting claims over arbitrary finite eligible participant sets and sequences. Checkpoint mapping/aggregate consistency must be maintained through transitions, not re-assumed at every call. A concrete independent checkpoint predicate is still OPEN.

Saved price, virtual price, and NAV per share are separate observations. Deposits may change supply; ordinary zero-delta accounting may retain saved prices while forced accounting recomputes NAV per share. Exact price-times-supply equality is not a checkpoint assumption.

## Outcomes

### PRICE-1 — Price preservation and permitted reductions.

For initialized nonempty tranches, included epoch/accounting transitions do not reduce tranche prices except manager-registered loss or hard-default finalization. NAV updates, saved prices and virtual observations follow share/NAV and rounding policy. Distinguish saved/virtual, empty/wiped, ordinary/forced accounting, supply changes. Include relevant fees/deposits/write-offs. Derive coherent checkpoint relationship rather than unjustified exact NAV/price equality. Prove useful non-loss lemmas on independent domain, but if other reductions exist reproduce them and retain primary counterexample; weaker lemmas do not establish original exception restriction.

**Evidence: OPEN — primary counterexample machine-checked on the generated model (CE-1, management-fee accrual reduces `priceAA` in an ordinary accounting step; `Source/Price1.lean`, witnesses `ce1_step_succeeds_without_shutdown` / `management_fee_reduces_priceAA` / `ce1_exists_reduction` and the refutation `price1_exception_restriction_refuted`) and quantified non-loss/checkpoint lemmas on the independent domain (`Spec/PriceArithmetic.lean`); brief `audit/briefs/guarantee-price-1.md`; Spark build 11 at `b9344ff` (job 9ce49f65, exit 0; receipt `audit/receipts/dgx-source-lib-build-b9344ff.json`), first attempt build 10 at `cfa573e` (job 2761f67d, exit 1, parse error `Source/Price1.lean:136`; receipt `audit/receipts/dgx-source-lib-build-cfa573e-failed.json`). The symbolic non-loss theorem on the generated `_virtualPriceAux`, the BB path, forced accounting after a loss and the wiped-tranche `priceAA = 0` branch remain OPEN.**

**Revised statement (client proposal, 2026-09-23): "prices only go down after a registered loss, a default, or management-fee accrual."** Predicate `Spec.PricePreservationWithFees`, instantiated on the generated `_updateAccounting` step as `Price1.price1RevisedStatement` (the fee exception is the positive `unclaimedFees` increment of the generated `_accrueManagementFee` on the pre-state; the performance fee is not counted). **OPEN**: CE-1 falls inside the new exception (`ce1_is_management_fee_accrual`, `ce1_within_revised_exceptions`, T3), and without a management fee the step keeps `priceAA` (`no_management_fee_no_accrual`, `no_management_fee_keeps_priceAA`, T3); no general theorem yet. Spark full build of lake build ParetoCreditVault at Verity pin b51e5b72 (2026-09-23T20:21Z-20:55Z, exit 0, 2086 s, 1267 jobs, 17/17 #check_contract, 0 sorry, axioms propext/Quot.sound/Classical.choice only; incremental rebuild after adding the HopWitness axiom lines exit 0 in 5 s; receipt audit/receipts/spark-pr2441-b51e5b72-build.json).

### APR-1 — Current-epoch APR stability.

Once epoch starts, APR inputs USED for calculations stay fixed; next-epoch updates cannot alter running-epoch interest. Include all relevant strategy setters/readers, not only cached expected interest. Prior pin setters lacked running-epoch guard: recheck and replay FIRST. Do not assume managers refrain from permitted calls then claim enforced lock. Any no-in-epoch-update assumption visible, original counterexample retained.

**Evidence: OPEN — delivered as planned: primary counterexample machine-checked on the generated model (CE-APR-1, the manager's `setApr` moves the APR used for calculations while `isEpochRunning = 1`; `Source/Apr1.lean`) plus the theorem `apr_used_stable_under_A7` over the explicit `A7Step` surface; brief `audit/briefs/guarantee-apr-1.md`; Spark build 14 at `0555927` (job 91f4ab9f, exit 0; receipt `audit/receipts/dgx-source-lib-build-0555927.json`); replayed on the pinned Solidity at `6fc5bd2` (`tests/solidity/Apr1Counterexample.t.sol`, 6/6 pass, forge exit 0; log `tests/solidity/forge-test-run.log`, receipt `audit/receipts/local-forge-replay-6fc5bd2.json`).**

**Update 2026-09-23 (client direction: prove the APR stays fixed assuming no APR setter is called during a running epoch).** At Verity pin `b51e5b72`: `setAprsWithBuffer_rejected_caller_rolls_back` (T1) adds `setAprsWithBufferByOther` to `A7Step`; build-time `#guard` checks over the generated `IdleCreditVault.spec` (T4) show that only `setApr` writes `lastApr` and only `setAprs`/`setAprsWithBuffer` reach it, with no computed-slot write or raw Yul. Under A7 the APR used for calculations is fixed for the epoch (T1 on `A7Step`, T4 structural for the rest of the surface); CE-APR-1 stays primary; status OPEN. Spark full build of lake build ParetoCreditVault at Verity pin b51e5b72 (2026-09-23T20:21Z-20:55Z, exit 0, 2086 s, 1267 jobs, 17/17 #check_contract, 0 sorry, axioms propext/Quot.sound/Classical.choice only; incremental rebuild after adding the HopWitness axiom lines exit 0 in 5 s; receipt audit/receipts/spark-pr2441-b51e5b72-build.json).

### INTEREST-1 — Correct epoch interest/settlement.

Start, permitted adjustments and stop use specified APR scaling/duration/signed adjustments/rounding. Balances, active NAV, withdrawal liabilities and fees reconcile without double attribution or counting recalled principal as interest. Include expected interest, override, close-pool sentinel, cash-funded/minted-interest modes, relevant mid-epoch deposits/write-offs and nonzero fees. No separate fee-bounds audit. Principal-backed strategy tokens ≠ current cash. Preserve division order. Prior start pendingFees + max(calcInterest(NAV)+signedAdjustment,0), then clear adjustment: verify current formula AND producers/consumers, not isolated arithmetic.

**Evidence: OPEN — start fragment machine-checked on the generated model: theorems `calcInterestWithApr_faithful` / `calcInterest_faithful` (APR scaling/duration/rounding/division order for all states) plus kernel witnesses `calc_witness` / `calc_witness_truncation` and independent-domain `Spec.CorrectEpochInterest` instantiations `start_formula_positive_adjustment` / `start_formula_clamped_negative` / `start_formula_small_negative`; brief `audit/briefs/guarantee-interest-1.md`; Spark build 17 at `d5ae666` (job 7164a369, exit 0; receipt `audit/receipts/dgx-source-lib-build-d5ae666.json`). Full generated `startEpoch` kernel evaluation, stop-side and mid-epoch clauses remain OPEN.**

### APR0-1 — APR-zero principal/interest once.

Request retains principal once, receives only request epoch's realized-interest share. Repeated settlement/later requests/later epochs cannot credit twice. Rounded individual interest sums <= bucket allocation; identify residue. Separate request epochs, open/settled principal, stored rate and per-user rounding. APR0 can have positive realized interest. Claim basis distinct from receipt burn when interest never minted as receipts.

**Evidence: OPEN — start fragment machine-checked: independent-domain stored-rate / per-user rounding / residue / principal-once / claim-vs-burn lemmas (`Spec/Apr0Arithmetic.lean`) plus generated-model slot layout and named-assumption instantiations (`Source/Apr0.lean`); kernel `decide` of generated `_settleApr0` remains OPEN (G2 keccak); brief `audit/briefs/guarantee-apr0-1.md`; Spark build 21 at `2f95c0b` (job 6d054d6c, exit 0; receipt `audit/receipts/dgx-source-lib-build-2f95c0b.json`).**

### LOSS-1 — Explicit-loss allocation.

Successful registered-loss stop: pending+active loss=L. Pending allocation floor(L*Q/(A+Q)) for actual eligible active A and pending Q; remainder active, BB first. Old funded receipts not charged again. Establish actual computed bases/updates, not free helper inputs. Preserve zero-basis, rejected-loss and zero-price cases.

**Evidence: OPEN — start fragment machine-checked: independent-domain split / remainder / BB-first / recovery-price lemmas (`Spec/LossArithmetic.lean`) plus generated-model slot layout, named-assumption `ExplicitLossAllocation` instantiations and kernel witnesses of zero-loss preview / BB-first `_virtualPriceAux` (`Source/Loss1.lean`); full generated `_stopEpoch` / `_lossActiveBasis` remain OPEN (G23/G14); brief `audit/briefs/guarantee-loss-1.md`; Spark build 22 at `ce987dd` (job 2655037d, exit 0; receipt `audit/receipts/dgx-source-lib-build-ce987dd.json`).**

**Update 2026-09-23:** with G23/G24/G15 fixed (Verity pin `b51e5b72`), the generated `_lossActiveBasis` runs with the faithful responder: `HopWitness.lossActiveBasis_reads_cdo_generated` (T3, decoys in the strategy world). Spark full build of lake build ParetoCreditVault at Verity pin b51e5b72 (2026-09-23T20:21Z-20:55Z, exit 0, 2086 s, 1267 jobs, 17/17 #check_contract, 0 sorry, axioms propext/Quot.sound/Classical.choice only; incremental rebuild after adding the HopWitness axiom lines exit 0 in 5 s; receipt audit/receipts/spark-pr2441-b51e5b72-build.json).

### RECOVERY-1 — One-time backed default finalization.

Requires default, cannot finalize twice. Counts each eligible contribution/basis once, establishes reserve/common multiplier, updates active NAV/prices. Include active gross backing, applicable interest, current normal/APR0 receipts, applicable instant receipts, already reserved eligible funds, partially funded instant claims. Exclude old funded claims from recovery basis while preserving backing. r=floor(R0*10^18/T), T>0. Actual AA/BB basis and rounding/remainder assignment, not independently rounding both. Zero/subprecision/par/above-par recovery and waived fees. Equal ratio means shared multiplier over defined bases, not identical original-deposit percentages.

**Evidence: OPEN — start fragment machine-checked: independent-domain multiplier / zero-subprecision-par-above-par / basis-and-reserve-composition / shared-multiplier witnesses and the `OneTimeDefaultFinalization` instantiation (`Spec/RecoveryArithmetic.lean`, axiom-free) plus generated-model slot layout, `RecoveryMultiplier` instantiations and kernel witnesses of the double-finalization guard, the reserve-accrual lock and the two basis readers on their no-instant branch (`Source/Recovery1.lean`); brief `audit/briefs/guarantee-recovery-1.md`; Spark build 24 at `d1bd2ef` (job 0bd63358, exit 0; receipt `audit/receipts/dgx-source-lib-build-d1bd2ef.json`), first attempt build 23 at `65f3819` (job e2cf9946, exit 1; receipt `audit/receipts/dgx-source-lib-build-65f3819-failed.json`). The full generated `finalizeDefaultRecovery` success path (`_defaultActiveInterestBasis` / `_defaultBBBasis`, G23; `_safeTransferFrom` ERC-20 hop, G14) remains OPEN, and the independent-domain results are concrete numeric witnesses, not quantified lemmas.**

**Update 2026-09-23:** `HopWitness.defaultBBBasis_reads_cdo_generated` (T3): the generated `_defaultBBBasis` reads the CDO NAVs and split through real hops (Verity pin `b51e5b72`). Spark full build of lake build ParetoCreditVault at Verity pin b51e5b72 (2026-09-23T20:21Z-20:55Z, exit 0, 2086 s, 1267 jobs, 17/17 #check_contract, 0 sorry, axioms propext/Quot.sound/Classical.choice only; incremental rebuild after adding the HopWitness axiom lines exit 0 in 5 s; receipt audit/receipts/spark-pr2441-b51e5b72-build.json).

### CLAIM-1 — Complete single-use claims/reserve protection.

From settlement/finalization every eligible included entitlement has successful claim path under INDEPENDENT token/execution conditions. Payment consumes correct receipt at most once and preserves others' entitlement/backing. Cover old funded,current normal/APR0,applicable instant,loss-adjusted,post-default,mixed old/current where permitted,zero-payout clearing. Post-default requests already haircut; no second haircut. Repeated claims may revert/return0, never repay same entitlement.
For arbitrary finite eligible recovery sequences:
 remainingReserve + cumulativeRecoveryPayouts = initialRecoveryReserve
 strategyUnderlyingBalance >= remainingReserve
plus sufficient backing for other remaining eligible liabilities. Derive solvency from finalization/allocation, never assume all future claims funded. Old funded cannot spend recovery reserve; recovery cannot exhaust cash for other accounted funded liabilities. Dust need not be distributable; no inclusion/token-availability promise.
Arbitrary finite participant sets and ghost sums TIED to real mappings; consistency at initial checkpoint preserved through episode, never re-assumed per step. No silent one-address/mode/epoch restriction where overlapping source states possible: model, counterexample or disclosed restriction.

**Evidence: OPEN — start fragment machine-checked: independent-domain reserve-conservation (incl. exhausted / dust / old-funded), recovery-payout formula, two-step sequence, post-default no-second-haircut and single-use lemmas (`Spec/ClaimArithmetic.lean`) plus generated-model slot layout, `RecoveryReserveConservation` instantiations and kernel witnesses `transfer_zero_is_noop` / `funded_zero_is_noop` / `recovery_overdraw_reverts` on the actual generated transfer bodies (`Source/Claim1.lean`); the quantified arbitrary-sequence statement, the `strategyUnderlyingBalance >= remainingReserve` episode invariant (G14 hop), the full generated claim bodies (G2/G14) and the liveness half remain OPEN; brief `audit/briefs/guarantee-claim-1.md`; Spark build 28 at `ed1f30f` (job 3655cd41, exit 0; receipt `audit/receipts/dgx-source-lib-build-ed1f30f.json`) and Gate-4 fresh-checkout build 29 at `74d9bf9` (job 664d96dd, exit 0; receipt `audit/receipts/dgx-source-lib-build-74d9bf9-freshcheckout.json`); the reserve/payout invariants are replayed on the pinned Solidity at `6fc5bd2` (`tests/solidity/Claim1Invariants.t.sol`, 6/6 pass, forge exit 0; log `tests/solidity/forge-test-run.log`, receipt `audit/receipts/local-forge-replay-6fc5bd2.json`), which corroborates the fragment without discharging any OPEN clause.**
