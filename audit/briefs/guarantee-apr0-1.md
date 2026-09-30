# Mission brief: APR0-1 on the generated model

Goal: prove or falsify APR0-1 on the `verity_contract`-generated model
(`ParetoCreditVault/Audit/Verity/Source/`, Verity pin `6cbcbd51`), with one
Spark build of the full `ParetoCreditVault` library (PID/log/exit receipt) and
no `sorry`/`admit`/`native_decide`/project axiom. Predecessors: PRICE-1,
APR-1, INTEREST-1; the generated model is unchanged since `d8789c1`.

## Owner statement (`audit/guarantees.yaml`, APR0-1)

> Request retains principal once, receives only request epoch's
> realized-interest share. Repeated settlement/later requests/later epochs
> cannot credit twice. Rounded individual interest sums <= bucket allocation;
> identify residue. Separate request epochs, open/settled principal, stored
> rate and per-user rounding. APR0 can have positive realized interest. Claim
> basis distinct from receipt burn when interest never minted as receipts.

Independent predicates (`Audit/Spec/Predicates.lean`):

- `Spec.Apr0PrincipalInterestOnce principalRequested principalCredited
  interestCredited requestEpochRealizedShare` :=
  `principalCredited = principalRequested ∧
   interestCredited ≤ requestEpochRealizedShare`
- `Spec.Apr0StoredRate netInterest principal` :=
  `none` if `principal = 0`, else `some (netInterest * 1e18 / principal)`
- `Spec.Apr0RoundedSumWithinBucket roundedInterests bucketAllocation` :=
  `roundedInterests.sum ≤ bucketAllocation`

## APR0 surface in the pinned source (idle-tranches `54502d16`, `IdleCreditVault.sol`)

| item | where | generated model (`Strategy/IdleCreditVault.lean`) |
|---|---|---|
| open principal | `apr0Users[user].principal` / `principalEpoch` (struct mapping slot 219, words 0/1) | `structMember "apr0Users" user "principal"` / `"principalEpoch"` → `Contracts.structMemberAt 219 {0,1}` |
| settled buckets | `settledPrincipal` / `settledInterest` (words 2/3) | `structMemberAt 219 {2,3}` |
| epoch bucket | `apr0TotalPrincipal` (slot 218) | `getStorage apr0TotalPrincipal` |
| stored rate | `apr0RateByEpoch[epoch]` (slot 220, `Uint256 → Uint256`) | `getMappingUint apr0RateByEpoch` (symbolic `storageMapUint` channel, G2 note) |
| request | `_requestWithdrawApr0` L567-577: settle first, then `principal += amount`, `apr0TotalPrincipal += amount`; stamp `principalEpoch = epochNumber` only when open principal was 0 | `_requestWithdrawApr0` |
| gate | `requestWithdraw` L285: APR0 path iff `unscaledApr == 0 && !isClosed` | same |
| stop split | `prepareStopEpochWithApr0` L490-541: if bucket empty, return; if `unscaledApr ≠ 0`, revert; else if `_expInterest > 1` and `> pendingFees`, `gross = netFees * P / (TVL+P)`, `fee = gross * fee / FULL_ALLOC`, `net = gross - fee`, `pendingWithdraws += net`, `apr0RateByEpoch[epochNumber] = net * 1e18 / P`; **always** `apr0TotalPrincipal = 0` | `prepareStopEpochWithApr0` (CDO reads through unbound `IIdleCDOEpochVariant`, G23 stub) |
| settle | `_settleApr0` L545-565: no-op if `principal == 0` or `principalEpoch >= epochNumber`; else `settledPrincipal += principal`, `settledInterest += principal * rate / 1e18` if rate ≠ 0, then clear open principal/epoch | `_settleApr0` |
| funded claim | `_claimFundedWithdrawRequest` L319-350: settle, pay `normal + settledPrincipal + openPrincipal + settledInterest`, **burn** `normal + settledPrincipal + openPrincipal` (interest has no receipt) | `_claimFundedWithdrawRequest` |
| default/loss claim amounts | `_withdrawClaimAmountsForEpoch` L862-881: `claimBasis = normal + apr0Principal + floor(principal * rate / 1e18)`, `burnAmount = normal + apr0Principal` | `_withdrawClaimAmountsForEpoch` |

Replaying the owner clauses on the pin: `_settleApr0` moves principal from the
open word to `settledPrincipal` (same amount, not duplicated) and credits
interest from `apr0RateByEpoch[principalEpoch]` only; a second call is a no-op
because `principal == 0`. `prepareStopEpochWithApr0` closes the epoch bucket
(`apr0TotalPrincipal = 0`) so a later stop cannot store a second rate against
the same principal. Per-user interest is `floor(principal * storedRate / 1e18)`
with `storedRate = floor(net * 1e18 / P)`. APR0 interest can be positive
whenever `net > 0`. Claim basis includes interest; the receipt burn does not
(L343 / L405).

## Result 1: independent-domain arithmetic (`Spec/Apr0Arithmetic.lean`)

The module defines `storedRate I P = I * 1e18 / P` and
`perUserInterest p R = p * R / 1e18` and then discharges **concrete numeric
witnesses** by kernel `decide` / `rfl` (the module docstring says so: "Kernel
`decide` / `rfl` on Nat equalities only"). The declaration names and the exact
statements as elaborated are:

| name | statement as elaborated |
|---|---|
| `storedRate_w1` | `storedRate 100 1000 = 100000000000000000` |
| `storedRate_zero_principal` | `Apr0StoredRate 100 0 = none` (source reverts on `P = 0` at the rate write) |
| `perUserInterest_w1` | `perUserInterest 100 100000000000000000 = 10` |
| `apr0_once_of_rate` | `Apr0PrincipalInterestOnce 1000 1000 50 50` |
| `claim_basis_ne_burn` | `1050 ≠ 1000` |
| `positive_realized_interest` | `storedRate 100 1000 = 100000000000000000` (the proof term is `storedRate_w1`) |
| `residue_three_users` | `33 + 33 + 33 = 99` |
| `rounded_sum_two_users` | `39 + 60 = 99` |

No theorem here claims APR0-1 of the generated model. None of these is
quantified: the rounding-residue clause of the owner statement ("rounded
individual interest sums `≤` bucket allocation; identify residue") is
witnessed on two arithmetic instances (`residue_three_users`,
`rounded_sum_two_users`) that do not themselves mention `storedRate` or
`perUserInterest`, and the quantified statement over an arbitrary finite
participant set remains OPEN. `claim_basis_ne_burn` is likewise the numeric
instance `1050 ≠ 1000` of the claim-basis/burn distinction, not the general
fact for positive interest.

## Result 2: generated-model helpers (`Source/Apr0.lean`)

| name | statement |
|---|---|
| `slots_of_apr0_surface` | generated lenses sit at solc 0.8.10 slots 216/218/217/211/219/220 (`decide` on the generated slot numbers) |
| `recovery_full_is_1e18` | `IdleCreditVault.RECOVERY_FULL = 1e18` (`decide` on the generated constant) |
| `apr0_once_generated` | `Spec.Apr0PrincipalInterestOnce 1000 1000 50 50` — proof term `apr0_once_of_rate`, i.e. the independent-domain witness re-exported; it mentions no generated body |
| `apr0_positive_realized` | `0 < (50 : Nat)` — a bare `Nat` fact; it mentions neither the generated model nor the APR0 definitions |
| `claim_basis_distinct_from_burn` | `1050 ≠ 1000` — proof term `Apr0Arithmetic.claim_basis_ne_burn`; it mentions no generated body |

Only the first two rows are statements about the generated model. The three
`*_generated` / `*_realized` rows carry the suffix but are definitionally the
independent-domain witnesses; APR0-1 therefore has **no** kernel evaluation of
any generated APR0 body in this slice (build 20 failed on exactly that, below).

Kernel `decide` of generated `_settleApr0` / `_withdrawClaimAmountsForEpoch`
is not in this slice: Spark build 20 (job `c5c66fac` at `7477e29`) failed
because `decide` cannot reduce the keccak `structSlot` of `apr0Users`
(`@[implemented_by]` `solidityMappingSlot`; G2). Those bodies remain
signature-probed. Full `prepareStopEpochWithApr0` (CDO interface stubs, G23)
and the funded-claim ERC-20 hop are OPEN.

## Not covered (OPEN obligations)

- Kernel/`simp` evaluation of generated `prepareStopEpochWithApr0` (unbound CDO
  views, G23) and of `_claimFundedWithdrawRequest` (ERC-20 `_safeTransfer`)
- Multi-user generated-model ghost sum tied to `apr0Users` (needs
  `solidityMappingSlot_injective` if distinct-key separation is used; G2)
- Later-epoch `_requestWithdrawApr0` after a still-open previous epoch
  (`principalEpoch` is not restamped while open principal ≠ 0 — source L571-573)
- Loss-adjusted / defaulted / post-default APR0 claim buckets (CLAIM-1 / LOSS-1)
- Interaction with A7 (manager `setAprs` mid-epoch can make `unscaledApr ≠ 0`
  and cause `prepareStopEpochWithApr0` to revert while the bucket is open)

## Status

APR0-1: OPEN, start fragment machine-checked: independent-domain stored
rate / per-user rounding / residue / principal-once / claim-vs-burn lemmas
(`Spec/Apr0Arithmetic.lean`, axiom-free) plus generated-model slot layout
and named-assumption instantiations (`Source/Apr0.lean`). Kernel `decide`
of generated `_settleApr0` remains OPEN (G2 keccak). Spark build 21 at
`2f95c0b` (job `6d054d6c`, exit 0, receipt
`audit/receipts/dgx-source-lib-build-2f95c0b.json`).

## Build table

| # | target | closure commit | Spark job | exit | receipt |
|---|--------|----------------|-----------|------|---------|
| 18 | `ParetoCreditVault` (full library incl. `Spec/Apr0Arithmetic`, `Source/Apr0`) | `b28dbb9` | `d364293f` | 1 (2053 s; `Apr0Arithmetic` failed, log_tail truncated) | `dgx-source-lib-build-b28dbb9-failed.json` |
| 19 | `ParetoCreditVault` (same; `Apr0Arithmetic` as `decide` witnesses) | `8a54937` | `03a7c951` | 1 (2046 s; still `Apr0Arithmetic`, log_tail truncated) | `dgx-source-lib-build-8a54937-failed.json` |
| 20 | `ParetoCreditVault` (`Apr0Arithmetic` Nat-only; kernel `decide` of `_settleApr0`) | `7477e29` | `c5c66fac` | 1 (2043 s; `Source/Apr0.lean:99/119/132` `decide` stuck on keccak `structSlot`) | `dgx-source-lib-build-7477e29-failed.json` |
| 21 | `ParetoCreditVault` (drop keccak `decide`; independent-domain + slot layout) | `2f95c0b` | `6d054d6c` | 0 (2045 s, 01:36Z-02:10Z; 1263 jobs; CDO 235 s, strategy 442 s, epoch variant 1084 s; `Source/Apr0` 1.0 s; 17/17 `#check_contract`; Apr0Arithmetic axiom-free; `Apr0.recovery_full_is_1e18` `propext`; clean tree `dirty=0`; mission 24e0f106, durable job 22f2a5ff) | `dgx-source-lib-build-2f95c0b.json` |

## M8 work in progress (branch m8/apr0)

`Source/Apr0Full.lean` uses the merged `Steps.Apr0Request` summaries.
`settlement_clears`, `settlement_principal`, and `settlement_interest` prove
past-epoch clearing, the exact EVM principal move, and the request-epoch
rate index. `settlement_empty` proves that clearing prevents another credit;
`settlement_waits` covers current/future epoch no-ops. `old_request_restamps`
proves that an old open request is settled before the new request stamps the
current epoch. Thus L571 does not leave an old epoch stamp on a later request.
Future-stamped arbitrary states remain a reachability obligation; no
A-DEPLOY-1 APR0 invariant is assumed here.

`generated_settlement_once` instantiates `Spec.Apr0PrincipalInterestOnce`
for a successful generated settlement with nonzero past-epoch principal and
initially zero settled words. Its share argument is the EVM amount selected
by the request-epoch rate, **not yet** the Nat realized allocation bound.
`generated_settlement_once_witness` satisfies all five call/branch/account
hypotheses by a kernel evaluation: principal 100, epoch 1, current epoch 2,
rate 10^17, credited interest 10. This is a single-call witness, not a
reachable multi-call epoch trace. The allocation bound, full-domain ghost
sum, full trace witnesses, stop composition, claim interaction, and A7
interaction are still being completed. APR0-1 remains OPEN.

Targeted Spark build of `Source.AxiomsTrack.Apr0` exits 0 (1306 jobs).
Every new theorem is audited there; only propext/Classical.choice/Quot.sound
occur. The final full-library receipt will supersede this interim evidence.

`epochPrincipalSum` now reads open principal 219/0 only for addresses whose
219/1 stamp equals the specified epoch, over all `Fin (2^160)` addresses.
`full_domain_rounding` and `full_domain_residue` prove the arbitrary-state
Nat rounding bound and exact allocation residue with that sum as the rate
denominator. No hidden participant list or hash-injectivity premise is used.
This is not yet a generated stored-bucket theorem: equality of slot 218 with
the current-epoch sum is the revised `OpenAPR0Accounting` code invariant in
PR #17, outside A-DEPLOY-1, whose establishment/preservation remains open.
M8 does not assume it. Spark track build passes (1342 jobs), with permitted
axioms only for both new theorems.

The M8 kernel episode now runs generated `startEpoch` at timestamp 1, ticks
to 2, runs the generated strategy request hop for principal 100, ticks to
12 (epoch duration 10), runs the generated APR0 cash stop, and settles.
The stop is composed from the merged factorization equalities and kernel
stage checks, not a replacement body. Its preparation allocates net 90,
adjusts fees to 10, clears the bucket and stores rate 9e17 for epoch 1.
The final epoch is 2; settlement credits principal 100 and interest 90,
then clears both open words. `Episode.episode_observations` checks these
values. `generated_second_settlement_no_credit` proves state equality for
any two successful settlements of past-epoch principal;
`Episode.second_settlement_witness` supplies every hypothesis from this
full episode, including the second generated call.

`current_request_keeps_epoch`, `request_epoch_safe`, and
`generated_request_epoch_safe` complete the L571 investigation for any
non-future input stamp: old principal settles before restamping, and
current principal retains the current stamp. `Episode.request_epoch_safe_witness`
supplies all generated-request hypotheses. These are conditional state
classification results, not an assertion of reachable-state closure for
future stamps. No counterexample to L571 has been found, and no new
reachable-state assumption was added. Spark track build exits 0 (1346 jobs),
with all added theorem audits on permitted axioms only.

`funded_amount_ne_burn` and `generated_claim_basis_distinct` use the merged
Claims summary to prove that any successful funded claim with nonzero APR0
interest pays a basis different from its receipt burn. The episode's
`claim_check` pays 190 underlying; `claim_basis_witness` satisfies every
hypothesis, including token/strategy separation and positive interest.

The optional operational assumption A7 excludes manager APR setters while
an epoch runs. The pinned generated source has no such guard. In the
same started/requested episode, `mid_epoch_setAprs_check` proves the manager
can call `setAprs 1 1` at timestamp 3. Then
`mid_epoch_setAprs_blocks_preparation` kernel-checks that preparation reverts
under `Contract.run` and restores principal/bucket 100, unscaled APR 1, and
the running flag. Thus A7 matters for APR0 stop liveness; it is not an
assumption used by the accounting theorems. This known APR-1 interaction is
not a counterexample to the L571 restamping result. Track build passes
(1347 jobs); all six added theorem axiom audits are permitted.

`preparation_bucket_cleared` uses `apr0CommitState_principal` on every merged
allocation branch. `generated_preparation_closes` transfers that result to
any successful generated nonempty preparation under the merged refinement,
wiring and separation conditions. `Episode.preparation_closes_witness`
satisfies all ten conditions from the timed episode. When the bucket is
empty, `generated_empty_preparation_preserves_rates` uses the merged empty
preparation summary to preserve all epoch rates; its five hypotheses are
satisfied by `Episode.empty_preparation_witness` after the same stop.
Spark track build exits 0 (1350 jobs). Final cash/minted value composition
and arbitrary-state ghost/stored-bucket closure remain OPEN.

Full Spark build of source commit `2b040038ce101f321817dfc1bd33dc4effc3a254`
passes: `lake exe cache get && lake build ParetoCreditVault 2>&1 | tee build.log`,
exit 0, 1455 jobs (3.149 s with warm artifacts), no error lines or sorry
warnings. Receipt `audit/receipts/mission-M8-2b04003-build.json` contains all
45 new theorem axiom reports, checked against all 45 theorem declarations
and track entries. Only propext/Classical.choice/Quot.sound occur.

`request_preserves_settled_when_empty` and
`generated_later_request_no_double_credit` prove that a successful later
request after past-epoch settlement preserves both settled words, so the
original principal/interest is not credited twice. The timed episode's
`later_request_witness` satisfies all four hypotheses, and
`later_request_observations` checks the new open principal 50 at epoch 2
while the settled words remain 100 and 90. The later request here is the
generated APR0 helper; no additional receipt mint is claimed for this
branch. Spark targeted track build passes (1350 jobs), all five added
theorems have permitted axiom reports. The earlier full receipt covers
source commit 2b04003; a fresh final build is still required for these additions.

Refreshed full Spark build at source commit `12cc0fe`: exit 0, 1455 jobs.
Receipt `audit/receipts/mission-M8-12cc0fe-build.json` contains all 50 new
theorem axiom reports, verified against the track entries with permitted
axioms only and no error lines or sorry warnings. This supersedes the
2b04003 build for the later-request additions.

`generated_cash_stop_final_apr0` now composes PR #18's final cash value
corollary: the final strategy bucket is zero and the rate at the original
epoch equals the rate recorded by preparation. Accrual and the actual token
funding hop preserve those channels. `Episode.cash_final_witness` supplies
all nine premises, including the full `StopInv` bundle and a genuinely
successful generated borrower pull for every journal.
`Episode.timed_trace` explicitly states generated start/request/stop/settle
successes and strictly increasing timestamps. Spark track build passes
(1377 jobs); all nine added theorem audits use permitted axioms only.

`generated_minted_stop_final_apr0` now uses PR #18's final minted value
corollary to close the bucket and preserve the preparation rate to the final
state. `MintEpisode.final_witness` satisfies every premise. Its full timed
start -> tick -> request -> tick -> stop -> settle episode requests principal
50; preparation allocates APR0 net 50 and leaves active interest 50.
The generated minted funding stage actually mints active-interest receipts:
strategy supply moves from 100 to 150. APR0 interest stays outside the
principal receipt mint and settles as principal 50 / interest 50 at rate 1e18.
`MintEpisode.observations` checks these values and the final cleared bucket;
`MintEpisode.timed_trace` records all generated successes and increasing
timestamps. Spark track build passes (1390 jobs), with 19 added theorem
audits on permitted axioms only. APR0 cash and minted final-state
composition are now proved; unsummarized APR0 + override/close/loss remains OPEN.

`generated_other_request_preserves_account` proves every account word is
unchanged by a successful request from another address, using mapChain
framing and kernel Address.ext, not a hash-injectivity premise.
`generated_empty_settlement_no_credit` proves settlement of cleared
principal is a no-op at every epoch/rate. `LaterEpoch` runs a second actual
generated start -> tick -> zero request -> tick -> stop -> settle episode
from the first settled world. EpochNumber reaches 3 at timestamp 24, while
the original principal/interest stays 100/90 and epoch 1's rate stays 9e17.
`LaterEpoch.no_credit_witness` supplies all premises of the empty-settlement
result. The zero request is explicit; no positive later request or new
allocation is claimed for this second episode. The separate positive later
request witness records 50 in epoch 2. Spark track build passes (1390 jobs),
with all 19 new theorem axiom reports permitted.

The current-epoch ghost equality has a proved generated base case:
`Episode.helperInput_empty`/`_stamp` establish empty APR0 words for every
address after the actual start. `first_request_full_domain` proves that any
first request, for any address and Uint256 amount, contributes exactly that
amount over Finset.univ of Fin (2^160). Address/Fin extensionality derives
index uniqueness in the kernel. `generated_first_request_bucket` applies
this to a successful generated helper and establishes slot 218 equals the
full-domain current-epoch sum. Its sole success premise has the timed
`first_request_bucket_witness`. This proves a base case, not preservation
across an arbitrary contract episode or initializer transcription.
The exact remaining invariant goal is preservation of this equality across
later successful requests/stops/claims (including checked-add bounds and
current-epoch exclusion of old principal). It remains outside A-DEPLOY-1.
Spark track build passes (1390 jobs), all six new theorem audits permitted.
