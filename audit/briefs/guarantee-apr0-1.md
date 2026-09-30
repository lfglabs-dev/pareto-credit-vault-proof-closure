# APR0-1: generated-model M8 closure

Status: **OPEN** for general reachable-episode closure. The proved clauses
below are in `ParetoCreditVault/Audit/Verity/Source/Apr0Full.lean` and use
merged Steps summaries, not replacement generated bodies. Source pin:
Idle-Labs/idle-tranches `54502d1`; Verity pin `600014d5be3ece57be639d8ec617b9c4736d02cd`;
M8 starts at merged main `9674a31`.

## Owner statement and independent specification

A request retains principal once and receives only its request epoch's
realized-interest share. Repeated settlement, later requests and later
epochs cannot credit it twice. Rounded individual interest sums must be at
most the bucket allocation, with residue identified. APR0 interest can be
positive; interest paid in underlying is distinct from the principal
receipt burn. This statement is preserved; conditional results and examples
below do not replace its unproved general clauses.

`Audit/Spec/Predicates.lean` is unchanged.
`Spec.Apr0PrincipalInterestOnce P credited interest share` means
`credited = P ∧ interest ≤ share`. `Apr0StoredRate` uses the Nat
realized allocation and principal. `Apr0RoundedSumWithinBucket` bounds a
list sum; M8 additionally defines full-address ghost sums directly, without
selecting a participant list.

## Clause table

Theorem names have prefix `Source.Apr0Full` unless noted otherwise.

| Clause | Kernel result and exact scope | Remaining obligation |
|---|---|---|
| Principal move and rate index | `settlement_clears`, `settlement_principal`, `settlement_interest`: nonzero past-epoch principal moves once into the settled word; the sole rate read is indexed by its request epoch. `generated_settlement_once` instantiates the independent predicate for a successful generated settlement with initially zero settled words. Its share argument is the EVM credited amount selected by that rate. | General comparison with the actual realized allocation requires the bucket/code invariant below. |
| Repeated settlement | `generated_second_settlement_no_credit`: any second successful settlement after a successful past-epoch settlement leaves the entire state unchanged. | No extra assumption is used for this conditional successful-call result. |
| Later requests | `generated_later_request_no_double_credit`: a new successful APR0 helper request after settlement preserves both settled words. `generated_other_request_preserves_account` preserves every mapChain word of another address. | Full arbitrary-episode ledger closure remains open. |
| Later epochs | `generated_empty_settlement_no_credit`: once open principal is zero, successful settlement is a no-op at every epoch/rate. `LaterEpoch` executes a second actual generated epoch and checks no extra credit. | General non-future-stamp reachability must be proved. |
| L567–573 stamping investigation | `old_request_restamps`: old principal settles before a new request stamps the current epoch. `current_request_keeps_epoch` preserves the correct current stamp. `generated_request_epoch_safe` proves the result for every successful helper request with a non-future input stamp. | No source counterexample has been established. Non-future stamps for all reachable states are an unproved code-invariant obligation, not an added assumption. |
| Preparation bucket/rate | `generated_preparation_closes` closes a nonempty bucket. `generated_empty_preparation_preserves_rates` preserves every rate when the bucket is empty. Both use the merged preparation branch summaries. | Rate freshness in arbitrary zero-allocation epochs is part of general episode closure. |
| Final APR0 cash/minted stop | `generated_cash_stop_final_apr0`, `generated_minted_stop_final_apr0` use PR #18's final-state corollaries: final bucket is zero and the original epoch's rate equals the preparation rate. Both have complete timed kernel witnesses, including successful borrower-pull readiness. | APR0 combined with override, close or loss is not summarized and remains OPEN. |
| Full-address ghost | `epochPrincipalSum` reads open principal 219/0 only where stamp 219/1 equals the selected epoch, over all `Fin (2^160)` addresses. `Episode.generated_first_request_bucket` proves slot 218 equals that sum after any first successful helper request, for any address and Uint256 amount, following the concrete generated start. | Initializer establishment and inductive preservation for arbitrary requests/stops/claims remain OPEN. |
| Rounding/residue | `full_domain_rounding`, `full_domain_residue` prove the quantified Nat bound and exact nonnegative residue with the actual ghost sum as denominator. `evm_mul_value_le`, `evm_div_value_le`, `evm_single_principal_share` and `committed_single_principal_bound` additionally bound the positive single-principal EVM commit rate/share using `apr0CommitState_rate`; modular arithmetic cannot increase the corresponding Nat amount. | These do not assume or prove arbitrary stored-slot/ghost-denominator equality. The general generated allocation bound is OPEN. |
| Realized independent specification | `Episode.realized_spec`, `MintEpisode.realized_spec` instantiate `Spec.Apr0PrincipalInterestOnce` on actual generated episode pre/post-values and the net allocations computed by merged preparation values. | They are concrete positive realizations, not an arbitrary reachable-episode theorem. |
| Claim basis versus burn | `generated_claim_basis_distinct` uses the merged funded claim summary. Any successful funded claim with nonzero APR0 interest pays a basis different from its receipt burn. | Default/loss/override combinations are not covered here. |
| A7 interaction | `Episode.mid_epoch_setAprs_check` succeeds while the epoch runs; `mid_epoch_setAprs_blocks_preparation` checks preparation reverts and `Contract.run` restores the open bucket. | Optional A7 excludes that manager setter call. It is not assumed by the accounting theorems. |

## Generated kernel episodes and non-vacuity

`Episode.timed_trace`, `MintEpisode.timed_trace` and `LaterEpoch.timed_trace`
record generated start/request/stop/settle successes and genuine increasing
time steps. Request is the generated strategy request hop from CDO
coordinates, not a claim that the public CDO request entry point or a
Solidity replay has been checked. Settlement uses entered strategy
coordinates; the second episode restores the CDO world with `exitHop`.
All stop factorizations are merged equalities. No generated body is
re-derived for these compositions.

| Episode | Timestamps: start → request → stop | APR0 principal / allocated interest | Other checked effects |
|---|---|---|---|
| Cash | 1 → 2 → 12 | 100 / 90; stored epoch-1 rate 9e17 | Final epoch 2; open bucket/principal cleared; second settlement unchanged; funded claim pays 190. |
| Minted | 1 → 2 → 12 | 50 / 50; stored epoch-1 rate 1e18 | Positive active interest 50 is actually minted: strategy supply 100 → 150. APR0 settlement credits 50 / 50. |
| Later epoch | 13 → 14 → 24 | No new allocation; the request is explicitly zero for another address | Actual second stop reaches epoch 3; original settled words remain 100 / 90 and epoch-1 rate remains 9e17. |

The separate positive later helper request records principal 50 at epoch 2
while preserving the previously settled 100/90. No receipt mint is claimed
for that helper-only branch.

Each composed successful-call theorem has a matching kernel witness for
**all** its premises: `generated_settlement_once_witness`,
`request_epoch_safe_witness`, `second_settlement_witness`,
`later_request_witness`, `other_request_witness`, `claim_basis_witness`,
`preparation_closes_witness`, `empty_preparation_witness`,
`cash_final_witness`, `MintEpisode.final_witness`,
`LaterEpoch.no_credit_witness`, and `first_request_bucket_witness`.
`cash_stopInv`/`MintEpisode.stopInv` prove every component of the stop
bundle; pull-ready witnesses quantify over every journal and reduce the
actual generated ERC20 transferFrom. `committed_rate_bound_witness`
connects the positive rate bound to the actual generated preparation.

The ghost base proof uses Finset.univ, derives index uniqueness through
Fin/Address extensionality, and does not evaluate or enumerate a hidden
participant list. Its initially empty account words are kernel facts of
the generated started state for every address.

## Hypotheses and open invariant goals

The generated settlement/request results expose their actual branch tests
and successful-call premises. The initially-zero settled-word case of the
independent predicate is explicit. The preparation/stop results use the
merged `RefinesPareto`, wiring/separation and `StopInv` hypotheses, plus
actual successful borrower funding where the summaries require it. The
funded claim requires strategy/underlying separation and nonzero interest.
No new operational or reachable-state assumption was registered.

PR #17 (`m4/invariant-3`) places `OpenAPR0Accounting` outside A-DEPLOY-1:
slot 218 must equal the full-domain open principal **of the current epoch**.
Old principal waiting for lazy settlement is excluded from that bucket.
M8 proves the first-request base case above and does **not** assume the
general predicate or its inductive closure. A-DEPLOY-1 remains the named
deployment-state assumption whose initializer discharge is open; its APR0
code component is not silently reinstated as an assumption.

The precise unfinished goal is preservation of

```
(s.readSlot 218).val = epochPrincipalSum s (epoch s)
```

across arbitrary successful generated requests/stops/claims, together with
non-future open stamps and fresh current-epoch rate behavior. The merged
request summaries expose modular effects but not the checked-add bounds
needed to turn those effects into Nat-sum preservation; successful generated
epoch advancement likewise needs its checked increment constraint for
non-future-stamp closure. Re-deriving those bodies is excluded by this
mission's instructions. Slot/ghost equality and guard constraints must be
proved rather than supplied as new assumptions.

`EffectBoundary.before_coherent` and `first_generated_success` provide a
coherent bucket after an actual helper request for `2^256 - 1` to address 9.
The raw modular summary of a second request of 1 to address 10 has bucket
zero and positive full-domain current-epoch principal:
`effect_does_not_preserve_nat_accounting`. The actual generated second
helper **reverts**, checked by `generated_request_rejects`. This is a
limitation of an effect-only summary, not a reachable-source counterexample
or a deployment witness. The missing checked-success constraint cannot be
replaced by unconditional preservation of that summary function.

Until these obligations
are discharged, the arbitrary generated realized-allocation bound and full
reachable-episode APR0-1 theorem remain OPEN.

A7 is optional and operational: the manager does not call `setApr`,
`setAprs`, or `setAprsWithBuffer`, and the owner does not call `setMaxApr`,
while the epoch runs. The pinned source
has no such running-epoch guard. The timestamp-3 generated setter witness
leaves principal/bucket 100 and unscaled APR 1; preparation reverts and
rolls back. This explains APR0 stop liveness under A7, not a new
counterexample to the conditional restamping theorem. No APR0 source
finding or corresponding Forge replay is claimed.

## Build and trust evidence

Every new theorem is listed in `Source/AxiomsTrack/Apr0.lean`; permitted
axioms are only propext/Classical.choice/Quot.sound. Implicit variables are
disabled for the new module. The full Spark build of proof commit
`c36cbb7aa78e6be2cf8f900b50cc41a70a512fa1` passed: exit 0, 1455 jobs,
3.129 seconds with the warm cache. Receipt:
`audit/receipts/mission-M8-c36cbb7-build.json`. Its 115 axiom reports
match every theorem declaration and track entry exactly; all use only
propext/Classical.choice/Quot.sound. There are no errors or sorry warnings.
Earlier receipts at 2b04003, 12cc0fe and 02dbbe5 are historical.

## Review caveats (PR #20)

- `Apr0.apr0_once_generated` and `Apr0.claim_basis_distinct_from_burn` are numeric examples that do not execute a generated function; the generated claim result is `Apr0Full.generated_claim_basis_distinct`.
- `generated_settlement_once` has content for the principal clause only: its interest clause compares the credited interest with itself. The interest clause is compared with a realized allocation only in `Episode.realized_spec` and `MintEpisode.realized_spec`.
- `OpenAPR0Accounting` refers to PR #17 (not merged when this brief was written); re-check the name after #17 lands.
