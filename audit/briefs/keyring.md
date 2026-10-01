# KR: arbitrary read-only keyring oracle

A-M3a-1 is **RETIRED** for the named downstream safety/accounting residuals. KR2 adds arbitrary-oracle counterparts in new files; the protected `Source/Invariant.lean` and `Source/Deployment.lean` remain unchanged. Historical zero-keyring declarations are retained for compatibility.

The new generated entry
family supports live keyrings without assuming valid credentials or a
particular keyring implementation. The old generated model and its
zero-keyring statements remain available for compatibility.

`Cdo/IdleCDOEpochVariantKeyring.lean` inherits the source transcription and
adds one deferred IKeyring binding. It introduces no storage or handwritten
entry body. Verity re-elaborates the inherited bodies with the registered
credential boundary and threads the caller's context through the wrapper
and wallet gate. This preserves the old signatures used by the protected
`Source/Invariant.lean`, which is unchanged. The Verity pin is unchanged.

`Keyring.context base allowed fails` extends the existing deployment context
with `IKeyring.checkCredential` at every target. `allowed : Nat → Address →
Bool` is arbitrary; the independent failure predicate is also arbitrary.
The registered adapter ABI-decodes policy and user, emits either Boolean
word, or reverts. Its body preserves the complete state on both outcomes;
`withViewLinks` evaluates it through `Contract.hopCallView`. `context_refines`
proves that the extension preserves every other existing deployment link.

A-KEYRING-STATIC is the narrow modelling boundary that the Solidity
`external view` interface executes under EVM STATICCALL semantics, including
its subcalls. [EIP-214](https://eips.ethereum.org/EIPS/eip-214) propagates the
static flag and raises an exception on prohibited state changes, including
storage writes and logs. The executable call journal and returndata may
change; persistent storage, balances, logs and caller identity do not.
A propagated revert restores the complete caller snapshot. This is no new
Lean axiom and assumes no whitelist, policy, admin, credential lifetime,
availability, or positive answer. Contexts may be chosen independently for
each entry call.

The new results live in `ParetoCreditVault.Audit.Verity.Source.Keyring`:

| Entries | Successful execution and storage frames |
| --- | --- |
| `_deposit`, `depositAA`, `depositBB` | `epochDeposit_success`, `epochDepositAA_success`, `epochDepositBB_success`, and corresponding `_frame` theorems |
| `depositDuringEpoch` | `depositDuringEpoch_success`, `depositDuringEpoch_frame` |
| `requestWithdraw` | `cdo_requestWithdraw_success`, `cdo_requestWithdraw_frame` |

Each success summary adds `keyring = 0 ∨ allowed policyId msg.sender = true`
and retains every original return, path-condition and merged-state
conclusion. The same original write sets frame every other storage key.
The Boolean and failure functions are universally quantified; success
discharges the admission condition, rather than assuming it. The original
`RefinesPareto`, deployment wiring, alias exclusions and numeric/path
conditions remain as before. Kernel-checked generated-helper equalities in
`KeyringHelpers.lean` allow reuse of the existing accounting tail proof.

`epochDeposit_zero`, `epochDepositAA_success_zero`,
`epochDepositBB_success_zero`, `depositDuringEpoch_success_zero`,
`cdo_requestWithdraw_success_zero` and `wallet_zero` retain the old
zero-keyring statement shapes on the new generated family. Existing legacy
Steps proofs compile unchanged. Oracle-aware downstream counterparts added
in `KeyringClosure.lean` are `epochDepositAA_preserves_deployment`,
`epochDepositBB_preserves_deployment`,
`depositDuringEpoch_preserves_deployment` and
`cdo_requestWithdraw_preserves_deployment`. They reuse Invariant's existing
state lemmas; no existing downstream proof file was edited.

`KeyringWitnesses.lean` supplies six generated-entry witnesses with keyring
13 and policy 18. For deposit AA, mid-epoch AA deposit and AA withdrawal,
`*_allowed_witness` proves success for an always-true oracle and
`*_denied_witness` proves revert with complete rollback for an always-false
oracle. Both sides use the same nonzero-keyring input state. Evaluation uses
`decide +kernel`. `static_revert` additionally proves arbitrary oracle
failure harmless at the view boundary for every state.

`Source/AxiomsTrack/Keyring.lean` prints every new explicit theorem and every
new inherited-model theorem, including generated equation lemmas. The
required full build and its exact axiom output are recorded under
`audit/receipts/mission-KR-*-build.json` and the accompanying `-axioms.txt`.
No unfinished proof placeholders or additional Lean axioms are used.

Liveness remains conditional: an expired or blacklisted credential can
block requestWithdraw for an existing lender. `keyringAllowWithdraw` is
never read in the audited Solidity, so it supplies no escape hatch. Neither
a false nor a reverting oracle entails eventual withdrawal. Existing
modelling gaps, including G28's signed-adjustment undercoverage, and the
original guarantee statuses are unchanged; this work does not claim full
invariant closure or remove other scope hypotheses.

## KR2 downstream closure

The bridge uses the exact shared accounting summaries already proved from
the two generated entry families. `KeyringBridge.epochDepositAA_success`,
`epochDepositBB_success`, `depositDuringEpoch_success` and
`cdo_requestWithdraw_success` discard only the admission conjunct of KR's
summaries, leaving the legacy conjunction shapes on the **original** input
state, with its arbitrary keyring configuration retained. These statements
make no zero-keyring assumption. The base CreditVault deposit bodies have no
wallet gate; their summaries are reused through `Keyring.context_refines`.

Six public-entry `*_transfer` theorems take a `SummaryConsumer`: a predicate
of the return and post-state that is preserved by `Jrnl`. A proof of the
predicate on the explicit accounting post-state therefore applies to every
successful generated oracle-aware run. This is the bridge used for the
listed accounting/safety observations. `Jrnl` abstracts events, calls and
returndata; this work does **not** prove raw-state equality with a legacy run
on an erased keyring, or transfer arbitrary observations of these abstracted
channels. In particular, a live keyring may add a STATICCALL journal entry.
The explicit accounting states are the existing legacy Steps specifications,
not replacement executable entry bodies.

`KeyringBridge.KeyringKey` covers the
keyring address, policy id and the unused withdrawal flag. Seven frame
corollaries, including internal epoch `_deposit`, prove these keys unchanged
on success. KR's `credentialLink_frame` and `static_frame` justify the
read-only link boundary under A-KEYRING-STATIC. Failure and false answers
remain arbitrary; no positive answer is assumed in universal statements.

| New module | Residual results covered |
| --- | --- |
| `KeyringBridgeInvariant` | Epoch AA/BB fee, receipts and recovery initialization; mid-epoch fee, receipts and recovery initialization; CDO request fee/recovery initialization, CDO-no-receipts and foreign APR0 stamp range; deployment wiring |
| `KeyringBridgeBase` | AA/BB base deposit deployment, fee, receipts and recovery initialization with an oracle-extended context |
| `KeyringBridgeReserve` | `depositDuringEpoch_preserves_ledger`, `depositDuringEpoch_preserves_reserve`, `depositDuringEpoch_preserves_nonprice`; generated-body deployment/cash Hoare frames |
| `KeyringBridgeProjections` | All 23 Projections declarations formerly taking `hkey`: 16 CDO request and 7 mid-epoch deposit channel results, including the shared storage projection |
| `KeyringBridgeInterest` | Oracle-aware deposit/request constructors, `interestStep_sound`, `interestTrace_sound`, `start_trace_correctEpochInterest`, and cash/minted settlement composition; every call independently chooses its context and oracle |

`KeyringBridgeWitnesses` and `KeyringBridgeNonvacuity` check nonzero amounts
with keyring **13**, policy **18**, and the always-true oracle for base AA/BB,
epoch AA/BB, mid-epoch AA/BB and AA requestWithdraw. Each non-vacuity theorem
instantiates the return and accounting-summary conclusion as well as success
and the nonzero address. The BB mid-epoch state supplies an existing BB NAV
and supply with coherent aggregate strategy NAV; an empty BB tranche cannot
serve as a nonzero mid-epoch success witness.

`KeyringBridgeConfig.config_Phase4InvD` proves that installing this live keyring
preserves the ten-clause Phase4InvD predicate; `config_InvD` additionally transports
running/paused and distinct tranches. `KeyringBridgeInvWitnesses` adds
`depositDuringEpoch_Phase4InvD_nonvacuous` and `requestWithdraw_Phase4InvD_nonvacuous`
with nonzero keyrings. `depositDuringEpoch_can_break_Phase4InvD` checks CE-4 again
on the oracle-aware generated contract, starting in Phase4InvD with keyring 13 and
ending outside Phase4InvD. A live, admitting credential does not repair the
checkpoint defect. Other historical `*_can_break_Inv` witnesses need only
one state to refute their universal candidate claims, so their zero-keyring
inputs remain sufficient counterexamples; they impose no scope condition on
the new universal safety results.

Every new explicit theorem is included in `Source/AxiomsTrack/Keyring.lean`.
The single KR2 full-build receipt records the final source commit and the
complete axiom output; its receipt-only commit leaves the proved source tree
unchanged. No additional execution hypothesis or Verity pin change is made.

M4-8 integration: A-M3a-1 is **PARTIALLY RETIRED** for strengthened InvD. Remaining sites: Invariant.epoch_depositAA_preserves_ledger, epoch_depositBB_preserves_ledger, epoch_depositAA_preserves_reserve, epoch_depositBB_preserves_reserve, epoch_depositAA_preserves_nonprice, epoch_depositBB_preserves_nonprice, and their legacy strengthened/ledger/nonprice existential witnesses. Eight new arbitrary-oracle counterparts in InvariantRunningKeyring cover not_running, runningPaused, distinctTranches and epochNumber for AA/BB. The legacy universal declarations remain compatibility results; the six listed obligations have no strengthened arbitrary-oracle counterpart yet.
