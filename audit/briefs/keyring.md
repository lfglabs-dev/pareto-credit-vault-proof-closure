# KR: arbitrary read-only keyring oracle

A-M3a-1 is retired in favour of A-KEYRING-STATIC for the entry summaries and DeploymentWiring only. Residual: about 35 downstream results (Invariant *_preserves_fee / *_preserves_receipts / *_preserves_recoveryInitialized, *_can_break_Inv witnesses, ~25 Steps/Projections lemmas, Interest1Stop, PR #22 InvD deposit theorems) still assume keyring = 0 on the legacy model; no bridge theorem yet. CdoRequestClosure.cdo_requestWithdraw_preserves_cdoNoReceipts and cdo_requestWithdraw_preserves_foreign_stampRange (plus cdo_requestWithdraw_receipt_nonvacuous) also use the legacy zero-keyring model and have no oracle-aware counterpart. The new B1 Invariant.epoch_depositAA_not_running, epoch_depositBB_not_running, epoch_depositAA_preserves_runningPaused and epoch_depositBB_preserves_runningPaused; epoch_depositAA_preserves_distinctTranches / BB, epoch_depositAA_preserves_epochNumber / BB, epoch_depositAA_preserves_ledger / BB, epoch_depositAA_preserves_reserve / BB, epoch_depositAA_preserves_nonprice / BB and their strengthened/ledger/nonprice nonvacuity witnesses also retain the zero-keyring specialization. The new generated entry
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
