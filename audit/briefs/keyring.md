# KR: arbitrary read-only keyring oracle

Work in progress. The legacy step summaries still require A-M3a-1;
this brief does not retire that hypothesis before the generalized entry
proofs and witnesses have compiled.

`Source/Keyring.lean` registers `IKeyring.checkCredential` at every target
through the pinned Verity `withViewLinks` mechanism, which evaluates the
responder using `Contract.hopCallView`. The context takes
`allowed : Nat → Address → Bool` and a separate arbitrary failure predicate.
Neither credential validity nor availability is assumed. The link decodes
exactly two ABI words, emits a Boolean word, and preserves the complete
state even when it reverts. Other registered deployment links retain their
existing responder.

The checked `static_frame` theorem allows only the executable call journal
and returndata to change. `static_answer` identifies the selected Boolean;
`static_revert` restores the caller snapshot on oracle failure. Each theorem
is printed in `Source/AxiomsTrack/Keyring.lean`.

The proposed narrow modelling assumption A-KEYRING-STATIC is that this
Solidity `external view` call and its subcalls execute under EVM STATICCALL
semantics, faithfully represented by the registered view boundary. EIP-214
propagates the static flag and raises an exception on attempted storage,
log, creation, destruction, or value-transfer changes:
https://eips.ethereum.org/EIPS/eip-214 . This assumes no particular keyring
implementation, policy, whitelist, admin, credential lifetime, or answer.
It is a modelling boundary, not a new Lean axiom.

Compatibility: `Cdo/IdleCDOEpochVariantKeyring.lean` is a generated inherited
variant of the existing transcription with one added deferred IKeyring
binding. It adds no storage or entry body. Inheritance re-elaborates the
existing source bodies with the registered boundary and threads the caller's
context through the keyring helper and wallet gate. The legacy generated
base and its keyring-zero proofs remain available; `Source/Invariant.lean`
and the Verity pin are unchanged.

The generated model, wallet-gate proof, and all six policy-18 nonzero-keyring
witnesses have passed on Spark. True answers admit deposit, mid-epoch deposit,
and requestWithdraw. False answers revert all three and restore the complete
input snapshot. The new axiom track also audits every generated theorem of
the inherited model, including its equation lemmas.

Remaining: generalized deposit AA/BB,
depositDuringEpoch, and requestWithdraw summaries and frames; keyring-zero
compatibility; downstream wiring proofs; final retirement of
A-M3a-1 in the assumption/guarantee registries and RN-2; full-head build and
receipt; one PR.

Liveness remains conditional: an expired or blacklisted credential can
block requestWithdraw for an existing lender. `keyringAllowWithdraw` is
never read in the audited Solidity, so it supplies no escape hatch. A
false or reverting answer proves no eventual withdrawal guarantee.
