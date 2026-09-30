# M3c claims and default proof closure

Branch: `m3c/steps-claims`. Verity pin: `600014d5be3ece57be639d8ec617b9c4736d02cd`.
Main integration: `bb833a0355ce00647a93b0bbaf2896a720608143`.

The claims module proves success and frame summaries for funded, post-default,
defaulted, and loss-adjusted withdrawal claims, their normal/instant public
dispatchers, and both CDO wrappers. Named projections describe receipts,
burn/mint, reserves, recovery flags, balances and allowances. The funded witness
uses the canonical executable context and pays one underlying word while
burning one strategy word.

`reserveDefaultRecovery_success` and `finalizeDefaultRecovery_success` give
exact reserve and recovery postconditions, with channel, share, balance and
allowance projections. Checked arithmetic bounds and branch guards come from
successful execution.

`finalizeDefault_success` gives `CdoFinalizePost`: authorization preserves the
world, donation skimming has the exact `skimState`, strategy recovery has
`RecoveryFinalPost`, and the final world is the pure accounting seed, forced
accounting update, epoch tail and zero-APR write, up to journals. It composes
main's checked M3b accounting, skim and APR summaries. Public projections expose
AA/BB NAV and prices, recovery token movements, epoch modes, fees and harvest.
The harvest result refers to the final execution timestamp.

The public finalizer requires the faithful executable context, existing CDO
invariant and `CdoWired` deployment address separation/link facts. It introduces
no accounting, arithmetic, zero-fee or skip-check assumptions: the generated
caller establishes those facts. The forced-update summary accounts for both
shutdown and restored skip-check behavior.

Every theorem in Claims is printed by `AxiomsTrack/Steps.lean`. No `sorry`,
`admit`, unchecked casts or new axioms are used. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted in dependency output.

Validation completed on Spark at proof commit `561cf96`:
`lake exe cache get && lake build ParetoCreditVault 2>&1 | tee build.log`
returned exit 0 in 705 seconds, with 1,320 jobs. There were zero error lines
and zero sorry warnings. All 872 Steps dependency outputs (including all 201
Claims theorems) contain only permitted axioms, or are empty.

Receipt: `audit/receipts/mission-M3c-561cf96-build.json`.
Complete dependency output: `audit/receipts/mission-M3c-561cf96-axioms.txt`.
The receipt records the frozen proof commit, source hashes and build-log hash.
No M3c entry-point proof remains open.


## M3c part 2

Branch `m3c/steps-claims-2` starts at merged main `9d19109`. The original M3c
branch is closed and receives no further pushes.

- `RecoveryPayment` and `_transferDefaultRecovery_success` now include, for
  nonzero payments, `amount ≤ reserve`, `user ≠ 0`, and `amount ≤` the actual
  strategy underlying balance. The zero branch is unchanged. The public
  `claimWithdrawRequest_reserve` exposes the same bounds for
  `withdrawRecoveryPayout`, rather than incorrectly bounding its funded payout
  by the recovery reserve. Its reserve and token-balance bounds also hold at
  zero.
- `RecoveryFinalPost` now includes the original not-finalized guard, CDO
  defaulted guard, nonzero recovery-source guard, and nonzero total recovery
  basis. The total basis is calculated on the deterministic lazy-initialization
  snapshot of the pre-state. The source guard applies to nonzero recovery.
- `FundedPost` now carries the epoch eligibility condition under
  `RefinesPareto` and strategy/CDO separation. It is indexed by the executable
  context, and public `WithdrawClaimPost` carries that context. The older world
  summary is retained separately for arbitrary contexts.
- `CdoFinalizePost` and `finalizeDefault_seedBound` expose the successful
  checked subtraction: returned BB NAV does not exceed the strategy-token
  balance in the actual post-skim/post-recovery seed.
- Four public witnesses use one concrete deployment world and the canonical
  `Links.paretoCtx`, together with `RefinesPareto`, `CdoInv`, and `CdoWired`.
  Strategy programs run in its native strategy-hop view with the CDO as
  sender. Normal and instant claims each pay one word; recovery and CDO default
  each collect one word from a nonzero source with allowance one. The strategy
  recovery witness returns BB NAV zero. Each witness is an independent execution from the pre-state. All
  four passed kernel evaluation; no native proof shortcut is used.

The NAV/price projection remains relative to the intermediate world in the
successful generated execution. Its four equations are exact functions of
`q`, the post-skim/post-recovery `defaultAccountingSeed` with the forced skip
flag. The existential authorization/skim/recovery states are constrained by
`Jrnl`, pure `skimState`, and the strengthened `RecoveryFinalPost`; they are
not additional execution assumptions. This statement is not advertised as a
closed formula solely in the original CDO pre-state. M3b's merged accounting
summary is still composed by `forceAccounting_success`.

Standalone checks passed for the faithful eligibility guard, finalizer guards,
payout bounds and all four public witnesses. Witness scalar slots use the
parked `contractSlot` channel; addresses and mappings use `scoped`. Their
execution certificates are checked separately before attaching the deployment
facts, avoiding expensive repeated evaluation in a direct value predicate.

Full Spark validation passed at proof commit `7765047` with
`lake exe cache get && lake build ParetoCreditVault 2>&1 | tee build.log`:
exit 0, 1,371 jobs, 541 seconds, zero error lines and zero sorry warnings.
All 893 Steps dependency outputs contain only the three permitted axioms or
are empty. All 100 tracked Lean/build input files matched the frozen commit.

Receipt: `audit/receipts/mission-M3c-2-7765047-build.json`.
Complete dependency output: `audit/receipts/mission-M3c-2-7765047-axioms.txt`.
The requested guards, bounds and four public witnesses are complete; the
NAV/price statement retains the precise relative form described above.
