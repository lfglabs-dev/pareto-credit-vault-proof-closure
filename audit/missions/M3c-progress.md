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
