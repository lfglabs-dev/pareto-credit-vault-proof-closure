# M4-8 plan (controller review of draft PR #26 at ec56fd3, 2026-10-01)

Pushed work is sound but partial. Inv' = Phase4Inv' + running_paused + tranches_distinct (no loss-price
clause yet). Full InvD PROVED: strategy mint/burn, request/requestInstant, collect/collectInstant,
strategy+CDO claimInstant; CDO depositAA/BB (credit + epoch) PROVED on all non-price clauses; controls
preserve running_paused. No Phase B receipt. Uncommitted salvage: salvage/wip-m4-7-445d898a (a652955,
InvariantOrdinaryPrice.lean: EmptyMintPriceBound / mint_observation_bound; needs tactic fixes:
non-empty branch `rfl` on `selectedPrice ≤ savedWord` needs by_cases + simp [beq_iff_eq] + le_refl;
empty branches append `exact le_refl _`).

## 1. Integration with main (PR #27 keyring bridge, 5c5b904) — FIRST
- Merge origin/main. Main is additive (KeyringBridge*.lean, AxiomsTrack/Keyring.lean).
- KeyringBridgeConfig.lean:63 `config_InvD`: split into `config_Phase4InvD` (old body) + `config_InvD`
  (toPhase4Inv' + running_paused + tranches_distinct transported through withKeyring, which writes only
  slots 1296003 and 297).
- KeyringBridgeInvWitnesses.lean:14-15 (and 31, 42, 61-63): pre-states CE4Deployed.before /
  CdoRequestNonvacuity.before are running+unpaused, so retype to Phase4InvD using
  `*_Phase4InvD`; retype hypotheses `(hi : InvD s)` -> `Phase4InvD` at KeyringBridgeInvariant.lean:242,
  :276, KeyringBridgeReserve.lean:107, :171, :194. Update AxiomsTrack/Keyring.lean names.
- Docs: resolve assumptions.yaml / briefs/keyring.md / REPORT-NOTES conflicts; guarantees.yaml keyring
  text "InvD" -> "Phase4InvD" where it refers to the old predicate.
- PR #26 adds 14 universal keyring=0 sites: rebase 8 now (InvariantRunning epoch_deposit*_not_running,
  *_preserves_runningPaused, *_preserves_distinctTranches; InvariantOrdinaryDeposit
  *_preserves_epochNumber) via KeyringBridge.epochDeposit*_success / Keyring.epochDeposit*_frame;
  ledger/reserve (4) need keyring-model cdoFixedDeployFrm / cashFixedFrm for IdleCDOEpochVariantKeyring
  _deposit/depositAA/BB + credential-call frame (pattern KeyringBridgeReserve.lean:39-65); nonprice (2)
  by composition. If not done, set A-M3a-1 to PARTIALLY RETIRED listing exactly the remaining sites.
  Credit-deposit witnesses: drop the incidental hkey conjunct.

## 2. Honesty fixes
- CurrentLossClaimCE and FinalizeSelfRecoveryCE are moved to historical_counterexamples but still
  obstruct the strengthened InvD (pause-repair keeps every Phase4 field; claim/finalize never read
  _paused). Put them back in INV-1 `counterexamples` until excluded by a clause (kernel-check the paused
  variants).
- depositDuringEpoch is absent from the strengthened coverage table; it runs while running+paused and
  CE-4 breaks the AA price checkpoint: list it as EXCLUDED-price (CE-4) and prove the nonprice clauses on
  the strengthened InvD.
- INV-1 `theorems` must list everything from 791acf8, 1c46bd2, ec56fd3 (InvariantRunningEntries,
  InvariantRunningControls, InvariantOrdinaryPrice). Fix stale A-DEPLOY-1 inv_scope_note.
- Upgrade `run_fresh_distinct` to conclude the strengthened InvD (its Pairwise premise implies aa != bb)
  and drop the separate htranches premise of run_initialInvD where possible.

## 3. Remaining closure (in order)
a. Clause (vi) loss-price epochs: `forall e, lossRecoveryPriceByEpoch[e] != 0 -> e < epochNumber`
   (strategy slot 230 vs 216; only write IdleCreditVault.sol L421 inside collectWithdrawFunds called from
   _stopEpoch success, which then deposits and bumps epochNumber in the same tx; no default disjunct
   needed). Establish at deployment; preserve; exclude CurrentLossClaimCE; prove full InvD for strategy
   and CDO claimWithdrawRequest.
b. Deposit price checkpoints: finish the salvaged EmptyMintPriceBound route and compose full
   depositAA/BB InvD (credit + epoch).
c. CDO requestWithdraw full InvD (requester stamp, both branches) under A-CDO-SELF-1.
d. startEpoch (sets running then pauses), stopEpoch / stopEpochWithDuration all branches (clears running
   before unpause), restoreOperations (early return when running).
e. Allowance strengthening to exclude FinalizeSelfRecoveryCE; finalizeDefault/finalizeDefaultRecovery
   under A-INV-COLLECTED-1 only.
f. Every new theorem: kernel witness incl. all hypotheses; #print axioms; INV-1 yaml/brief/coverage
   table; ONE receipt on the final head (none exists for Phase B yet).
