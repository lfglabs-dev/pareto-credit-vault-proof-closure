# M4-7 plan (controller review of PR #22 at 2fc226c, 2026-10-01)

Verdict on #22: sound, honestly disclosed partial increment (MERGE-AFTER-SMALL-FIXES).
Clauses (i) stamp range, (ii) phase-split APR0, (iii) closed pool are in Inv' and established at
deployment; (iv) is the named premise A-INV-COLLECTED-1 (finalization only). Repaired Inv' is still not
inductive: CreditDepositRunningCE, EpochDepositRunningCE, CurrentLossClaimCE, FinalizeSelfRecoveryCE.

## Phase A — make PR #22 mergeable (branch m4/invariant-4), then STOP writing to that branch
A1. Merge origin/main (now contains #24 keyring and #25 upgrade path).
A2. Patch `Source/Upgrade.lean` `closed_reset_not_inv'` (~L551-552): `unfold OpenAPR0Accounting at hi.apr0`
    no longer valid (field is now PhaseAPR0Accounting); use `hi.apr0.1 hdefaulted0` or derive from
    `hi.closed_pool`. Check `Upgrade*.lean`, `Keyring*.lean` still build against the new Inv'/InvD.
A3. Wording: PR #22 body "OPEN / not mergeable" -> "partial increment; INV-1 OPEN"; INV-1 evidence_note in
    guarantees.yaml and audit/briefs/guarantee-inv.md "PR #22 remains a draft and unmerged" -> same.
A4. Add the new `cdo_requestWithdraw_*` hkey theorems to the A-M3a-1 residual list (assumptions.yaml,
    REPORT-NOTES RN-2, briefs/keyring.md).
A5. Full Spark build on the merged head, exactly one M4 receipt, push, mark PR #22 ready. Post the head
    sha in the PR body. Do NOT merge. From now on do not push to m4/invariant-4.

## Phase B — new branch m4/invariant-5 from the phase-A head, new PR "[M4] InvD closure part 5"
B1. Clause (v) running => paused: `isEpochRunning != 0 -> _paused != 0`; establish at deployment and
    preserve on all entries (startEpoch L724-725, stop L995-1001, _beforeUnpause L516,
    emergencyShutdown/default L469/L502). Exclude CreditDepositRunningCE / EpochDepositRunningCE
    (`not InvD before`) and prove full InvD for base-credit and epoch depositAA/BB.
B2. Clause (vi) loss-price epochs: nonzero lossRecoveryPrice[e] -> e < epochNumber (or only in the
    defaulted phase; read the exact form from source). Exclude CurrentLossClaimCE; prove full InvD
    (incl. phase APR0) for strategy and CDO claimWithdrawRequest.
B3. Full InvD for CDO requestWithdraw (requester stamp update, both dispatch branches) under A-CDO-SELF-1.
B4. Full InvD for stopEpoch / stopEpochWithDuration on every branch (non-default, loss, interest-minted,
    borrower default), composing the duration wrapper.
B5. Strengthen deployment allowance (strategy self-allowance = 0 or recovery source != strategy) to
    exclude FinalizeSelfRecoveryCE; full InvD for finalizeDefault / finalizeDefaultRecovery under
    A-INV-COLLECTED-1 only; better: make CollectedInstantReserveBacking inductive and retire it.
B6. startEpoch preservation; universal first-deposit establishment; start A-P1/A-P3 episode composition
    (PRICE-1 unchanged until done).
B7. Oracle-aware (keyring != 0) counterparts via the Keyring summaries where cheap; otherwise keep the
    A-M3a-1 residual list exact.
B8. Every new theorem: kernel non-vacuity witness including every hypothesis (also fix
    RequestNonvacuity.normal_repaired_nonvacuous to include RefinesPareto), #print axioms line, INV-1 yaml,
    brief, coverage table; one receipt on the final head.
