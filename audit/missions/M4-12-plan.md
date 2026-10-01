# M4-12 plan (controller review of PR #29, merged 12ec6cf; continue draft PR #30)

State: InvD (main) + candidate chain TrancheInvD -> PhaseTrancheInvD -> ClosureInvD (= + LossPriceEpochs).
TrancheConsistency and DefaultPhase established at fresh deployment; ClosureInvD preserved by strategy
requests, shares, instant collection/claims, CDO instant claim, and (on #30, 2add312) public control
paths; CDO request underflow excluded (93de72a). Salvaged probe (running pool with zero end date vs
DefaultPhase on a default stop): salvage/wip-m4-11-aa054251 (bd063d9).

Do, in order (push a building increment every 30 min):
0. Merge origin/main (12ec6cf) into m4/invariant-8. Fix brief headers "M4-10" -> "M4-9" where wrong.
1. Tranche distinctness: add aa,bb not in {token, strategy, cdo} to DeploymentWiring (Invariant.lean:43),
   establish it in the deployment theorem (CREATE freshness; name it as a scope assumption if it cannot be
   derived, e.g. A-DEPLOY-FRESH-ADDR), re-prove TrancheAliasApproveCE as an exclusion lemma, then full
   TrancheInvD for tranche approve.
2. User-originated tranche entries: transfer/transferFrom/approve called directly by an external sender
   (sender != CDO), not only CDO hops; preserve ClosureInvD.
3. Finish the salvaged probe: is a running pool with epochEndDate = 0 reachable? (startEpoch writes
   epochEndDate before the borrower try, L266.) If unreachable add the clause running -> epochEndDate != 0;
   prove it established/preserved; turn the probe into an exclusion.
4. Stop paths (plan item 6): LossPriceEpochs at the full stopEpoch / stopEpochWithDuration transaction
   boundary (collectWithdrawFunds writes price[epochNumber] then strategy.deposit bumps epochNumber while
   running); relaxed hop-level clause e <= epochNumber while running if needed. All branches incl.
   default (DefaultPhase).
5. DefaultPhase preservation for startEpoch (catch path), stop default paths, finalizeDefault; witnesses
   with defaulted = 1, finalized and unfinalized.
6. CDO requestWithdraw full ClosureInvD (A-CDO-SELF-1); full strategy/CDO claimWithdrawRequest; lift the
   historical deposit laws to ClosureInvD; then global adoption (InvD := ClosureInvD) if every public entry
   is PROVED / EXCLUDED.
7. Bookkeeping: #print axioms, INV-1 yaml + brief + coverage table, record whether the receipt is a cold or
   warm build, single receipt on head.
Never weaken claims; record non-inductive clauses as kernel obstructions with reachability assessment.
