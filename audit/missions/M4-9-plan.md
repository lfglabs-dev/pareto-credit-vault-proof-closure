# M4-9 plan (controller review of PR #28 at 561f010, merged 2026-10-01)

1. Wording: PR/brief/yaml: DefaultedClosedClaimCE and "Normal claims REFUTED" -> "arbitrary-state domain
   obstruction; pre-state unreachable (finalized => defaultRecoveryEpoch = epochNumber)". Extend A-M3a-1
   residuals with epoch_deposit_preserves_checkpoints and epoch_depositAA/BB_preserves_InvD (or give
   keyring-aware counterparts via KeyringBridge).
2. Clause TrancheConsistency: TokenConsistency for aaOf/bbOf tranche tokens (OZ ERC20 balances/supply
   slots) in DeployState or InvD. Establish at fresh deployment. Preserve on tranche mint/burn (CDO minter
   only, incl. MIN_LIQUIDITY branch) and on user tranche transfer/transferFrom/approve (new public
   entries). Lift all existing InvD theorems. Rebuild the unpushed probe (CDO requestWithdraw with user
   tranche balance = supply+1 wraps supply to 2^256-1 via OZ unchecked _burn) as a kernel witness that the
   pre-state violates the clause.
3. Clause DefaultPhase: (a) low byte of strategy slot 225 != 0 -> slot224 = slot216 and CDO defaulted != 0;
   (b) defaulted -> isEpochRunning = 0; (c) defaulted and not finalized -> epochEndDate != 0;
   (d) open APR0 -> lastWithdrawRequest >= stamp only if needed. Establish, transport on all proved
   entries, prove DefaultedClosedClaimCE.before violates it (kernel).
4. Adopt InvD := current InvD + LossPriceEpochs + TrancheConsistency + DefaultPhase. Re-lift deposits,
   requests, claims. Prove full strategy/CDO claimWithdrawRequest preservation (funded, loss-adjusted,
   defaulted, post-default branches) with all-hypothesis witnesses.
5. CDO requestWithdraw AA/BB full InvD under A-CDO-SELF-1.
6. stopEpoch / stopEpochWithDuration: transaction-boundary LossPriceEpochs (collectWithdrawFunds writes
   price[epochNumber], then strategy.deposit increments while running), plus default branches.
7. startEpoch, getInstantWithdrawFunds, pause/unpause/shutdown/restoreOperations full InvD; then
   finalizeDefault (allowance repair, A-INV-COLLECTED-1).
8. Every new theorem in the Inv axiom track and INV-1 yaml; coverage table per public entry; INV-1 OPEN
   unless every entry is PROVED/EXCLUDED; single receipt on the final head.
Stop and report if a clause is not inductive; do not weaken claims.
