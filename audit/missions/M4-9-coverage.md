> **SUPERSEDED (controller review of PR #30, 2026-10-05).** This table predates PR #30 and is stale (e.g. depositAA/BB rows, collectWithdrawFunds row). The authoritative coverage is the PR #30 body and INV-1 in `audit/guarantees.yaml` (14 PROVED / 1 EXCLUDED / 82 MISSING / 1 REFUTED for the full ClosureInvD candidate).

# M4-9 public-entry coverage

Inventory of explicit generated public bodies (including inherited bodies and overrides once). Interface declarations, internal helpers, and storage-only getters are excluded from this inventory. Status describes current InvD; exact stronger ClosureInvD coverage is stated where available. PROVED always retains the theorem's named hypotheses; it does not assert unconditional closure. INV-1 remains OPEN.

| Public entry | Status | Evidence / remaining goal |
| --- | --- | --- |
| CDO EpochVariant._setLimit | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.claimInstantWithdrawRequest | PROVED | Exact ClosureInvD (current InvD + TrancheConsistency + DefaultPhase + LossPriceEpochs) preservation with nonzero all-hypothesis kernel witness; global adoption pending. |
| CDO EpochVariant.claimWithdrawRequest | MISSING | Loss/default-phase repair and full composition pending; DefaultedClosedClaimCE is an unreachable arbitrary-state domain obstruction. |
| CDO EpochVariant.depositAA | PROVED | Merged full current InvD law for zero keyring; arbitrary-oracle and proposed-clause lifts pending. |
| CDO EpochVariant.depositBB | PROVED | Merged full current InvD law for zero keyring; arbitrary-oracle and proposed-clause lifts pending. |
| CDO EpochVariant.depositDuringEpoch | REFUTED | depositDuringEpoch_price_counterexample_InvD (CE-4); no claim of full price preservation. |
| CDO EpochVariant.emergencyShutdown | PROVED | Full ClosureInvD preservation with successful all-hypothesis kernel witness; only four control words may change. |
| CDO EpochVariant.finalizeDefault | MISSING | Full RunningEndDate clause law derives the default guard from RefinesPareto; nonzero defaulted=1 unfinalized/finalized witnesses satisfy DefaultPhase. Universal DefaultPhase/full ClosureInvD accounting and allowance closure pending. |
| CDO EpochVariant.getApr | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.getContractValue | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.getCurrentAARatio | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.getFundsFromBorrower | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.getInstantWithdrawFunds | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.isWalletAllowed | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.maxWithdrawable | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.owner | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| CDO EpochVariant.pause | PROVED | Full ClosureInvD preservation with successful all-hypothesis kernel witness; only four control words may change. |
| CDO EpochVariant.paused | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| CDO EpochVariant.renounceOwnership | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.requestWithdraw | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.restoreOperations | PROVED | Full ClosureInvD preservation with successful all-hypothesis kernel witness; only four control words may change. |
| CDO EpochVariant.sendFundsToBorrower | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.setBBDepositEnabled | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.setEpochParams | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.setFeeParams | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.setGuardian | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.setInstantWithdrawParams | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.setIsAYSActive | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.setIsDepositDuringEpochDisabled | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.setIsInterestMinted | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.setIsProgrammableBorrower | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.setKeyringParams | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.setMinAprSplitAYS | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.startEpoch | MISSING | Complete generated start establishes RunningEndDate (normal/catch), with all-hypothesis kernel witness; full ClosureInvD and DefaultPhase catch composition pending. |
| CDO EpochVariant.stopEpoch | MISSING | Scoped full normal-cash stop establishes RunningEndDate with actual-episode all-hypothesis witness; full transaction LossPriceEpochs/DefaultPhase and all-branch RunningEndDate closure pending. Repaired StopZeroEndCE.obstruction is an arbitrary-state kernel obstruction excluded by EpochClosureInvD and successful start; whole-lifecycle reachability induction pending. |
| CDO EpochVariant.stopEpochWithDuration | MISSING | Full transaction LossPriceEpochs/DefaultPhase and RunningEndDate preservation, including default/closing paths, pending. |
| CDO EpochVariant.tranchePrice | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.transferOwnership | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.transferToken | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.unpause | PROVED | Full ClosureInvD preservation with successful all-hypothesis kernel witness; only four control words may change. |
| CDO EpochVariant.updateAccounting | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.virtualPrice | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.writeOffDeposit | MISSING | Full generated running/end-date frame and RunningEndDate preservation with nonzero all-hypothesis witness; full ClosureInvD composition pending. |
| CDO EpochVariant.«initialize» | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.allowance | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Strategy.approve | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.balanceOf | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Strategy.burnStrategyTokens | PROVED | Exact ClosureInvD (current InvD + TrancheConsistency + DefaultPhase + LossPriceEpochs) preservation with nonzero all-hypothesis kernel witness; global adoption pending. |
| Strategy.claimInstantWithdrawRequest | PROVED | Exact ClosureInvD (current InvD + TrancheConsistency + DefaultPhase + LossPriceEpochs) preservation with nonzero all-hypothesis kernel witness; global adoption pending. |
| Strategy.claimWithdrawRequest | MISSING | Loss/default-phase repair and full composition pending; DefaultedClosedClaimCE is an unreachable arbitrary-state domain obstruction. |
| Strategy.collectInstantWithdrawFunds | PROVED | Exact ClosureInvD (current InvD + TrancheConsistency + DefaultPhase + LossPriceEpochs) preservation with nonzero all-hypothesis kernel witness; global adoption pending. |
| Strategy.collectWithdrawFunds | N/A (internal hop of stopEpoch) | Current InvD/TrancheInvD preservation proved; LossCollectionBoundaryCE.obstruction refutes ClosureInvD at the isolated collection boundary. Pre-state satisfies ClosureInvD; reachability not established. | Controller review: collectWithdrawFunds is _onlyIdleCDO and only called inside _stopEpoch (L410), which later deposits and bumps epochNumber in the same tx; prove LossPriceEpochs at the full stop boundary.
| Strategy.decimals | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Strategy.decreaseAllowance | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.defaultPendingClaimBasis | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.deposit | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.finalizeDefaultRecovery | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.getApr | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Strategy.increaseAllowance | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.mintStrategyTokens | PROVED | Exact ClosureInvD (current InvD + TrancheConsistency + DefaultPhase + LossPriceEpochs) preservation with nonzero all-hypothesis kernel witness; global adoption pending. |
| Strategy.owner | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Strategy.prepareStopEpochWithApr0 | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.previewLossAdjustedWithdrawFunds | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.price | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Strategy.pullStkAAVE | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.redeem | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.redeemUnderlying | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.renounceOwnership | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.requestInstantWithdraw | PROVED | Exact ClosureInvD (current InvD + TrancheConsistency + DefaultPhase + LossPriceEpochs) preservation with nonzero all-hypothesis kernel witness; global adoption pending. |
| Strategy.requestWithdraw | PROVED | Exact ClosureInvD (current InvD + TrancheConsistency + DefaultPhase + LossPriceEpochs) preservation with nonzero all-hypothesis kernel witness; global adoption pending. |
| Strategy.reserveDefaultRecovery | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.sendInterestAndDeposits | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.setApr | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.setAprs | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.setAprsWithBuffer | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.setBorrower | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.setCanTransfer | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.setManager | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.setMaxApr | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.setWhitelistedCDO | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.strategyToken | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.totalSupply | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Strategy.transfer | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.transferFrom | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.transferOwnership | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.transferToken | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.«initialize» | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Tranche (AA and BB).allowance | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Tranche (AA and BB).approve | PROVED | Full ClosureInvD under DeploymentWiring CREATE freshness; tranche_approve_preserves_ClosureInvD executes the generated body with the external caller. Nonzero all-hypothesis kernel witness; approve also preserves full TrancheInvD and generated CDO hop. Alias probe EXCLUDED by A-DEPLOY-FRESH-ADDR. |
| Tranche (AA and BB).balanceOf | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Tranche (AA and BB).burn | MISSING | Active TokenConsistency PROVED with kernel witnesses; complete CDO-world InvD closure pending. |
| Tranche (AA and BB).decimals | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Tranche (AA and BB).decreaseAllowance | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Tranche (AA and BB).increaseAllowance | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Tranche (AA and BB).mint | MISSING | Active TokenConsistency PROVED with kernel witnesses; complete CDO-world InvD closure pending. |
| Tranche (AA and BB).totalSupply | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Tranche (AA and BB).transfer | PROVED | Full ClosureInvD under DeploymentWiring CREATE freshness; tranche_transfer_preserves_ClosureInvD executes the generated body with the external caller. Nonzero all-hypothesis kernel witness; approve also preserves full TrancheInvD and generated CDO hop. Alias probe EXCLUDED by A-DEPLOY-FRESH-ADDR. |
| Tranche (AA and BB).transferFrom | PROVED | Full ClosureInvD under DeploymentWiring CREATE freshness; tranche_transferFrom_preserves_ClosureInvD executes the generated body with the external caller. Nonzero all-hypothesis kernel witness; approve also preserves full TrancheInvD and generated CDO hop. Alias probe EXCLUDED by A-DEPLOY-FRESH-ADDR. |
