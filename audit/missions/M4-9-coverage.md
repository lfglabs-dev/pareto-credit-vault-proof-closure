# M4-9 public-entry coverage

This inventory lists explicit generated public functions of the audited CDO epoch variant, strategy and both tranche tokens, including inherited functions and overriding names once. Storage-only Solidity getters and unsupported metadata are not generated entry bodies. Base-credit depositAA/BB have separate proved current-InvD laws. Live-keyring epoch deposits remain MISSING for full current InvD; A-M3a-1 records the exact residuals.

Status is full **current InvD**, before global adoption of the proposed clauses. PROVED entries still require tranche/default/loss clause lifts. A successful witness or a proof of token consistency alone is not full InvD closure. MISSING includes entries not yet audited in this increment; no scope exclusion is inferred from absent proofs.

| Public entry | Status | Evidence / remaining goal |
| --- | --- | --- |
| CDO EpochVariant.Address) | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.Uint256) | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant._setLimit | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.burnStrategyTokens(Uint256) | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.claimInstantWithdrawRequest | PROVED | Merged full current InvD law and kernel witness; proposed-clause lifts pending. |
| CDO EpochVariant.claimInstantWithdrawRequest(Address) | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.claimWithdrawRequest | MISSING | Loss/default-phase repair and full composition pending; DefaultedClosedClaimCE is an unreachable arbitrary-state domain obstruction. |
| CDO EpochVariant.collectInstantWithdrawFunds(Uint256) | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.collectWithdrawFunds(Uint256) | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.depositAA | PROVED | Merged full current InvD law for zero keyring; arbitrary-oracle and proposed-clause lifts pending. |
| CDO EpochVariant.depositBB | PROVED | Merged full current InvD law for zero keyring; arbitrary-oracle and proposed-clause lifts pending. |
| CDO EpochVariant.depositDuringEpoch | REFUTED | depositDuringEpoch_price_counterexample_InvD (CE-4); no claim of full price preservation. |
| CDO EpochVariant.emergencyShutdown | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.finalizeDefault | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.getApr | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.getContractValue | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.getCurrentAARatio | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.getFundsFromBorrower | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.getInstantWithdrawFunds | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.isWalletAllowed | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.maxWithdrawable | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.mintStrategyTokens(Uint256) | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.onDefault() | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.onStartEpoch(Uint256) | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.owner | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| CDO EpochVariant.pause | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.paused | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| CDO EpochVariant.renounceOwnership | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.requestWithdraw | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.reserveDefaultRecovery(Uint256) | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.restoreOperations | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.returns | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| CDO EpochVariant.sendFundsToBorrower | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.sendInterestAndDeposits(Uint256) | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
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
| CDO EpochVariant.settleBorrowerInterest() | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.startEpoch | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.stopEpoch | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.stopEpochWithDuration | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.tranchePrice | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.transferOwnership | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.transferToken | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.unpause | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.updateAccounting | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.virtualPrice | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.writeOffDeposit | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| CDO EpochVariant.«initialize» | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.allowance | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Strategy.approve | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.balanceOf | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Strategy.burnStrategyTokens | PROVED | Merged full current InvD law and kernel witness; proposed-clause lifts pending. |
| Strategy.claimInstantWithdrawRequest | PROVED | Merged full current InvD law and kernel witness; proposed-clause lifts pending. |
| Strategy.claimWithdrawRequest | MISSING | Loss/default-phase repair and full composition pending; DefaultedClosedClaimCE is an unreachable arbitrary-state domain obstruction. |
| Strategy.collectInstantWithdrawFunds | PROVED | Merged full current InvD law and kernel witness; proposed-clause lifts pending. |
| Strategy.collectWithdrawFunds | PROVED | Merged full current InvD law and kernel witness; proposed-clause lifts pending. |
| Strategy.decimals | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Strategy.decreaseAllowance | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.defaultPendingClaimBasis | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.deposit | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.finalizeDefaultRecovery | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.getApr | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Strategy.increaseAllowance | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.mintStrategyTokens | PROVED | Merged full current InvD law and kernel witness; proposed-clause lifts pending. |
| Strategy.owner | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Strategy.prepareStopEpochWithApr0 | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.previewLossAdjustedWithdrawFunds | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.price | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Strategy.pullStkAAVE | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.redeem | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.redeemUnderlying | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.renounceOwnership | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.requestInstantWithdraw | PROVED | Merged full current InvD law and kernel witness; proposed-clause lifts pending. |
| Strategy.requestWithdraw | PROVED | Merged full current InvD law and kernel witness; proposed-clause lifts pending. |
| Strategy.reserveDefaultRecovery | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Strategy.returns | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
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
| Tranche (AA and BB).approve | MISSING | Active TokenConsistency PROVED with kernel witnesses; complete CDO-world InvD closure pending. |
| Tranche (AA and BB).balanceOf | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Tranche (AA and BB).burn | MISSING | Active TokenConsistency PROVED with kernel witnesses; complete CDO-world InvD closure pending. |
| Tranche (AA and BB).decimals | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Tranche (AA and BB).decreaseAllowance | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Tranche (AA and BB).increaseAllowance | MISSING | Complete preservation theorem and all-hypothesis witness pending. |
| Tranche (AA and BB).mint | MISSING | Active TokenConsistency PROVED with kernel witnesses; complete CDO-world InvD closure pending. |
| Tranche (AA and BB).totalSupply | MISSING | Read-only generated body; full InvD frame theorem/witness not registered. |
| Tranche (AA and BB).transfer | MISSING | Active TokenConsistency PROVED with kernel witnesses; complete CDO-world InvD closure pending. |
| Tranche (AA and BB).transferFrom | MISSING | Active TokenConsistency PROVED with kernel witnesses; complete CDO-world InvD closure pending. |
