import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant
import ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault

/-! Signature probe (build-log only): the generated names/arities used by the
Gate-1 parity lemma 16 restatement. -/

namespace ParetoCreditVault.Audit.Verity.Source

#check @Cdo.IdleCDOEpochVariant.startEpoch
#check @Cdo.IdleCDOEpochVariant.sendFundsToBorrower
#check @Cdo.IdleCDOEpochVariant._handleBorrowerDefault
#check @Cdo.IdleCDOEpochVariant._transferUnderlyings
#check @Cdo.IdleCDOEpochVariant._strategyReserveDefaultRecovery
#check @Cdo.IdleCDOEpochVariant._startEpochProgrammableBorrower
#check @Cdo.IdleCDOCreditVault._transferUnderlyings
#check @Cdo.IdleCDOEpochVariant.strategy
#print Cdo.IdleCDOEpochVariant._strategyReserveDefaultRecovery

/-! G2 (verity#2416, fix #2432 on the pin): the generated struct-mapping helpers of
the strategy must lower to the hashed-slot `structMemberAt` / `setStructMemberAt`
accessors, not to the former `pure default` stubs, and the per-epoch receipt maps
are plain nested mappings read through `getMappingN` (`mappingChainSlot`). -/
#print Strategy.IdleCreditVault.structMember
#print Strategy.IdleCreditVault.setStructMember
#check @Strategy.IdleCreditVault.withdrawsRequestsByEpoch
#check @Strategy.IdleCreditVault.instantWithdrawsRequestsByEpoch
#print Strategy.IdleCreditVault._withdrawClaimAmountsForEpoch

/-! G1 (verity#2415, fix #2430 on the pin 6cbcbd51): bound `linked_contracts`
calls lower to `Contract.hopCall` / `hopCallView` of the generated callee body;
the getters on the unbound `IIdleCreditVaultState` keep the oracle stub (G23). -/
#print Cdo.IdleCDOEpochVariant._strategyReserveDefaultRecovery
#print Cdo.IdleCDOEpochVariant._strategyManager
#print Cdo.IdleCDOCreditVault._strategyGetApr
#print Cdo.IdleCDOCreditVault._getStrategyApr
#print Cdo.IdleCDOEpochVariant._getStrategyApr
#print Cdo.IdleCDOEpochVariant._strategyGetApr
#print Cdo.IdleCDOEpochVariant._safeTransfer

end ParetoCreditVault.Audit.Verity.Source
