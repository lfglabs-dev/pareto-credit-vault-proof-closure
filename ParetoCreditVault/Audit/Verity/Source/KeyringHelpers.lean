import ParetoCreditVault.Audit.Verity.Source.KeyringGate

namespace ParetoCreditVault.Audit.Verity.Source.Keyring
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- Inherited helpers without a keyring call retain their generated bodies. -/
theorem shared_balance (ctx : Contracts.ExecutableCallContext) (target : Address) :
    IdleCDOEpochVariantKeyring._contractTokenBalance ctx target =
      IdleCDOEpochVariant._contractTokenBalance ctx target := by rfl

theorem shared_transferFrom (ctx : Contracts.ExecutableCallContext) (src dst : Address) (amount : Uint256) :
    IdleCDOEpochVariantKeyring._transferUnderlyingsFrom ctx src dst amount =
      IdleCDOEpochVariant._transferUnderlyingsFrom ctx src dst amount := by rfl

theorem shared_mint (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (user tr : Address) :
    IdleCDOEpochVariantKeyring._mintSharesAtCurrPrice ctx amount user tr =
      IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amount user tr := by rfl

theorem shared_ratio (ctx : Contracts.ExecutableCallContext) (instant : Bool) :
    IdleCDOEpochVariantKeyring._getAARatio ctx instant =
      IdleCDOEpochVariant._getAARatio ctx instant := by rfl

theorem shared_split (ratio : Uint256) :
    IdleCDOEpochVariantKeyring._updateSplitRatio ratio =
      IdleCDOEpochVariant._updateSplitRatio ratio := by rfl

theorem shared_strategyDeposit (ctx : Contracts.ExecutableCallContext) (strat : Address) (amount : Uint256) :
    IdleCDOEpochVariantKeyring._strategyDeposit ctx strat amount =
      IdleCDOEpochVariant._strategyDeposit ctx strat amount := by rfl

theorem shared_strategySlot : IdleCDOEpochVariantKeyring.strategy = IdleCDOEpochVariant.strategy := by rfl

end ParetoCreditVault.Audit.Verity.Source.Keyring
