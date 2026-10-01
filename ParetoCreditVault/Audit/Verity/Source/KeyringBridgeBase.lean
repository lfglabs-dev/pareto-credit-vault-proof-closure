import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeInvariant
namespace ParetoCreditVault.Audit.Verity.Source.KeyringBridge
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Invariant

/-! The base CreditVault entries have no wallet gate. Extending their deployment
context with the read-only oracle leaves every existing refinement intact. -/

theorem depositAA_preserves_deployment {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOCreditVault.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : DeploymentWiring t :=
  Invariant.depositAA_preserves_deployment hi (Keyring.context_refines href allowed fails) h

theorem depositAA_preserves_fee {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} 
    {s t : ContractState} {v : Uint256}
    (href : Steps.RefinesPareto ctx s.thisAddress strat tok)
    (hw : Steps.CdoWired strat tok aa bb s)
    (hfee : FeeBound s)
    (h : IdleCDOCreditVault.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : FeeBound t :=
  Invariant.depositAA_preserves_fee (Keyring.context_refines href allowed fails) hw hfee h

theorem depositAA_preserves_receipts {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : Inv s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOCreditVault.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : ReceiptAccounting t :=
  Invariant.depositAA_preserves_receipts hi (Keyring.context_refines href allowed fails) h

theorem depositAA_preserves_recoveryInitialized {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : DeployState s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOCreditVault.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : RecoveryInitialized t :=
  Invariant.depositAA_preserves_recoveryInitialized hi (Keyring.context_refines href allowed fails) h

theorem depositBB_preserves_deployment {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOCreditVault.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : DeploymentWiring t :=
  Invariant.depositBB_preserves_deployment hi (Keyring.context_refines href allowed fails) h

theorem depositBB_preserves_fee {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} 
    {s t : ContractState} {v : Uint256}
    (href : Steps.RefinesPareto ctx s.thisAddress strat tok)
    (hw : Steps.CdoWired strat tok aa bb s)
    (hfee : FeeBound s)
    (h : IdleCDOCreditVault.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : FeeBound t :=
  Invariant.depositBB_preserves_fee (Keyring.context_refines href allowed fails) hw hfee h

theorem depositBB_preserves_receipts {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : Inv s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOCreditVault.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : ReceiptAccounting t :=
  Invariant.depositBB_preserves_receipts hi (Keyring.context_refines href allowed fails) h

theorem depositBB_preserves_recoveryInitialized {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : DeployState s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOCreditVault.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : RecoveryInitialized t :=
  Invariant.depositBB_preserves_recoveryInitialized hi (Keyring.context_refines href allowed fails) h

end ParetoCreditVault.Audit.Verity.Source.KeyringBridge
