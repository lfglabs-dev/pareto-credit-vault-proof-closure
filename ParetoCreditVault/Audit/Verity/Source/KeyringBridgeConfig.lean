import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeReserve
import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeNonvacuity
namespace ParetoCreditVault.Audit.Verity.Source.KeyringBridge
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Steps Invariant Keyring.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
@[simp] theorem config_scoped (s : ContractState) (c : Nat) (k : StorageKey) :
    (withKeyring s).storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
  simp [withKeyring, ContractState.writeSlot, ContractState.writeAddrSlot]
@[simp] theorem config_contractSlot (s : ContractState) (c n : Nat) :
    (withKeyring s).storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
  simp [withKeyring, ContractState.writeSlot, ContractState.writeAddrSlot]
@[simp] theorem config_readSlot (s : ContractState) (n : Nat)
    (hn : n ≠ IdleCDOEpochVariantKeyring.keyringPolicyId.slot) :
    (withKeyring s).readSlot n = s.readSlot n := by
  simp [withKeyring, ContractState.readSlot, ContractState.storage, ContractState.writeSlot, ContractState.writeAddrSlot, hn]
@[simp] theorem config_readAddr (s : ContractState) (n : Nat)
    (hn : n ≠ IdleCDOEpochVariantKeyring.keyring.slot) :
    (withKeyring s).readAddrSlot n = s.readAddrSlot n := by
  simp [withKeyring, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot, ContractState.writeAddrSlot, hn]
@[simp] theorem config_this (s : ContractState) : (withKeyring s).thisAddress = s.thisAddress := rfl
@[simp] theorem config_sender (s : ContractState) : (withKeyring s).sender = s.sender := rfl
@[simp] theorem config_strategy (s : ContractState) : strategyOf (withKeyring s) = strategyOf s := by simp [strategyOf, IdleCDOEpochVariant.strategy, IdleCDOEpochVariantKeyring.keyring]
@[simp] theorem config_token (s : ContractState) : tokenOf (withKeyring s) = tokenOf s := by simp [tokenOf, IdleCDOEpochVariant.token, IdleCDOEpochVariantKeyring.keyring]
@[simp] theorem config_aa (s : ContractState) : aaOf (withKeyring s) = aaOf s := by simp [aaOf, IdleCDOEpochVariant.AATranche, IdleCDOEpochVariantKeyring.keyring]
@[simp] theorem config_bb (s : ContractState) : bbOf (withKeyring s) = bbOf s := by simp [bbOf, IdleCDOEpochVariant.BBTranche, IdleCDOEpochVariantKeyring.keyring]
theorem config_deployment {s : ContractState} (h : DeploymentWiring s) : DeploymentWiring (withKeyring s) := by
  constructor
  · constructor
    · simpa [IdleCDOEpochVariantKeyring.keyring] using h.cdo.strat_eq
    · simpa [IdleCDOEpochVariantKeyring.keyring] using h.cdo.stratTok_eq
    · simpa [IdleCDOEpochVariantKeyring.keyring] using h.cdo.tok_eq
    · simpa [IdleCDOEpochVariantKeyring.keyring] using h.cdo.aa_eq
    · simpa [IdleCDOEpochVariantKeyring.keyring] using h.cdo.bb_eq
    · simpa [IdleCDOEpochVariantKeyring.keyring] using h.cdo.ne_strat
    · simpa [IdleCDOEpochVariantKeyring.keyring] using h.cdo.ne_tok
    · simpa [IdleCDOEpochVariantKeyring.keyring] using h.cdo.ne_aa
    · simpa [IdleCDOEpochVariantKeyring.keyring] using h.cdo.ne_bb
    · simpa [IdleCDOEpochVariantKeyring.keyring] using h.cdo.strat_ne_tok
    · simpa [IdleCDOEpochVariantKeyring.keyring] using h.cdo.strat_cdo
    · simpa [IdleCDOEpochVariantKeyring.keyring] using h.cdo.strat_tok
    · simpa [IdleCDOEpochVariantKeyring.keyring] using h.cdo.aa_ne_bb
  · simpa [parkedAddr] using h.strategy_token
  · simpa [parkedAddr] using h.aa_minter
  · simpa [parkedAddr] using h.bb_minter
  · simpa [IdleCDOEpochVariant.isProgrammableBorrower, IdleCDOEpochVariantKeyring.keyringPolicyId] using h.programmable_zero
  · simpa only [config_aa,config_bb,config_token,config_strategy] using h.tranche_fresh
theorem config_deployState {s : ContractState} (h : DeployState s) : DeployState (withKeyring s) := by
  refine ⟨config_deployment h.deployment, ?_, ?_, ?_, ?_⟩
  · constructor
    · simpa using h.underlying.balances_le_supply
    · simpa using h.underlying.supply_lt_word
  · constructor
    · simpa using h.strategy.balances_le_supply
    · simpa using h.strategy.supply_lt_word
  · simpa [RecoveryInitialized] using h.initialized
  · constructor
    · simpa using h.allowances.underlying_to_strategy
    · simpa using h.allowances.shares_to_strategy
    · simpa using h.allowances.no_reverse_underlying

theorem config_Phase4InvD {s : ContractState} (h : Phase4InvD s) : Phase4InvD (withKeyring s) := by
  refine ⟨config_deployState h.1, ?_⟩
  constructor
  · simpa [EmptyOrCheckpoint, Checkpoint, Price1Proof.supplyOf, Tokens.IdleCDOTranche._totalSupply, IdleCDOEpochVariant.priceAA,
      IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariantKeyring.keyringPolicyId] using h.2.aa
  · simpa [EmptyOrCheckpoint, Checkpoint, Price1Proof.supplyOf, Tokens.IdleCDOTranche._totalSupply, IdleCDOEpochVariant.priceBB,
      IdleCDOEpochVariant.lastNAVBB, IdleCDOEpochVariantKeyring.keyringPolicyId] using h.2.bb
  · simpa [FeeBound, IdleCDOEpochVariant.fee, IdleCDOEpochVariantKeyring.keyringPolicyId] using h.2.fee
  · simpa [PhaseAPR0Accounting, OpenAPR0Accounting, openAPR0Principal,
      IdleCDOEpochVariant.defaulted, IdleCDOEpochVariantKeyring.keyringPolicyId] using h.2.apr0
  · simpa [NoOrphanReceipts, receiptShareBasis] using h.2.no_orphans
  · simpa [instantEpochBucket, instantReceipt] using h.2.instant_epochs
  · simpa [ReserveBound] using h.2.reserve
  · simpa [CdoNoReceipts, receiptShareBasis] using h.2.cdo_no_receipts
  · simpa [APR0StampRange] using h.2.stamp_range
  · simpa [ClosedPoolAPR0, openAPR0Principal, IdleCDOEpochVariant.epochEndDate,
      IdleCDOEpochVariant.defaulted, IdleCDOEpochVariantKeyring.keyringPolicyId] using h.2.closed_pool

theorem config_InvD {s : ContractState} (h : InvD s) : InvD (withKeyring s) := by
  refine ⟨config_deployState h.1, { toPhase4Inv' := (config_Phase4InvD h.phase4).2, running_paused := ?_, tranches_distinct := ?_ }⟩
  · simpa [RunningPaused, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant._paused,
      IdleCDOEpochVariantKeyring.keyringPolicyId] using h.2.running_paused
  · simpa using h.2.tranches_distinct

end ParetoCreditVault.Audit.Verity.Source.KeyringBridge
