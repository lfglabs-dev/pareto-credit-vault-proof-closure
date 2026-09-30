import ParetoCreditVault.Audit.Verity.Source.InitializationAddressFrame
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
namespace ParetoCreditVault.Audit.Verity.Source.InitializationWiring
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source

/-- Hop success restores the executing caller address. -/
theorem hop_this {α : Type} {target : Address} {p : Contract α}
    {s t : ContractState} {v : α} (h : Contract.hopCall target p s = .success v t) :
    t.thisAddress = s.thisAddress := by
  by_cases he : s.thisAddress = target
  · simp only [Contract.hopCall, if_pos he] at h
    obtain ⟨q, _, rfl⟩ := selfCall_success.mp h
    rfl
  · obtain ⟨q, _, rfl⟩ := (hopCall_success he).mp h
    rfl

/-- Generated strategy initialization assigns the supplied owner. -/
theorem strategy_initialize_owner {ctx : ExecutableCallContext} {s t : ContractState}
    {token owner manager borrower : Address} {name : String} {apr : Uint256} {v : Unit}
    (h : Strategy.IdleCreditVault.«initialize» ctx token owner manager borrower name apr s = .success v t) :
    t.readAddrSlot Strategy.IdleCreditVault._owner.slot = owner := by
  unfold Strategy.IdleCreditVault.«initialize» at h
  simp only [Strategy.IdleCreditVault._transferOwnership, Strategy.IdleCreditVault.transferOwnership,
    ↓reduceIte, bind_assoc_c] at h
  repeat' vstep
  obtain ⟨_, _, rfl⟩ := staticCall_frame "IDeploymentDecimals.decimals" token [] ctx.adversary 1 0 _ _ _ hs
  vfinish
  simp [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot,
    ContractState.writeAddrSlot, Strategy.IdleCreditVault._owner,
    Strategy.IdleCreditVault.token, Strategy.IdleCreditVault.underlyingToken,
    Strategy.IdleCreditVault.borrower, Strategy.IdleCreditVault.manager]

/-- Successful whitelist configuration is an owner transaction. -/
theorem whitelist_requires_owner {s t : ContractState} {cdo : Address} {v : Unit}
    (h : Strategy.IdleCreditVault.setWhitelistedCDO cdo s = .success v t) :
    s.readAddrSlot Strategy.IdleCreditVault._owner.slot = s.sender := by
  unfold Strategy.IdleCreditVault.setWhitelistedCDO at h
  simp only [↓reduceIte, bind_assoc_c] at h
  repeat' vstep
  vfinish
  simp_all

/-- The generated strategy prefix preserves the executing driver address. -/
theorem strategySetup_this {ctx : ExecutableCallContext} {s t : ContractState}
    {strategy token owner manager borrower cdo : Address} {name : String} {apr : Uint256} {v : Unit}
    (h : Initialization.strategySetup ctx strategy token owner manager borrower cdo name apr s = .success v t) :
    t.thisAddress = s.thisAddress := by
  unfold Initialization.strategySetup at h
  obtain ⟨_, q, hfirst, hlast⟩ := bindM_success.mp h
  exact (hop_this hlast).trans (hop_this hfirst)

/-- Success forces the deployment driver to be the configured owner;
this environment fact is derived, not added as an initialization assumption. -/
theorem strategySetup_driver_owner {ctx : ExecutableCallContext} {s t : ContractState}
    {strategy token owner manager borrower cdo : Address} {name : String} {apr : Uint256} {v : Unit}
    (hne : owner ≠ strategy)
    (h : Initialization.strategySetup ctx strategy token owner manager borrower cdo name apr s = .success v t) :
    s.thisAddress = owner := by
  unfold Initialization.strategySetup at h
  obtain ⟨_, q, hfirst, hlast⟩ := bindM_success.mp h
  by_cases he : s.thisAddress = strategy
  · simp only [Contract.hopCall, if_pos he] at hfirst
    obtain ⟨first, hi, rfl⟩ := selfCall_success.mp hfirst
    have ho := strategy_initialize_owner hi
    simp only [Contract.hopCall, if_pos he] at hlast
    obtain ⟨last, hw, rfl⟩ := selfCall_success.mp hlast
    have hcaller := whitelist_requires_owner hw
    change first.readAddrSlot Strategy.IdleCreditVault._owner.slot = s.thisAddress at hcaller
    rw [ho, he] at hcaller
    exact False.elim (hne hcaller)
  · obtain ⟨first, hi, rfl⟩ := (hopCall_success he).mp hfirst
    have ho := strategy_initialize_owner hi
    obtain ⟨last, hw, rfl⟩ := (hopCall_success (show
      (s.exitHop first s.thisAddress strategy).thisAddress ≠ strategy from he)).mp hlast
    have hcaller := whitelist_requires_owner hw
    rw [ContractState.enterHop_readAddrSlot,
      ContractState.exitHop_scoped_callee _ _ _ _ _ rfl] at hcaller
    change first.readAddrSlot Strategy.IdleCreditVault._owner.slot = s.thisAddress at hcaller
    rw [ho] at hcaller
    exact hcaller.symm

set_option hygiene false in
macro "normalize_address_projection" : tactic => `(tactic| (
  try simp [ContractState.readAddrSlot, ContractState.storageAddr,
    ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
    Cdo.IdleCDOEpochVariant.strategy, Cdo.IdleCDOEpochVariant.token,
    Cdo.IdleCDOEpochVariant.strategyToken, Cdo.IdleCDOEpochVariant.AATranche,
    Cdo.IdleCDOEpochVariant.BBTranche, Cdo.IdleCDOEpochVariant.guardian,
    Cdo.IdleCDOEpochVariant._owner, Cdo.IdleCDOEpochVariant.governanceRecoveryFund] at hkeep
))

set_option hygiene false in
macro "initialize_address_observation" key:num : tactic => `(tactic| (

  simp only [Cdo.IdleCDOEpochVariant.«initialize», Cdo.IdleCDOEpochVariant._additionalInit,
    Cdo.IdleCDOEpochVariant._transferOwnership, Cdo.IdleCDOEpochVariant.transferOwnership,
    Cdo.IdleCDOEpochVariant._checkIs0, Cdo.IdleCDOEpochVariant._checkAmountTooHigh,
    Cdo.IdleCDOEpochVariant._allowUnlimitedSpend, Cdo.IdleCDOEpochVariant._deployTranche,
    Cdo.IdleCDOEpochVariant._getStrategyApr, Cdo.IdleCDOEpochVariant._strategyGetApr,
    Cdo.IdleCDOEpochVariant._initStrategySetAprsWithBuffer, ↓reduceIte, bind_assoc_c] at h
  repeat' first
    | (obtain ⟨_, hkeep, _⟩ := InitializationAddressFrame.external_address_observations (fieldIndex := $key) cdo strategy token aa bb decimals _ _ _ _ _ (by decide) hs; clear hs; normalize_address_projection)
    | (obtain ⟨_, _, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs; clear hs)
    | (obtain ⟨_, hkeep, _⟩ := InitializationAddressFrame.address_observations (fieldIndex := $key) _ (fun _ => InitializationAddressFrame.profile_view _ _) hs; clear hs; normalize_address_projection)
    | (obtain ⟨_, hkeep, _⟩ := InitializationAddressFrame.address_observations (fieldIndex := $key) _ (fun _ => InitializationAddressFrame.profile_hop _ _ (InitializationAddressFrame.profile_setAprs _ _ _)) hs; clear hs; normalize_address_projection)
    | vstep
    | (split at hs; vprim hs)
    | (split at h)
    | (vprim! h)
  try vfinish
  all_goals simp only [ContractState.readAddrSlot, ContractState.storageAddr,
    ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
    Cdo.IdleCDOEpochVariant.strategy, Cdo.IdleCDOEpochVariant.token,
    Cdo.IdleCDOEpochVariant.strategyToken, Cdo.IdleCDOEpochVariant.AATranche,
    Cdo.IdleCDOEpochVariant.BBTranche, Cdo.IdleCDOEpochVariant.guardian,
    Cdo.IdleCDOEpochVariant._owner, Cdo.IdleCDOEpochVariant.governanceRecoveryFund]
  all_goals simp_all only []
  all_goals simp

))

/-- Successful generated CDO initialization assigns the supplied strategy. -/
theorem initialize_strategy_field (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256)
    {s t : ContractState} {v : Unit}
    (h : Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split s = .success v t) :
    t.readAddrSlot Cdo.IdleCDOEpochVariant.strategy.slot = strategy := by
  initialize_address_observation 212

/-- The token field is assigned the supplied guarded token. -/
theorem initialize_token_field (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256)
    {s t : ContractState} {v : Unit}
    (h : Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split s = .success v t) :
    t.readAddrSlot Cdo.IdleCDOEpochVariant.token.slot = token := by
  initialize_address_observation 207

end ParetoCreditVault.Audit.Verity.Source.InitializationWiring
