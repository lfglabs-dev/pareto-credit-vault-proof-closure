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

/-- The generated share-token getter returns its own contract address. -/
theorem strategyToken_view (target : Address) (s : ContractState) :
    Contract.hopCallView target Strategy.IdleCreditVault.strategyToken s =
      .success target { s with returndata := [] } := by
  change Contract.hopCallView target Verity.contractAddress s = _
  unfold Contract.hopCallView
  split
  · rename_i he
    simp [Verity.contractAddress, he]
  · simp [Verity.contractAddress, ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]

theorem constructor_succeeds (target : Address) (s : ContractState) :
    ∃ t, Contract.hopCall target Tokens.IdleCDOTranche._constructor s = .success () t := by
  unfold Contract.hopCall
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem hop_total {α : Type} (p : Contract α) (v : α)
    (hp : ∀ s, ∃ t, p s = .success v t) (target : Address) (s : ContractState) :
    ∃ t, Contract.hopCall target p s = .success v t := by
  unfold Contract.hopCall
  split
  · unfold Contract.selfCall
    dsimp only
    obtain ⟨t, ht⟩ := hp { s with sender := s.thisAddress, msgValue := 0, returndata := [] }
    rw [ht]; exact ⟨_, rfl⟩
  · obtain ⟨t, ht⟩ := hp (s.enterHop s.thisAddress target)
    rw [ht]; exact ⟨_, rfl⟩

theorem deploy_link_succeeds (aa bb : Address) (kind : Uint256) (hk : kind = 0 ∨ kind = 1)
    (s : ContractState) :
    ∃ t, Links.deployTrancheLink aa bb [kind] s =
      .success [addressToWord (if kind = 0 then aa else bb)] t := by
  rcases hk with rfl | rfl
  · obtain ⟨t, ht⟩ := constructor_succeeds aa s
    refine ⟨t, ?_⟩
    simp [Links.deployTrancheLink, Verity.bind, ht, Verity.pure]
  · have h10 : (1 : Uint256) ≠ 0 := by decide +kernel
    obtain ⟨t, ht⟩ := constructor_succeeds bb s
    refine ⟨t, ?_⟩
    simp [Links.deployTrancheLink, h10, Verity.bind, ht, Verity.pure]

theorem deploy_callback_value {inst : ExternalResult Address}
    (hinst : ∀ a : Address, inst.fromWords [addressToWord a] = a)
    (cdo strategy token aa bb : Address) (decimals kind : Uint256)
    (hk : kind = 0 ∨ kind = 1) (sid : Nat)
    {target : Address} {s t : ContractState} {v : Address}
    (htarget : target = cdo)
    (h : @externalCallContractWordsTo Address inst "ITrancheDeployment.deploy" target [kind]
      (Links.initializationCtx cdo strategy token aa bb decimals).adversary 1 sid s = .success v t) :
    v = if kind = 0 then aa else bb := by
  subst target
  obtain ⟨post, hhop⟩ := hop_total (Links.deployTrancheLink aa bb [kind])
    [addressToWord (if kind = 0 then aa else bb)]
    (deploy_link_succeeds aa bb kind hk) cdo s
  have hc := @externalCallContractWordsTo_withLinks Address inst
    ExecutableCallContext.stub.adversary (Links.initializationLinks cdo strategy token aa bb decimals)
    "ITrancheDeployment.deploy" cdo [kind] 1 sid s (Links.deployTrancheLink aa bb)
    [addressToWord (if kind = 0 then aa else bb)] post
    (by simp [Links.initializationLinks]) hhop (by simp)
  simp only [Contract.run] at hc
  simp only [Links.initializationCtx, ExecutableCallContext.withLinks_adversary] at h
  rw [h] at hc
  simp only [List.take, hinst, ContractResult.success.injEq] at hc
  exact hc.1

/-- ABI address round trip used by the generated creation-site decoder. -/
theorem address_roundtrip (a : Address) : wordToAddress (addressToWord a) = a := by
  apply Core.Address.ext
  change (a.toNat % Core.Uint256.modulus) % Core.Address.modulus = a.toNat
  rw [Nat.mod_eq_of_lt (show a.toNat < Core.Uint256.modulus from
    lt_trans a.isLt (by decide +kernel))]
  exact Nat.mod_eq_of_lt a.isLt


/-- Generated creation helper returns the requested deferred tranche address. -/
theorem deployTranche_value (cdo strategy token aa bb : Address) (decimals kind : Uint256)
    (hk : kind = 0 ∨ kind = 1) {target : Address} {s t : ContractState} {v : Address}
    (htarget : target = cdo)
    (h : Cdo.IdleCDOEpochVariant._deployTranche
      (Links.initializationCtx cdo strategy token aa bb decimals) target kind s = .success v t) :
    v = if kind = 0 then aa else bb := by
  subst target
  unfold Cdo.IdleCDOEpochVariant._deployTranche at h
  obtain ⟨ret, q, hs, h⟩ := bindM_success.mp h
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  apply deploy_callback_value _ cdo strategy token aa bb decimals kind hk _ rfl hs
  intro a
  change wordToAddress (addressToWord a) = a
  exact address_roundtrip a

/-- The generated creation helper preserves every address except minter. -/
theorem profile_deployTranche (n : Nat) (hn : n ≠ 5)
    (cdo strategy token aa bb : Address) (decimals : Uint256) (target : Address) (kind : Uint256)
    (values : Nat → Uint256) :
    Hoare (InitializationAddressFrame.valueFrm n values)
      (Cdo.IdleCDOEpochVariant._deployTranche
        (Links.initializationCtx cdo strategy token aa bb decimals) target kind) := by
  simp only [Cdo.IdleCDOEpochVariant._deployTranche]
  apply Hoare.bind'
  · exact InitializationAddressFrame.profile_external _ _ _ _ _ _
      (InitializationAddressFrame.profile_transition hn cdo strategy token aa bb decimals)
  · intro _; exact Hoare.pure' _


-- Keep the generated creation call as a leaf when associating the enclosing
-- initializer's binds; its generated-body summaries above discharge that leaf.
attribute [local irreducible] Cdo.IdleCDOEpochVariant._deployTranche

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
    Cdo.IdleCDOEpochVariant._allowUnlimitedSpend,
    Cdo.IdleCDOEpochVariant._getStrategyApr, Cdo.IdleCDOEpochVariant._strategyGetApr,
    Cdo.IdleCDOEpochVariant._initStrategySetAprsWithBuffer, ↓reduceIte, bind_assoc_c] at h
  repeat' first
    | (have hroot := hthis
       have hdeployed := deployTranche_value cdo strategy token aa bb decimals 0
         (Or.inl rfl) (by first | assumption | (solve | simp_all only
           [ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords])) hs
       obtain ⟨hcallThis, hkeep, _⟩ := InitializationAddressFrame.address_observations
         (fieldIndex := $key) _ (profile_deployTranche $key (by decide) cdo strategy token aa bb decimals _ _) hs
       clear hs
       try simp [show (1 : Uint256) ≠ 0 from by decide +kernel] at hdeployed
       cases hdeployed
       normalize_address_projection
       try simp [ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords] at hcallThis)
    | (have hroot := hthis
       have hdeployed := deployTranche_value cdo strategy token aa bb decimals 1
         (Or.inr rfl) (by first | assumption | (solve | simp_all only
           [ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords])) hs
       obtain ⟨hcallThis, hkeep, _⟩ := InitializationAddressFrame.address_observations
         (fieldIndex := $key) _ (profile_deployTranche $key (by decide) cdo strategy token aa bb decimals _ _) hs
       clear hs
       try simp [show (1 : Uint256) ≠ 0 from by decide +kernel] at hdeployed
       cases hdeployed
       normalize_address_projection
       try simp [ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords] at hcallThis)
    | (obtain ⟨hcallThis, hkeep, _⟩ := InitializationAddressFrame.address_observations
         (fieldIndex := $key) _ (profile_deployTranche $key (by decide) cdo strategy token aa bb decimals _ _) hs
       clear hs; normalize_address_projection)
    | (rw [strategyToken_view] at hs; simp only [ContractResult.success.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs)
    | (obtain ⟨hcallThis, hkeep, _⟩ := InitializationAddressFrame.external_address_observations (fieldIndex := $key) cdo strategy token aa bb decimals _ _ _ _ _ (by decide) hs; clear hs; normalize_address_projection)
    | (obtain ⟨_, _, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs; clear hs)
    | (obtain ⟨_, hkeep, _⟩ := InitializationAddressFrame.address_observations (fieldIndex := $key) _ (fun _ => InitializationAddressFrame.profile_view _ _) hs; clear hs; normalize_address_projection)
    | (obtain ⟨_, hkeep, _⟩ := InitializationAddressFrame.address_observations (fieldIndex := $key) _ (fun _ => InitializationAddressFrame.profile_hop _ _ (InitializationAddressFrame.profile_setAprs _ _ _ _)) hs; clear hs; normalize_address_projection)
    | (obtain ⟨rfl, rfl⟩ := pure_success.mp hs)
    | (have hroot := hthis; split at hs; first | (obtain ⟨rfl, rfl⟩ := pure_success.mp hs) | vprim! hs)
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

/-- The CDO stores the generated strategy's own share-token address. -/
theorem initialize_share_field (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256)
    {s t : ContractState} {v : Unit}
    (h : Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split s = .success v t) :
    t.readAddrSlot Cdo.IdleCDOEpochVariant.strategyToken.slot = strategy := by
  initialize_address_observation 213

/-- Both strategy underlying-token fields survive its owner gate transaction. -/
theorem strategySetup_token_fields {ctx : ExecutableCallContext} {s t : ContractState}
    {strategy token owner manager borrower cdo : Address} {name : String} {apr : Uint256} {v : Unit}
    (hne : s.thisAddress ≠ strategy)
    (h : Initialization.strategySetup ctx strategy token owner manager borrower cdo name apr s = .success v t) :
    wordToAddress (t.storageWords (.scoped strategy.toNat (.addr 201))) = token ∧
    wordToAddress (t.storageWords (.scoped strategy.toNat (.addr 204))) = token := by
  unfold Initialization.strategySetup at h
  obtain ⟨_, q, hfirst, hlast⟩ := bindM_success.mp h
  obtain ⟨first, hi, rfl⟩ := (hopCall_success hne).mp hfirst
  obtain ⟨last, hw, rfl⟩ := (hopCall_success (show
    (s.exitHop first s.thisAddress strategy).thisAddress ≠ strategy from hne)).mp hlast
  have ht := (Initialization.strategy_initialize_observations hi).2.2.1
  have hu := (Initialization.strategy_initialize_observations hi).2.2.2.1
  have hf := (Initialization.strategy_whitelist_observations hw).2.2.2
  constructor
  · rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
    change wordToAddress (last.storageWords (.addr 201)) = token
    rw [hf _ (by decide)]
    change ((s.exitHop first s.thisAddress strategy).enterHop s.thisAddress strategy).readAddrSlot 201 = token
    rw [ContractState.enterHop_readAddrSlot]
    rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
    exact ht
  · rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
    change wordToAddress (last.storageWords (.addr 204)) = token
    rw [hf _ (by decide)]
    change ((s.exitHop first s.thisAddress strategy).enterHop s.thisAddress strategy).readAddrSlot 204 = token
    rw [ContractState.enterHop_readAddrSlot]
    rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
    exact hu

/-- The first deferred creation address becomes the CDO's AA tranche. -/
theorem initialize_aa_field (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256)
    {s t : ContractState} {v : Unit} (hthis : s.thisAddress = cdo)
    (h : Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split s = .success v t) :
    t.readAddrSlot Cdo.IdleCDOEpochVariant.AATranche.slot = aa := by
  initialize_address_observation 214

/-- The second deferred creation address becomes the CDO's BB tranche. -/
theorem initialize_bb_field (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256)
    {s t : ContractState} {v : Unit} (hthis : s.thisAddress = cdo)
    (h : Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split s = .success v t) :
    t.readAddrSlot Cdo.IdleCDOEpochVariant.BBTranche.slot = bb := by
  initialize_address_observation 215

end ParetoCreditVault.Audit.Verity.Source.InitializationWiring
