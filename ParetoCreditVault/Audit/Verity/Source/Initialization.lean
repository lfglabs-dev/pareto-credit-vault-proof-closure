import ParetoCreditVault.Audit.Verity.Source.LinksInitialization
import ParetoCreditVault.Audit.Common.Exec

/-!
Initialization success summaries for the generated source model.
Metadata projection and deferred deployment boundaries are recorded in G29.
No replacement transition is defined here.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace ParetoCreditVault.Audit.Verity.Source.Initialization
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Strategy

/-- Every successful generated strategy initialization sets the recovery flag.
This summary requires no assumption about the pre-existing recovery word. -/
theorem strategy_initialize_recovery
    {ctx : ExecutableCallContext} {s t : ContractState}
    {token owner manager borrower : Address} {name : String} {apr : Uint256}
    {v : Unit}
    (h : IdleCreditVault.«initialize» ctx token owner manager borrower name apr s =
      .success v t) :
    t.readSlot IdleCreditVault.defaultRecoveryInitialized.slot = 1 := by
  unfold IdleCreditVault.«initialize» at h
  simp only [IdleCreditVault._transferOwnership, IdleCreditVault.transferOwnership, ↓reduceIte, Contract.bind_assoc, bind_assoc_c] at h
  repeat' vstep
  vfinish
  simp [ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
    ContractState.writeAddrSlot, ContractState.withStorageWords,
    IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault._initializing]

/-- Numeric/address observations needed to transport a fresh strategy world
through a deployment hop. Initialization neither mints shares nor changes
any mapping or another contract's parked storage. -/
theorem strategy_initialize_observations
    {ctx : ExecutableCallContext} {s t : ContractState}
    {token owner manager borrower : Address} {name : String} {apr : Uint256}
    {v : Unit}
    (h : IdleCreditVault.«initialize» ctx token owner manager borrower name apr s =
      .success v t) :
    t.thisAddress = s.thisAddress ∧ t.sender = s.sender ∧
    t.readAddrSlot IdleCreditVault.token.slot = token ∧
    t.readAddrSlot IdleCreditVault.underlyingToken.slot = token ∧
    t.readAddrSlot IdleCreditVault.idleCDO.slot = s.readAddrSlot IdleCreditVault.idleCDO.slot ∧
    t.readSlot IdleCreditVault._totalSupply.slot = s.readSlot IdleCreditVault._totalSupply.slot ∧
    (∀ n u, t.storageWords (.map n u) = s.storageWords (.map n u)) ∧
    (∀ n u w, t.storageWords (.map2 n u w) = s.storageWords (.map2 n u w)) ∧
    (∀ c n, t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)) ∧
    (∀ c k, t.storageWords (.scoped c k) = s.storageWords (.scoped c k)) ∧
    (∀ n u, t.storageWords (.mapUint n u) = s.storageWords (.mapUint n u)) ∧
    (∀ n ks w, t.storageWords (.mapChain n ks w) = s.storageWords (.mapChain n ks w)) ∧
    (∀ n, n ≠ 0 → n ≠ 1000001 → n ≠ 151 → n ≠ 202 → n ≠ 203 →
      n ≠ 206 → n ≠ 217 → n ≠ 221 → n ≠ 231 → t.readSlot n = s.readSlot n) := by
  unfold IdleCreditVault.«initialize» at h
  simp only [IdleCreditVault._transferOwnership, IdleCreditVault.transferOwnership,
    ↓reduceIte, bind_assoc_c] at h
  repeat' vstep
  obtain ⟨_, _, rfl⟩ := staticCall_frame "IDeploymentDecimals.decimals" token [] ctx.adversary 1 0 _ _ _ hs
  vfinish
  simp [ContractState.readSlot, ContractState.readAddrSlot, ContractState.storage,
    ContractState.storageAddr, ContractState.writeSlot, ContractState.writeAddrSlot,
    IdleCreditVault.token, IdleCreditVault.underlyingToken, IdleCreditVault.idleCDO,
    IdleCreditVault._totalSupply, IdleCreditVault._initialized, IdleCreditVault._initializing,
    IdleCreditVault._owner, IdleCreditVault._status, IdleCreditVault.tokenDecimals,
    IdleCreditVault.oneToken, IdleCreditVault.borrower, IdleCreditVault.manager,
    IdleCreditVault.maxApr, IdleCreditVault.lastApr, IdleCreditVault.unscaledApr,
    IdleCreditVault.defaultRecoveryInitialized]
  intro n h0 hInitializing hStatus hDecimals hUnit hApr hUnscaled hMax hRecovery
  simp_all

/-- The owner configuration entry sets the CDO gate and preserves every
other storage key, including the initialized recovery flag. -/
theorem strategy_whitelist_observations {s t : ContractState} {cdo : Address} {v : Unit}
    (h : IdleCreditVault.setWhitelistedCDO cdo s = .success v t) :
    t.thisAddress = s.thisAddress ∧ t.sender = s.sender ∧
    t.readAddrSlot IdleCreditVault.idleCDO.slot = cdo ∧
    (∀ k, k ≠ .addr IdleCreditVault.idleCDO.slot → t.storageWords k = s.storageWords k) := by
  unfold IdleCreditVault.setWhitelistedCDO at h
  simp only [↓reduceIte, bind_assoc_c] at h
  repeat' vstep
  vfinish
  simp [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeAddrSlot,
    IdleCreditVault.idleCDO]
  intro k hk
  simp [hk]

/-- Compose the generated strategy initializer with its owner-only CDO
configuration transaction. The executing driver is the deploying owner. -/
def strategySetup (ctx : ExecutableCallContext) (strategy token owner manager borrower cdo : Address)
    (name : String) (apr : Uint256) : Contract Unit := do
  Contract.hopCall strategy (IdleCreditVault.«initialize» ctx token owner manager borrower name apr)
  Contract.hopCall strategy (IdleCreditVault.setWhitelistedCDO cdo)

/-- Successful generated strategy deployment initializes recovery and installs
its CDO caller gate in the parked strategy world. -/
theorem strategy_setup_recovery_and_gate
    {ctx : ExecutableCallContext} {s t : ContractState}
    {strategy token owner manager borrower cdo : Address} {name : String} {apr : Uint256}
    {v : Unit} (hne : s.thisAddress ≠ strategy)
    (h : strategySetup ctx strategy token owner manager borrower cdo name apr s = .success v t) :
    t.storageWords (.contractSlot strategy.toNat IdleCreditVault.defaultRecoveryInitialized.slot) = 1 ∧
    wordToAddress (t.storageWords (.scoped strategy.toNat (.addr IdleCreditVault.idleCDO.slot))) = cdo := by
  unfold strategySetup at h
  peel unit middle hi
  obtain ⟨first, hiBody, rfl⟩ := (hopCall_success hne).mp hi
  obtain ⟨last, hw, rfl⟩ := (hopCall_success (show
    (s.exitHop first s.thisAddress strategy).thisAddress ≠ strategy from hne)).mp h
  have hwobs := strategy_whitelist_observations hw
  constructor
  · rw [ContractState.exitHop_contractSlot_callee]
    rw [hwobs.2.2.2 (.slot IdleCreditVault.defaultRecoveryInitialized.slot) (by simp)]
    change (s.exitHop first s.thisAddress strategy).storageWords
      (.contractSlot strategy.toNat IdleCreditVault.defaultRecoveryInitialized.slot) = 1
    rw [ContractState.exitHop_contractSlot_callee]
    exact strategy_initialize_recovery hiBody
  · rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
    exact hwobs.2.2.1

/-- Fresh strategy setup preserves zero balances in every token world,
including the complete address domain used by A-TOK-1. -/
theorem strategy_setup_zero_balances
    {ctx : ExecutableCallContext} {s t : ContractState}
    {strategy token owner manager borrower cdo : Address} {name : String} {apr : Uint256}
    {v : Unit} (hne : s.thisAddress ≠ strategy)
    (hfresh : ∀ k, s.storageWords k = 0)
    (h : strategySetup ctx strategy token owner manager borrower cdo name apr s = .success v t) :
    ∀ c n u, t.storageWords (.scoped c (.map n u)) = 0 := by
  unfold strategySetup at h
  peel setupValue middle hi
  obtain ⟨first, hiBody, rfl⟩ := (hopCall_success hne).mp hi
  obtain ⟨last, hw, rfl⟩ := (hopCall_success (show
    (s.exitHop first s.thisAddress strategy).thisAddress ≠ strategy from hne)).mp h
  rcases strategy_initialize_observations hiBody with
    ⟨hthis, hsender, htok, hunder, hgate, hsupply, hmap, hmap2, hcontract,
      hscoped, hmapUint, hmapChain, hscalar⟩
  have hwframe := (strategy_whitelist_observations hw).2.2.2
  have firstPlain (n : Nat) (u : Address) : first.storageWords (.map n u) = 0 := by
    rw [hmap]
    simp [ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, hfresh]
  have firstParked (c n : Nat) (u : Address) : first.storageWords (.scoped c (.map n u)) = 0 := by
    rw [hscoped]
    simp [ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, hfresh]
  have middlePlain (n : Nat) (u : Address) :
      (s.exitHop first s.thisAddress strategy).storageWords (.map n u) = 0 := by
    simp [ContractState.exitHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, firstParked]
  have middleParked (c n : Nat) (u : Address) :
      (s.exitHop first s.thisAddress strategy).storageWords (.scoped c (.map n u)) = 0 := by
    simp [ContractState.exitHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, firstPlain, firstParked]
  have lastPlain (n : Nat) (u : Address) : last.storageWords (.map n u) = 0 := by
    rw [hwframe (.map n u) (by simp)]
    simp only [ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords]
    exact middleParked _ _ _
  have lastParked (c n : Nat) (u : Address) : last.storageWords (.scoped c (.map n u)) = 0 := by
    rw [hwframe (.scoped c (.map n u)) (by simp)]
    simp only [ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords]
    simp [middlePlain, middleParked]
  intro c n u
  simp [ContractState.exitHop, ContractState.switchSlotWorld,
    ContractState.withStorageWords, lastPlain, lastParked]


namespace Witness
abbrev cdo : Address := 7
abbrev strategy : Address := 3
abbrev underlying : Address := 4
abbrev aa : Address := 1
abbrev bb : Address := 2
abbrev owner : Address := 9
abbrev manager : Address := 10
abbrev borrower : Address := 11
abbrev ctx : ExecutableCallContext :=
  Links.initializationCtx cdo strategy underlying aa bb 6

/-- Concrete zero-storage proxy state, before strategy initialization. -/
def fresh : ContractState :=
  { _root_.Verity.defaultState with thisAddress := strategy, sender := owner, blockTimestamp := 1000000 }

theorem fresh_storage_zero (k : StorageKey) : fresh.storageWords k = 0 := rfl

def succeeds : Bool :=
  match IdleCreditVault.«initialize» ctx underlying owner manager borrower "Borrower" 0 fresh with
  | .success _ _ => true
  | .revert _ _ => false

/-- Kernel non-vacuity of the generated strategy initializer. -/
theorem succeeds_true : succeeds = true := by decide +kernel

theorem strategy_initialization_witness :
    ∃ v t, IdleCreditVault.«initialize» ctx underlying owner manager borrower "Borrower" 0 fresh =
      .success v t ∧ t.readSlot IdleCreditVault.defaultRecoveryInitialized.slot = 1 := by
  cases h : IdleCreditVault.«initialize» ctx underlying owner manager borrower "Borrower" 0 fresh with
  | success v t => exact ⟨v, t, rfl, strategy_initialize_recovery h⟩
  | «revert» msg t =>
      have hs := succeeds_true
      simp [succeeds, h] at hs

end Witness

end ParetoCreditVault.Audit.Verity.Source.Initialization
