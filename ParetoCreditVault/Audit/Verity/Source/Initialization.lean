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
