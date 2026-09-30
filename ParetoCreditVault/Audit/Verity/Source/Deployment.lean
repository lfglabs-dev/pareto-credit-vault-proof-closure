import ParetoCreditVault.Audit.Verity.Source.Initialization
import ParetoCreditVault.Audit.Verity.Source.Invariant

/-!
Deployment closure against the reviewed M4 DeployState. The driver below
composes generated entrypoints through the existing cross-contract hop
semantics; it does not define replacement storage transitions. The owner
configuration transaction is required because initialize does not set idleCDO.
-/
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Verity.Source

/-- A fresh global storage world (including every parked contract world). -/
def Fresh (s : ContractState) : Prop := ∀ key, s.storageWords key = 0

/-- Full-address-domain A-TOK-1 follows from zero balances. The supply bound
is the Uint256 bound, with no machine arithmetic or finite-domain truncation. -/
theorem tokenConsistency_of_zero_balances {s : ContractState} {token : Address}
    {balances supply : Nat}
    (h : ∀ u : Address, s.storageWords (.scoped token.toNat (.map balances u)) = 0) :
    Invariant.TokenConsistency s token balances supply := by
  constructor
  · simp only [h, Core.Uint256.val_zero, Finset.sum_const_zero, Nat.zero_le]
  · exact (s.storageWords (.contractSlot token.toNat supply)).isLt

/-- The strategy deployment prefix establishes A-TOK-1 in both token worlds
from every fresh global state. Preservation through CDO initialization is a
separate obligation, so this does not discharge the full A-DEPLOY-1. -/
theorem strategy_setup_tokenConsistency
    {ctx : ExecutableCallContext} {s t : ContractState}
    {strategy token owner manager borrower cdo : Address} {name : String} {apr : Uint256}
    {v : Unit} (hne : s.thisAddress ≠ strategy) (hfresh : Fresh s)
    (h : Initialization.strategySetup ctx strategy token owner manager borrower cdo name apr s = .success v t) :
    Invariant.TokenConsistency t token Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot ∧
    Invariant.TokenConsistency t strategy Strategy.ERC20Upgradeable._balances.slot
      Strategy.ERC20Upgradeable._totalSupply.slot := by
  have hz := Initialization.strategy_setup_zero_balances hne hfresh h
  exact ⟨tokenConsistency_of_zero_balances (hz _ _),
    tokenConsistency_of_zero_balances (hz _ _)⟩

/-- Deployment transactions in source order. The CDO call uses the generated
child initializer, which dispatches its _additionalInit override exactly once.
The driver executes at the deployer/owner address; callee sender = owner. -/
def run (ctx : ExecutableCallContext) (cdo strategy token owner manager borrower fund : Address)
    (borrowerName : String) (apr limit split : Uint256) : Contract Unit := do
  Contract.hopCall strategy
    (Strategy.IdleCreditVault.«initialize» ctx token owner manager borrower borrowerName apr)
  Contract.hopCall strategy (Strategy.IdleCreditVault.setWhitelistedCDO cdo)
  Contract.hopCall cdo
    (Cdo.IdleCDOEpochVariant.«initialize» ctx limit token fund owner zeroAddress strategy split)

/-- Observe the state of a successful transaction. -/
def resultState (p : Contract Unit) (s : ContractState) : ContractState :=
  match p s with | .success _ t => t | .revert _ _ => s

namespace Witness
open Initialization.Witness

/-- The deployer driver starts with every plain and parked storage word zero. -/
def fresh : ContractState :=
  { _root_.Verity.defaultState with thisAddress := owner, sender := owner, blockTimestamp := 1000000 }

abbrev fund : Address := 12
abbrev program : Contract Unit := run ctx cdo strategy underlying owner manager borrower fund "Borrower" 0 0 100000

def succeeds : Bool :=
  match program fresh with
  | .success _ _ => true
  | .revert _ _ => false

/-- Kernel success witness for strategy initialization, gate configuration,
CDO initialization, both generated tranche constructors, and the epoch hook. -/
theorem succeeds_true : succeeds = true := by decide +kernel

def driverAfter : ContractState := resultState program fresh

/-- Inspect the CDO's world after the generated deployment transactions. -/
def after : ContractState := driverAfter.enterHop owner cdo

theorem fresh_storage_zero (k : StorageKey) : fresh.storageWords k = 0 := rfl

theorem addresses_distinct : List.Pairwise (· ≠ ·)
    [cdo, strategy, underlying, aa, bb, owner, manager, borrower, fund, zeroAddress] := by
  decide +kernel

/-- Concrete generated deployment wiring, including both constructor minters. -/
theorem after_wiring : Invariant.DeploymentWiring after := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Concrete addresses produced by the generated initializer. -/
theorem after_addresses : Invariant.tokenOf after = underlying ∧
    Invariant.strategyOf after = strategy ∧ Invariant.aaOf after = aa ∧
    Invariant.bbOf after = bb := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor <;> decide +kernel

theorem after_recovery_initialized : Invariant.RecoveryInitialized after := by
  unfold Invariant.RecoveryInitialized
  rw [after_addresses.2.1]
  decide +kernel

theorem after_allowances : Invariant.DeploymentAllowances after := by
  constructor <;> decide +kernel

end Witness

end ParetoCreditVault.Audit.Verity.Source.Deployment
