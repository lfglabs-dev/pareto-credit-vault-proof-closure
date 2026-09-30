import ParetoCreditVault.Audit.Verity.Source.Initialization
import ParetoCreditVault.Audit.Verity.Source.InitializationFrame
import ParetoCreditVault.Audit.Verity.Source.Invariant

/-!
Deployment components against the reviewed M4 DeployState. Universal full
DeployState closure and initial receipt accounting remain open. The driver below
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
open ParetoCreditVault.Audit.Common.Exec InitializationFrame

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

/-- The entire generated deployment preserves zero balance mappings in every world. -/
theorem run_maps (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String) :
    ParetoCreditVault.Audit.Common.Exec.Hoare InitializationFrame.mapsFrm
      (run (Links.initializationCtx cdo strategy token aa bb decimals)
        cdo strategy token owner manager borrower fund name apr limit split) := by
  unfold run
  apply Hoare.bind' (maps_hop _ _ (maps_initializeStrategy _ _ _ _ _ _ _))
  intro _
  apply Hoare.bind' (maps_hop _ _ (maps_whitelist cdo))
  intro _
  exact maps_hop _ _ (maps_initializeCdo cdo strategy token aa bb decimals limit fund owner split)

/-- Both A-TOK-1 components established by full generated deployment from
fresh global storage. The sums range over all Fin (2^160) addresses. -/
theorem run_tokenConsistency
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    let after := t.enterHop owner cdo
    Invariant.TokenConsistency after (Invariant.tokenOf after) Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot ∧
    Invariant.TokenConsistency after (Invariant.strategyOf after) Strategy.ERC20Upgradeable._balances.slot Strategy.ERC20Upgradeable._totalSupply.slot := by
  have hi : InitializationFrame.MapsZero s := ⟨fun n u => hfresh _, fun c n u => hfresh _⟩
  have hz := (run_maps cdo strategy token aa bb owner manager borrower fund decimals apr limit split name s v t hi h).2
  have ha : InitializationFrame.MapsZero (t.enterHop owner cdo) := InitializationFrame.maps_switch t _ _ hz
  exact ⟨tokenConsistency_of_zero_balances (ha.2 _ _), tokenConsistency_of_zero_balances (ha.2 _ _)⟩

/-- Observe the state of a successful transaction. -/
def resultState (p : Contract Unit) (s : ContractState) : ContractState :=
  match p s with | .success _ t => t | .revert _ _ => s

/-- The result-state observer preserves a proved mapping invariant on success
and returns the pre-state on failure. -/
theorem resultState_maps (p : Contract Unit) (s : ContractState)
    (hp : Hoare mapsFrm p) (hi : MapsZero s) : MapsZero (resultState p s) := by
  unfold resultState
  cases he : p s with
  | success v t => exact (hp s v t hi he).2
  | «revert» msg t => exact hi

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

/-- Balance mappings in all worlds stay zero through actual generated calls. -/
theorem after_maps_zero : MapsZero after :=
  maps_enter driverAfter owner cdo
    (resultState_maps program fresh
      (run_maps cdo strategy underlying aa bb owner manager borrower fund 6 0 0 100000 "Borrower")
      ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩)

theorem after_underlying_consistent : Invariant.TokenConsistency after (Invariant.tokenOf after)
    Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot :=
  tokenConsistency_of_zero_balances (after_maps_zero.2 _ _)

theorem after_strategy_consistent : Invariant.TokenConsistency after (Invariant.strategyOf after)
    Strategy.ERC20Upgradeable._balances.slot Strategy.ERC20Upgradeable._totalSupply.slot :=
  tokenConsistency_of_zero_balances (after_maps_zero.2 _ _)

/-- Full DeployState witness on the result of the generated deployment. -/
theorem after_deployState : Invariant.DeployState after :=
  ⟨after_wiring, after_underlying_consistent, after_strategy_consistent,
    after_recovery_initialized, after_allowances⟩

theorem after_fee : Invariant.FeeBound after := by
  unfold Invariant.FeeBound
  decide +kernel

theorem after_emptyAA : Invariant.EmptyOrCheckpoint after (Invariant.aaOf after)
    Cdo.IdleCDOEpochVariant.priceAA.slot Cdo.IdleCDOEpochVariant.lastNAVAA.slot := by
  left
  rw [after_addresses.2.2.1]
  unfold Price1Proof.supplyOf
  decide +kernel

theorem after_emptyBB : Invariant.EmptyOrCheckpoint after (Invariant.bbOf after)
    Cdo.IdleCDOEpochVariant.priceBB.slot Cdo.IdleCDOEpochVariant.lastNAVBB.slot := by
  left
  rw [after_addresses.2.2.2]
  unfold Price1Proof.supplyOf
  decide +kernel

theorem after_reserve : Invariant.ReserveBound after := by
  unfold Invariant.ReserveBound
  rw [after_maps_zero.2]
  rw [after_addresses.2.1]
  decide +kernel

end Witness

end ParetoCreditVault.Audit.Verity.Source.Deployment
