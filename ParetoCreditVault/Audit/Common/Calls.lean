import Verity.Core

/-!
Provisional call adapter for the single logical accounting world.
All balances, allowances, CDO/strategy storage, receipts and committed events
must live inside this ContractState. There is no second ledger. The namespace
layout is not frozen. These lemmas are infrastructure, not public guarantees.

This represents decoded zero-native-value accounting calls. ABI, gas, bytecode,
deployment and arbitrary external code are not represented. Production call
sites must supply canonical in-scope callee bodies. Internal calls use ordinary
Verity.bind. External self-calls replace sender even when target = thisAddress.
-/
namespace ParetoCreditVault.Audit.Common.Calls
open Verity

/-- Enter a nonpayable frame in the SAME world. Arguments are Lean parameters;
the caller's ABI/memory buffers are not callee inputs. -/
def enter (target : Address) (s : ContractState) : ContractState :=
  { s with
    sender := s.thisAddress,
    thisAddress := target,
    msgValue := 0,
    calldataSize := 0,
    calldata := [],
    memory := fun _ => 0,
    returndata := [],
    selfBalance := 0 }

/-- Commit accounting storage and observations; retain caller context and
frame-local buffers. Environment fields are immutable in this source model. -/
def commit (caller callee : ContractState) : ContractState :=
  { caller with
    storageWords := callee.storageWords,
    storageArray := callee.storageArray,
    knownAddresses := callee.knownAddresses,
    events := callee.events,
    calls := callee.calls }

/-- Execute the body, never an assumed return or precomputed poststate.
Attempt diagnostics, if collected by tests, are separate from committed state. -/
def external (target : Address) (body : Contract α) : Contract α := fun s =>
  match body (enter target s) with
  | .success value after => .success value (commit s after)
  | .revert reason _ => .revert reason s

/-- Solidity catches the external call, not its success continuation. -/
def tryExternal (target : Address) (body : Contract α)
    (onSuccess : α → Contract β) (onFailure : String → Contract β) : Contract β :=
  fun s => match external target body s with
  | .success value after => onSuccess value after
  | .revert reason snapshot => onFailure reason snapshot

theorem enter_sender (target : Address) (s : ContractState) :
    (enter target s).sender = s.thisAddress := rfl

theorem enter_self_sender (s : ContractState) :
    (enter s.thisAddress s).sender = s.thisAddress := rfl

theorem enter_storage (target : Address) (s : ContractState) :
    (enter target s).storageWords = s.storageWords := rfl

theorem commit_storage (caller callee : ContractState) :
    (commit caller callee).storageWords = callee.storageWords := rfl

theorem commit_context (caller callee : ContractState) :
    (commit caller callee).sender = caller.sender ∧
    (commit caller callee).thisAddress = caller.thisAddress ∧
    (commit caller callee).msgValue = caller.msgValue := ⟨rfl, rfl, rfl⟩

theorem external_success (target : Address) (body : Contract α)
    (s after : ContractState) (value : α)
    (h : body (enter target s) = .success value after) :
    external target body s = .success value (commit s after) := by
  simp only [external, h]

theorem external_failure (target : Address) (body : Contract α)
    (s attempted : ContractState) (reason : String)
    (h : body (enter target s) = .revert reason attempted) :
    external target body s = .revert reason s := by
  simp only [external, h]

/-- Failed intermediate writes restore the whole world because token balances,
receipts and logs are inside the sole ContractState. -/
theorem transaction_failure (body : Contract α) (s attempted : ContractState)
    (reason : String) (h : body s = .revert reason attempted) :
    body.run s = .revert reason s := by
  simp only [Contract.run, h]

theorem late_failure (first : Contract α) (continuation : α → Contract β)
    (s middle attempted : ContractState) (value : α) (reason : String)
    (hp : first s = .success value middle)
    (hf : continuation value middle = .revert reason attempted) :
    (Verity.bind first continuation).run s = .revert reason s := by
  simp only [Contract.run, Verity.bind, hp, hf]

theorem caught_failure_starts_at_snapshot (target : Address) (body : Contract α)
    (onSuccess : α → Contract β) (onFailure : String → Contract β)
    (s attempted : ContractState) (reason : String)
    (h : body (enter target s) = .revert reason attempted) :
    tryExternal target body onSuccess onFailure s = onFailure reason s := by
  simp only [tryExternal, external, h]

theorem success_body_failure_is_not_caught (target : Address) (body : Contract α)
    (onSuccess : α → Contract β) (onFailure : String → Contract β)
    (s after attempted : ContractState) (value : α) (reason : String)
    (hc : body (enter target s) = .success value after)
    (hf : onSuccess value (commit s after) = .revert reason attempted) :
    (tryExternal target body onSuccess onFailure).run s = .revert reason s := by
  simp only [Contract.run, tryExternal, external, hc, hf]

end ParetoCreditVault.Audit.Common.Calls
