import ParetoCreditVault.Audit.Verity.Source.Steps.StrategyRequest

namespace ParetoCreditVault.Audit.Verity.Source.Steps

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Strategy

/-- APR-zero settlement post-state. Each struct member is a separate word
on the generated model's mapping-chain channel. -/
def apr0SettledState (s : ContractState) (user : Address) : ContractState :=
  let principal := s.readMapChain 219 [user.toNat] 0
  let reqEpoch := s.readMapChain 219 [user.toNat] 1
  if principal == 0 then s
  else if reqEpoch >= s.readSlot 216 then s
  else
    let settled := s.writeMapChain 219 [user.toNat] 2
      (EVM.Uint256.add (s.readMapChain 219 [user.toNat] 2) principal)
    let rate := s.readMapUint 220 reqEpoch
    let credited := if rate != 0 then
      settled.writeMapChain 219 [user.toNat] 3
        (EVM.Uint256.add (s.readMapChain 219 [user.toNat] 3)
          (EVM.Uint256.div (EVM.Uint256.mul principal rate) 1000000000000000000))
      else settled
    (credited.writeMapChain 219 [user.toNat] 0 0).writeMapChain 219 [user.toNat] 1 0

set_option maxHeartbeats 1200000 in
/-- Complete state effect of the generated APR-zero settlement helper. -/
theorem settleApr0_success (user : Address) {s t : ContractState} {v : Unit}
    (h : IdleCreditVault._settleApr0 user s = .success v t) :
    t = apr0SettledState s user := by
  simp [IdleCreditVault._settleApr0, IdleCreditVault.structMember,
    IdleCreditVault.setStructMember, pure_bind_c] at h
  request_run
  all_goals simp_all [apr0SettledState, IdleCreditVault.epochNumber,
    IdleCreditVault.apr0RateByEpoch, IdleCreditVault.ZERO]

/-- APR-zero request post-state, including any settlement of an older
principal before the new principal is recorded. -/
def apr0RequestState (s : ContractState) (amount : Uint256) (user : Address) : ContractState :=
  let t := apr0SettledState s user
  let principal := t.readMapChain 219 [user.toNat] 0
  let stamped := if principal == 0 then
    t.writeMapChain 219 [user.toNat] 1 (t.readSlot 216) else t
  let recorded := stamped.writeMapChain 219 [user.toNat] 0 (EVM.Uint256.add principal amount)
  recorded.writeSlot 218 (EVM.Uint256.add (t.readSlot 218) amount)

set_option maxHeartbeats 1200000 in
/-- Complete state effect of the generated APR-zero request helper. -/
theorem requestWithdrawApr0_success (amount : Uint256) (user : Address)
    {s t : ContractState} {v : Unit}
    (h : IdleCreditVault._requestWithdrawApr0 amount user s = .success v t) :
    t = apr0RequestState s amount user := by
  simp [IdleCreditVault._requestWithdrawApr0, IdleCreditVault.structMember,
    IdleCreditVault.setStructMember, pure_bind_c] at h
  request_run
  all_goals obtain rfl := settleApr0_success user (by assumption)
  all_goals simp_all [apr0RequestState, IdleCreditVault.epochNumber,
    IdleCreditVault.apr0TotalPrincipal]

/-- Settlement preserves journal independence. -/
@[simp] theorem apr0Settled_event (s : ContractState) (e : Event) (user : Address) :
    apr0SettledState (withEvent s e) user = withEvent (apr0SettledState s user) e := by
  simp only [apr0SettledState, request_event_readMapChain, request_event_readMapUint,
    withEvent_readSlot]
  split_ifs <;> simp

@[simp] theorem apr0Settled_calls (s : ContractState) (c : List ExternalCall) (r : List Nat)
    (user : Address) :
    apr0SettledState (withCallsRd s c r) user = withCallsRd (apr0SettledState s user) c r := by
  simp only [apr0SettledState, request_calls_readMapChain, request_calls_readMapUint,
    withCallsRd_readSlot]
  split_ifs <;> simp

@[simp] theorem apr0Request_event (s : ContractState) (e : Event) (amount : Uint256) (user : Address) :
    apr0RequestState (withEvent s e) amount user = withEvent (apr0RequestState s amount user) e := by
  simp only [apr0RequestState, apr0Settled_event, request_event_readMapChain, withEvent_readSlot]
  split_ifs <;> simp

@[simp] theorem apr0Request_calls (s : ContractState) (c : List ExternalCall) (r : List Nat)
    (amount : Uint256) (user : Address) :
    apr0RequestState (withCallsRd s c r) amount user =
      withCallsRd (apr0RequestState s amount user) c r := by
  simp only [apr0RequestState, apr0Settled_calls, request_calls_readMapChain, withCallsRd_readSlot]
  split_ifs <;> simp

end ParetoCreditVault.Audit.Verity.Source.Steps
