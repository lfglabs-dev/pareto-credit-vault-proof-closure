import ParetoCreditVault.Audit.Verity.Source.Steps.RequestState

namespace ParetoCreditVault.Audit.Verity.Source.Steps

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec

@[simp] theorem request_event_readMap (s : ContractState) (e : Event) (n : Nat) (a : Address) :
    (withEvent s e).readMap n a = s.readMap n a := by
  rfl

@[simp] theorem request_calls_readMap (s : ContractState) (c : List ExternalCall) (r : List Nat) (n : Nat) (a : Address) :
    (withCallsRd s c r).readMap n a = s.readMap n a := by
  rfl

@[simp] theorem request_event_readMapUint (s : ContractState) (e : Event) (n : Nat) (a : Uint256) :
    (withEvent s e).readMapUint n a = s.readMapUint n a := by
  rfl

@[simp] theorem request_calls_readMapUint (s : ContractState) (c : List ExternalCall) (r : List Nat) (n : Nat) (a : Uint256) :
    (withCallsRd s c r).readMapUint n a = s.readMapUint n a := by
  rfl

@[simp] theorem request_event_readMapChain (s : ContractState) (e : Event) (n : Nat) (ks : List Nat) (o : Nat) :
    (withEvent s e).readMapChain n ks o = s.readMapChain n ks o := by
  rfl

@[simp] theorem request_calls_readMapChain (s : ContractState) (c : List ExternalCall) (r : List Nat) (n : Nat) (ks : List Nat) (o : Nat) :
    (withCallsRd s c r).readMapChain n ks o = s.readMapChain n ks o := by
  rfl

@[simp] theorem request_map_readMap (s : ContractState) (m : Nat) (k : Address) (v : Uint256) (n : Nat) (a : Address) :
    (mapState s m k v).readMap n a = if n = m ∧ a = k then v else s.readMap n a := by
  simp [mapState, ContractState.readMap, ContractState.storageMap, ContractState.writeMap]

@[simp] theorem request_map_readMapUint (s : ContractState) (m : Nat) (k : Address) (v : Uint256) (n : Nat) (a : Uint256) :
    (mapState s m k v).readMapUint n a = s.readMapUint n a := by
  change (s.writeMap m k v).readMapUint n a = _
  simp [ContractState.readMapUint]

@[simp] theorem request_map_readMapChain (s : ContractState) (m : Nat) (k : Address) (v : Uint256) (n : Nat) (ks : List Nat) (o : Nat) :
    (mapState s m k v).readMapChain n ks o = s.readMapChain n ks o := by
  change (s.writeMap m k v).readMapChain n ks o = _
  exact ContractState.readMapChain_writeMap s m k v n ks o

@[simp] theorem request_slot_readMap (s : ContractState) (m : Nat) (v : Uint256) (n : Nat) (a : Address) :
    (s.writeSlot m v).readMap n a = s.readMap n a := by
  simp [ContractState.readMap]

@[simp] theorem request_slot_readMapUint (s : ContractState) (m : Nat) (v : Uint256) (n : Nat) (a : Uint256) :
    (s.writeSlot m v).readMapUint n a = s.readMapUint n a := by
  simp [ContractState.readMapUint]

@[simp] theorem request_event_slot (s : ContractState) (e : Event) (n : Nat) (v : Uint256) :
    (withEvent s e).writeSlot n v = withEvent (s.writeSlot n v) e := by
  rfl

@[simp] theorem request_calls_slot (s : ContractState) (c : List ExternalCall) (r : List Nat) (n : Nat) (v : Uint256) :
    (withCallsRd s c r).writeSlot n v = withCallsRd (s.writeSlot n v) c r := by
  rfl

@[simp] theorem request_event_map (s : ContractState) (e : Event) (n : Nat) (a : Address) (v : Uint256) :
    mapState (withEvent s e) n a v = withEvent (mapState s n a v) e := by
  rfl

@[simp] theorem request_calls_map (s : ContractState) (c : List ExternalCall) (r : List Nat) (n : Nat) (a : Address) (v : Uint256) :
    mapState (withCallsRd s c r) n a v = withCallsRd (mapState s n a v) c r := by
  rfl

@[simp] theorem request_event_uint (s : ContractState) (e : Event) (n : Nat) (a v : Uint256) :
    (withEvent s e).writeMapUint n a v = withEvent (s.writeMapUint n a v) e := by
  rfl

@[simp] theorem request_calls_uint (s : ContractState) (c : List ExternalCall) (r : List Nat) (n : Nat) (a v : Uint256) :
    (withCallsRd s c r).writeMapUint n a v = withCallsRd (s.writeMapUint n a v) c r := by
  rfl

@[simp] theorem request_event_chain (s : ContractState) (e : Event) (n : Nat) (ks : List Nat) (o : Nat) (v : Uint256) :
    (withEvent s e).writeMapChain n ks o v = withEvent (s.writeMapChain n ks o v) e := by
  rfl

@[simp] theorem request_calls_chain (s : ContractState) (c : List ExternalCall) (r : List Nat) (n : Nat) (ks : List Nat) (o : Nat) (v : Uint256) :
    (withCallsRd s c r).writeMapChain n ks o v = withCallsRd (s.writeMapChain n ks o v) c r := by
  rfl

@[simp] theorem request_sub_add (a b : Uint256) :
    EVM.Uint256.add (EVM.Uint256.sub a b) b = a :=
  Core.Uint256.sub_add_cancel_left a b

@[simp] theorem request_chain_readMapUint (s : ContractState) (m : Nat)
    (ks : List Nat) (o : Nat) (v : Uint256) (n : Nat) (a : Uint256) :
    (s.writeMapChain m ks o v).readMapUint n a = s.readMapUint n a := by
  simp [ContractState.readMapUint]

@[simp] theorem request_uint_readSlot (s : ContractState) (m : Nat)
    (a v : Uint256) (n : Nat) :
    (s.writeMapUint m a v).readSlot n = s.readSlot n := by
  simp [ContractState.readSlot]

@[simp] theorem request_writeSlot_keep (s : ContractState) (n : Nat) (v : Uint256)
    (h : s.readSlot n = v) : s.writeSlot n v = s := by
  rw [← h, request_writeSlot_self]

end ParetoCreditVault.Audit.Verity.Source.Steps
