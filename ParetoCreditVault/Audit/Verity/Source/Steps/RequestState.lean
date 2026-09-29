import ParetoCreditVault.Audit.Verity.Source.Steps.RequestCommon

namespace ParetoCreditVault.Audit.Verity.Source.Steps

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec

/-- Storage after successful lazy initialization, including the legacy reset.
This is a post-state expression, not an executable replacement contract. -/
def requestInitializedState (s : ContractState) : ContractState :=
  if s.readSlot 231 != 0 then s
  else
    let t := if s.readSlot 211 != 0 then
      (s.writeSlot 211 0).writeSlot 218 0 else s
    (t.writeSlot 231 1).writeSlot 214 0

/-- Initialization only updates its four scalar slots. -/
@[simp] theorem requestInitialized_readSlot (s : ContractState) (n : Nat)
    (h211 : n ≠ 211) (h218 : n ≠ 218) (h231 : n ≠ 231) (h214 : n ≠ 214) :
    (requestInitializedState s).readSlot n = s.readSlot n := by
  unfold requestInitializedState
  split
  · rfl
  · split <;> simp [ContractState.readSlot, ContractState.storage,
      ContractState.writeSlot, h211, h218, h231, h214]

@[simp] theorem requestInitialized_readMap (s : ContractState) (n : Nat) (a : Address) :
    (requestInitializedState s).readMap n a = s.readMap n a := by
  unfold requestInitializedState
  split
  · rfl
  · split <;> simp [ContractState.readMap]

@[simp] theorem requestInitialized_readMapUint (s : ContractState) (n : Nat) (a : Uint256) :
    (requestInitializedState s).readMapUint n a = s.readMapUint n a := by
  unfold requestInitializedState
  split
  · rfl
  · split <;> simp [ContractState.readMapUint]

@[simp] theorem requestInitialized_readMapChain (s : ContractState) (n : Nat) (ks : List Nat) (o : Nat) :
    (requestInitializedState s).readMapChain n ks o = s.readMapChain n ks o := by
  unfold requestInitializedState
  split
  · rfl
  · split <;> simp

@[simp] theorem requestInitialized_sender (s : ContractState) :
    (requestInitializedState s).sender = s.sender := by
  unfold requestInitializedState
  split
  · rfl
  · split <;> rfl

/-- The complete post-storage expression for an instant withdrawal request.
Sequential balance updates account for the case where the recipient is the
CDO itself. The expression specifies every storage key, including parked
CDO/tranche worlds and all unrelated request mappings. -/
def instantRequestState (s : ContractState) (amount : Uint256) (user : Address) : ContractState :=
  let t := requestInitializedState s
  let burned := mapState t 101 s.sender (Verity.EVM.Uint256.sub (s.readMap 101 s.sender) amount)
  let minted := mapState burned 101 user (Verity.EVM.Uint256.add (burned.readMap 101 user) amount)
  let aggregate := mapState minted 210 user (Verity.EVM.Uint256.add (s.readMap 210 user) amount)
  let epoch := s.readSlot 216
  let byEpoch := aggregate.writeMapChain 228 [user.toNat, epoch.val] 0
    (Verity.EVM.Uint256.add (s.readMapChain 228 [user.toNat, epoch.val] 0) amount)
  let claims := byEpoch.writeMapUint 229 epoch
    (Verity.EVM.Uint256.add (s.readMapUint 229 epoch) amount)
  claims.writeSlot 212 (Verity.EVM.Uint256.add (s.readSlot 212) amount)

/-- The only potentially changed storage keys. Initialization slots are
listed because the pre-state is not assumed to have been initialized. -/
def InstantRequestWrites (s : ContractState) (user : Address) (k : StorageKey) : Prop :=
  k = .slot 211 ∨ k = .slot 218 ∨ k = .slot 231 ∨ k = .slot 214 ∨ k = .slot 212 ∨
  k = .map 101 s.sender ∨ k = .map 101 user ∨ k = .map 210 user ∨
  k = .mapChain 228 [user.toNat, (s.readSlot 216).val] 0 ∨
  k = .mapUint 229 (s.readSlot 216)

/-- Structural frame of the explicit post-state used by the generated
instant-request summary. -/
theorem instantRequestState_frame (s : ContractState) (amount : Uint256) (user : Address) :
    ∀ k, ¬ InstantRequestWrites s user k →
      (instantRequestState s amount user).storageWords k = s.storageWords k := by
  intro k hk
  simp only [InstantRequestWrites, not_or] at hk
  rcases hk with ⟨h211, h218, h231, h214, h212, hburn, hmint, hreq, hepoch, hclaims⟩
  dsimp only [instantRequestState]
  rw [ContractState.storageWords_writeSlot, if_neg (by simpa using h212)]
  change (if k == .mapUint 229 (s.readSlot 216) then _ else _) = _
  rw [if_neg (by simpa using hclaims)]
  rw [ContractState.storageWords_writeMapChain, if_neg hepoch]
  rw [mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa using hreq)]
  rw [mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa using hmint)]
  rw [mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa using hburn)]
  unfold requestInitializedState
  split
  · rfl
  · rw [ContractState.storageWords_writeSlot, if_neg (by simpa using h214)]
    rw [ContractState.storageWords_writeSlot, if_neg (by simpa using h231)]
    split
    · rw [ContractState.storageWords_writeSlot, if_neg (by simpa using h218)]
      rw [ContractState.storageWords_writeSlot, if_neg (by simpa using h211)]
    · rfl

end ParetoCreditVault.Audit.Verity.Source.Steps
