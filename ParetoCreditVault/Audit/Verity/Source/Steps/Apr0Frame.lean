import ParetoCreditVault.Audit.Verity.Source.Steps.Apr0Request

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec

/-- Only the four APR-zero account words can change during settlement. -/
theorem apr0SettledState_frame (s : ContractState) (user : Address) (k : StorageKey)
    (h0 : k ≠ .mapChain 219 [user.toNat] 0)
    (h1 : k ≠ .mapChain 219 [user.toNat] 1)
    (h2 : k ≠ .mapChain 219 [user.toNat] 2)
    (h3 : k ≠ .mapChain 219 [user.toNat] 3) :
    (apr0SettledState s user).storageWords k = s.storageWords k := by
  dsimp only [apr0SettledState]
  split
  · rfl
  · split
    · rfl
    · rw [ContractState.storageWords_writeMapChain, if_neg h1,
          ContractState.storageWords_writeMapChain, if_neg h0]
      split <;> simp only [ContractState.storageWords_writeMapChain, if_neg h2, if_neg h3]

/-- An APR-zero request additionally changes the total-principal slot. -/
theorem apr0RequestState_frame (s : ContractState) (amount : Uint256)
    (user : Address) (k : StorageKey)
    (h218 : k ≠ .slot 218)
    (h0 : k ≠ .mapChain 219 [user.toNat] 0)
    (h1 : k ≠ .mapChain 219 [user.toNat] 1)
    (h2 : k ≠ .mapChain 219 [user.toNat] 2)
    (h3 : k ≠ .mapChain 219 [user.toNat] 3) :
    (apr0RequestState s amount user).storageWords k = s.storageWords k := by
  dsimp only [apr0RequestState]
  rw [ContractState.storageWords_writeSlot, if_neg (by simpa using h218),
      ContractState.storageWords_writeMapChain, if_neg h0]
  split
  · rw [ContractState.storageWords_writeMapChain, if_neg h1]
    exact apr0SettledState_frame s user k h0 h1 h2 h3
  · exact apr0SettledState_frame s user k h0 h1 h2 h3

/-- Lazy initialization changes only its four scalar slots. -/
theorem requestInitializedState_frame (s : ContractState) (k : StorageKey)
    (h211 : k ≠ .slot 211) (h218 : k ≠ .slot 218)
    (h231 : k ≠ .slot 231) (h214 : k ≠ .slot 214) :
    (requestInitializedState s).storageWords k = s.storageWords k := by
  unfold requestInitializedState
  split
  · rfl
  · rw [ContractState.storageWords_writeSlot, if_neg (by simpa using h214),
        ContractState.storageWords_writeSlot, if_neg (by simpa using h231)]
    split
    · rw [ContractState.storageWords_writeSlot, if_neg (by simpa using h218),
          ContractState.storageWords_writeSlot, if_neg (by simpa using h211)]
    · rfl

end ParetoCreditVault.Audit.Verity.Source.Steps
